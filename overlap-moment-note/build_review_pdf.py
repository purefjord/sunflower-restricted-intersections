#!/usr/bin/env python3
"""Render the TeX review note via Pandoc + ReportLab, with high-resolution math.

The TeX file is the single content source. A standard TeX installation can
instead compile it directly. This renderer needs pandoc, reportlab, matplotlib,
and Pillow. It uses no network resources.
"""
from pathlib import Path
from html.parser import HTMLParser
from html import escape
from dataclasses import dataclass, field
import hashlib
import re
import subprocess
import json

import matplotlib
matplotlib.use('Agg')
matplotlib.rcParams['mathtext.fontset'] = 'dejavuserif'
from matplotlib.mathtext import math_to_image
from matplotlib.font_manager import FontProperties, findfont
from PIL import Image as PILImage
from reportlab.pdfgen import canvas
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle, Flowable
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.units import mm
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

ROOT = Path(__file__).resolve().parent
TMP = ROOT / 'render_tmp'
TMP.mkdir(exist_ok=True)
DPI = 400
FONT_SIZE = 10.25
WIDTH = A4[0] - 48 * mm
REFS = {'thm:three': '1', 'prop:r': '2', 'thm:reduction': '3',
        'eq:local': '1', 'eq:identity': '2', 'eq:restriction': '3',
        'eq:coarse': '4', 'eq:param': '5'}
CITES = {'alwz': '1', 'bcw': '2', 'ge': '3', 'shangguan': '4'}

for name, weight, style in [('Body', 'normal', 'normal'), ('Body-Bold', 'bold', 'normal'),
                            ('Body-Italic', 'normal', 'italic'), ('Body-BoldItalic', 'bold', 'italic')]:
    pdfmetrics.registerFont(TTFont(name, findfont(FontProperties(family='DejaVu Serif', weight=weight, style=style))))
pdfmetrics.registerFontFamily('Body', normal='Body', bold='Body-Bold', italic='Body-Italic', boldItalic='Body-BoldItalic')
STYLES = {
    'body': ParagraphStyle('body', fontName='Body', fontSize=FONT_SIZE, leading=13.8, spaceAfter=6, autoLeading='max'),
    'heading': ParagraphStyle('heading', fontName='Body-Bold', fontSize=13.1, leading=17, spaceBefore=9, spaceAfter=9, textColor=colors.HexColor('#172b42'), keepWithNext=True),
    'title': ParagraphStyle('title', fontName='Body-Bold', fontSize=20, leading=24, spaceAfter=10, textColor=colors.HexColor('#172b42')),
    'small': ParagraphStyle('small', fontName='Body', fontSize=9.2, leading=12.2, spaceAfter=6, autoLeading='max'),
}

@dataclass
class Node:
    tag: str
    attrs: dict = field(default_factory=dict)
    children: list = field(default_factory=list)

class Parser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = Node('root')
        self.stack = [self.root]
    def handle_starttag(self, tag, attrs):
        n = Node(tag, dict(attrs))
        self.stack[-1].children.append(n)
        if tag not in {'br', 'hr', 'meta', 'link', 'img', 'input', 'col'}:
            self.stack.append(n)
    def handle_endtag(self, tag):
        for i in range(len(self.stack)-1, 0, -1):
            if self.stack[i].tag == tag:
                self.stack = self.stack[:i]
                return
    def handle_data(self, data):
        self.stack[-1].children.append(data)

def nodes(n, tag):
    if not isinstance(n, Node): return
    if n.tag == tag: yield n
    for c in n.children: yield from nodes(c, tag)

def plain(n):
    return n if isinstance(n, str) else ''.join(plain(c) for c in n.children)

def clean_math(s):
    s = re.sub(r'\\label\{[^}]*\}', '', s)
    s = s.replace('\\notag', '').replace('\\nonumber', '')
    s = re.sub(r'\\le(?![A-Za-z])', r'\\leq', s)
    s = re.sub(r'\\ge(?![A-Za-z])', r'\\geq', s)
    s = re.sub(r'\\(mathbb|mathcal|mathbf)\s+([A-Za-z0-9])', r'\\\1{\2}', s)
    s = re.sub(r'\\frac\s*([0-9])([0-9])', r'\\frac{\1}{\2}', s)
    s = re.sub(r'\\frac\s*([0-9])\{', r'\\frac{\1}{', s)
    s = s.replace(r'\tfrac', r'\frac')
    s = s.replace(r'{\rm op}', r'{\mathrm{op}}').replace(r'\hbox', r'\text')
    return re.sub(r'\s+', ' ', s.strip().strip('$').strip())

def math_asset(s, fontsize=FONT_SIZE):
    s = clean_math(s)
    key = hashlib.sha256((s+str(fontsize)).encode()).hexdigest()[:24]
    path = TMP / (key+'.png')
    depth_path = TMP / (key+'.json')
    if not path.exists():
        try:
            depth = math_to_image('$'+s+'$', path, prop=FontProperties(size=fontsize), dpi=DPI, format='png', color='#151c25')
        except Exception as e:
            raise RuntimeError('Math rendering failed: '+s) from e
        depth_path.write_text(json.dumps({'depth': depth}))
    depth = json.loads(depth_path.read_text())['depth']
    with PILImage.open(path) as im: w, h = im.size
    return path, w*72/DPI, h*72/DPI, depth

class Formula(Flowable):
    def __init__(self, tex):
        super().__init__()
        ids = re.findall(r'\\label\{([^}]*)\}', tex)
        self.number = REFS.get(ids[0]) if ids else None
        s = clean_math(tex)
        if r'\begin{cases}' in s:
            s = r'\beta_r=\frac{1}{4(r-1)},\qquad q_r^*=1/288\quad(r=3),\\ q_r^*=\beta_r^{\,2r-2}/8\quad(r\geq4).'
        s = re.sub(r'\\(?:begin|end)\{(?:aligned|align\*?|gathered)\}', '', s)
        rows = [t.replace('&','').strip() for t in s.split('\\\\') if t.strip()]
        self.rows=[]
        for row in rows:
            path,w,h,depth=math_asset(row)
            factor=min(1, (WIDTH-28)/w)
            self.rows.append((path,w*factor,h*factor))
        self.height=sum(h for p,w,h in self.rows)+5*(len(self.rows)-1)+12
        self.width=WIDTH
    def draw(self):
        y=self.height-5
        for path,w,h in self.rows:
            y-=h
            self.canv.drawImage(str(path),(WIDTH-w)/2,y,width=w,height=h,mask='auto')
            y-=5
        if self.number:
            self.canv.setFont('Body',9.2)
            self.canv.drawRightString(WIDTH,self.height/2-3,'('+self.number+')')

def inline(n, marks=()):
    if isinstance(n,str):
        s=escape(re.sub(r'\s+',' ',n).replace('Missing theorem E (unproved) 1','Missing theorem E (unproved)'))
        for tag in reversed(marks): s=f'<{tag}>'+s+f'</{tag}>'
        return [s]
    if n.tag=='math':
        anns=list(nodes(n,'annotation'))
        tex=plain(anns[0]) if anns else plain(n)
        if n.attrs.get('display')=='block': return [Formula(tex)]
        p,w,h,depth=math_asset(tex)
        factor=min(1,21/h)
        return [f'<img src="{p}" width="{w*factor:.3f}" height="{h*factor:.3f}" valign="{-depth*factor:.3f}"/>']
    if n.tag=='span' and 'math' in n.attrs.get('class','').split():
        return [Formula(plain(n))]
    if n.tag=='span' and 'citation' in n.attrs.get('class','').split():
        return ['['+', '.join(CITES[k] for k in n.attrs['data-cites'].split())+']']
    if n.tag=='a' and 'data-reference' in n.attrs:
        val=REFS[n.attrs['data-reference']]
        return ['('+val+')' if n.attrs.get('data-reference-type')=='eqref' else val]
    if n.tag=='br': return ['<br/>']
    if n.tag in ('em','i'): marks=marks+('i',)
    if n.tag in ('strong','b'): marks=marks+('b',)
    if n.tag=='code': marks=marks+('font face="Courier"',) if False else marks
    return sum((inline(c,marks) for c in n.children),[])

story=[]
def emit(tokens, style='body', prefix=''):
    buf=prefix
    for t in tokens:
        if isinstance(t,str): buf+=t
        else:
            if buf.strip(): story.append(Paragraph(buf.strip(),STYLES[style]))
            buf=''; story.append(t)
    if buf.strip(): story.append(Paragraph(buf.strip(),STYLES[style]))

page_heads=('1. Two ingredients','2. Completion','3. One precise','4. How much','5. Review questions')
reference_index=0
in_references=False
def block(n, small=False):
    global reference_index, in_references
    if isinstance(n,str): return
    if n.tag=='header': return
    style='small' if small else 'body'
    if n.tag=='p':
        ptext=re.sub(r'\s+',' ',plain(n)).strip()
        sty='title' if ptext.startswith('An overlap-moment criterion') else style
        if re.match(r'^\[[1-4]\]',ptext): sty='small'
        prefix=''
        if small or in_references:
            reference_index+=1
            prefix=f'[{reference_index}] '
            sty='small'
        emit(inline(n),sty,prefix)
    elif n.tag in ('h1','h2','h3'):
        heading=re.sub(r'\s+',' ',plain(n)).strip()
        if heading=='References': in_references=True
        if any(heading.startswith(s) for s in page_heads): story.append(PageBreak())
        emit(inline(n),'heading')
    elif n.tag=='table':
        rows=[]
        for tr in nodes(n,'tr'):
            row=[]
            for td in tr.children:
                if isinstance(td,Node) and td.tag in ('td','th'):
                    ts=inline(td)
                    assert all(isinstance(t,str) for t in ts)
                    row.append(Paragraph(''.join(ts),STYLES['small']))
            if row:rows.append(row)
        table=Table(rows,colWidths=[WIDTH*0.52,WIDTH*0.48],hAlign='LEFT')
        table.setStyle(TableStyle([('LINEABOVE',(0,0),(-1,0),0.7,colors.HexColor('#172b42')),
                                   ('LINEBELOW',(0,0),(-1,0),0.45,colors.HexColor('#667788')),
                                   ('LINEBELOW',(0,-1),(-1,-1),0.7,colors.HexColor('#172b42')),
                                   ('TOPPADDING',(0,0),(-1,-1),7),('BOTTOMPADDING',(0,0),(-1,-1),7),
                                   ('VALIGN',(0,0),(-1,-1),'MIDDLE')]))
        story.extend([table,Spacer(1,9)])
    elif n.tag in ('ol','ul'):
        i=0
        for li in n.children:
            if isinstance(li,Node) and li.tag=='li':
                i+=1
                emit(inline(li),style, str(i)+'. ' if n.tag=='ol' else '\u2022 ')
    elif n.tag=='div' and 'thebibliography' in n.attrs.get('class',''):
        story.append(Paragraph('References',STYLES['heading']))
        for c in n.children:block(c,True)
    else:
        for c in n.children:block(c,small)

def footer(c,doc):
    c.saveState()
    c.setFillColor(colors.HexColor('#5c6a78'))
    c.setFont('Body',8)
    if doc.page>1:
        c.drawString(24*mm,A4[1]-16*mm,'Overlap moments and sunflowers')
        c.drawRightString(A4[0]-24*mm,A4[1]-16*mm,'Research review draft')
    c.drawCentredString(A4[0]/2,14*mm,str(doc.page))
    c.restoreState()

def main():
    tex=(ROOT/'erdos20_review_note.tex').read_text()
    # Pandoc understands the theorem environments and references. Remove only
    # the alignment-numbering instruction its MathML writer cannot parse.
    conversion=tex.replace(r'\notag', '')
    conversion=conversion.replace(r'\begin{thebibliography}{9}',r'\section*{References}')
    conversion=conversion.replace(r'\end{thebibliography}','')
    for key,num in CITES.items():
        conversion=conversion.replace(r'\bibitem{'+key+'}',r'\par ['+num+']~')
    cp=subprocess.run(['pandoc','-f','latex','-t','html5','--mathml','--standalone',
                       '--metadata','title=Overlap moments and sunflowers'],
                      input=conversion,text=True,capture_output=True,check=True)
    if 'Could not convert TeX math' in cp.stderr: raise RuntimeError(cp.stderr)
    (TMP/'source.html').write_text(cp.stdout)
    p=Parser();p.feed(cp.stdout)
    body=next(nodes(p.root,'body'))
    for n in body.children:block(n)
    doc=SimpleDocTemplate(str(ROOT/'erdos20_review_note.pdf'),pagesize=A4,
                          rightMargin=24*mm,leftMargin=24*mm,topMargin=23*mm,bottomMargin=21*mm,
                          title='An overlap-moment criterion for sunflowers',
                          author='Research review draft prepared with ChatGPT/Codex assistance')
    doc.build(story,onFirstPage=footer,onLaterPages=footer)
    print('Created',ROOT/'erdos20_review_note.pdf')

if __name__=='__main__':main()
