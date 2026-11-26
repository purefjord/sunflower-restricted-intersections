#!/usr/bin/env python3
"""Exact checks for the tail-free sunflower criterion.

Python standard library only. Finite checks supplement the proofs in README.txt.
The exploratory closure search used floating point; this verifier reconstructs
the witness independently and checks every reported claim with exact fractions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
FIRST=[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]
FIBRES=[[(9,14,10),(15,12,13)],[(1,4,10),(11,8,7)],
        [(5,2,3),(1,0,9)],[(13,9,4),(0,10,2)],
        [(5,11,1),(2,12,8)],[(3,15,7),(1,10,14)]]
NEW=[frozenset(FIRST[i])|frozenset(6+y for y in edge)
     for i,pair in enumerate(FIBRES) for triangle in pair
     for edge in combinations(triangle,2)]
EIGHT=list(map(frozenset,[(6,7,10),(2,3,10),(1,6,7),(0,2,8),
                         (4,5,7),(2,8,9),(3,4,7),(3,8,10)]))

def sf_free(F):
    return all(not(a&b==a&c==b&c) for a,b,c in combinations(F,3))

def no_small_core_sunflower(F):
    return all(not(a&b==a&c==b&c and len(a&b)<=1)
               for a,b,c in combinations(F,3))

def stats(F,w=None):
    n=len(F);w=[Q(1,n)]*n if w is None else w
    assert n and len(set(F))==n and len(w)==n and min(w)>=0 and sum(w)==1
    hist=Counter()
    for A,wa in zip(F,w):
        for B,wb in zip(F,w):hist[len(A&B)]+=wa*wb
    M=sum(j*p for j,p in hist.items())
    F2=sum(j*(j-1)*p for j,p in hist.items())
    R=sum(j*j*(j-1)*p for j,p in hist.items())
    return dict(mean=M,f2=F2,variance=F2+M-M*M,R=R,
                good=M<=1 and F2<=M*M,histogram=dict(sorted(hist.items())))

def law_certificate(F,w):
    assert no_small_core_sunflower(F) and min(map(len,F))>=2
    s=stats(F,w);M=s['mean'];hist=s['histogram']
    U=sorted(set().union(*F))
    p={x:sum(wa for A,wa in zip(F,w) if x in A) for x in U}
    q=max(p.values())
    a=[sum(p[x] for x in A) for A in F]
    Va=sum(wa*(aa-M)**2 for wa,aa in zip(w,a))
    G=sum((sum(wa for A,wa in zip(F,w) if x in A and y in A)-p[x]*p[y])**2
          for x,y in combinations(U,2))
    D=Va+G
    assert M==sum(v*v for v in p.values())
    assert D==(s['variance']-M)/2+sum(v**3-Q(1,2)*v**4 for v in p.values())
    assert hist.get(1,0)<=M/2
    assert hist.get(0,0)>=1-Q(3,4)*M
    assert M>=Q(2,3)
    if M<Q(4,3):
        lam=Q(4,3)-M
        assert max(lam*lam-q*M,0)**2 <= 2*M*(Q(8,3)-M)*D
    if s['good']:
        assert D<=q*M and q>Q(1,288)
    # Verify restrictions retaining the third set: disjoint neighborhoods,
    # as well as several arbitrary subfamilies.
    Hs={tuple(i for i,B in enumerate(F) if not(A&B)) for A in F}
    Hs.update(tuple(i for i in range(len(F)) if i%mod==0) for mod in (1,2,3))
    checked=0
    for H in Hs:
        alpha=sum(w[i] for i in H)
        hp={x:sum(w[i] for i in H if x in F[i]) for x in U}
        I=sum(v*v for v in hp.values())
        e=sum(w[i]*w[j] for i in H for j in H if not(F[i]&F[j]))
        p1=sum(w[i]*w[j] for i in H for j in H if len(F[i]&F[j])==1)
        assert I==sum(w[i]*w[j]*len(F[i]&F[j]) for i in H for j in H)
        assert p1<=I/2 and e>=alpha*alpha-Q(3,4)*I
        if e==0:assert I>=Q(4,3)*alpha*alpha
        h={x:hp[x]-alpha*p[x] for x in U}
        ph=sum(p[x]*h[x] for x in U);hh=sum(v*v for v in h.values())
        assert I==M*alpha*alpha+2*alpha*ph+hh
        assert ph*ph<=Va*alpha*(1-alpha)
        assert max(hh-q*alpha*(1-alpha),0)**2<=2*G*alpha**2*(1-alpha)**2
        assert max(I-M*alpha**2-q*alpha*(1-alpha),0)**2 <= 2*alpha**2*(1-alpha**2)*D
        checked+=1
    return dict(**s,q=q,weighted_degree_variance=Va,covariance_energy=G,D=D),checked

def verify():
    laws=0;restrictions=0;examples=[]
    # Exhaust all nonempty subfamilies of the earlier eight-set witness.
    for mask in range(1,1<<8):
        F=[A for i,A in enumerate(EIGHT) if mask>>i&1]
        for raw in ([1]*len(F),list(range(1,len(F)+1))):
            w=[Q(v,sum(raw)) for v in raw]
            _,n=law_certificate(F,w);laws+=1;restrictions+=n
    # Exhaust all sunflower-free subgraphs of K5, including rank-two endpoints.
    edges=list(map(frozenset,combinations(range(5),2)))
    graphs=0
    for mask in range(1,1<<len(edges)):
        F=[A for i,A in enumerate(edges) if mask>>i&1]
        if not sf_free(F):continue
        graphs+=1
        s,n=law_certificate(F,[Q(1,len(F))]*len(F));laws+=1;restrictions+=n
    two_triangles=list(map(frozenset,[(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]))
    for F in (two_triangles[:3],two_triangles,EIGHT,NEW):
        s,n=law_certificate(F,[Q(1,len(F))]*len(F))
        examples.append(dict(members=len(F),rank=len(F[0]),**s))
        laws+=1;restrictions+=n
    assert examples[0]['mean']==Q(4,3) and examples[0]['histogram'].get(0,0)==0
    assert examples[1]['mean']==Q(2,3) and examples[1]['histogram'][0]==Q(1,2)

    # The proof only excludes kernels of size zero or one, not larger cores.
    larger_core=[frozenset([0,1,z]) for z in [2,3,4]]+[
                 frozenset([5,6,z]) for z in [7,8,9]]
    assert not sf_free(larger_core) and no_small_core_sunflower(larger_core)
    larger_core_stats,n=law_certificate(larger_core,[Q(1,6)]*6)
    laws+=1;restrictions+=n

    # The dimension-free constant, proved by a one-unit rational separation.
    assert (Q(1,9)-Q(1,288))**2==Q(961,82944)
    assert Q(10,3)*Q(1,288)==Q(960,82944)

    assert len(NEW)==36 and sf_free(NEW)
    s=stats(NEW)
    assert s['mean']==Q(155,162) and s['f2']==Q(74,81)
    assert s['variance']==Q(25061,26244) and s['good']
    assert s['mean']-s['variance']==Q(49,26244)
    rows=[]
    for x in sorted(set().union(*NEW)):
        F=[A-{x} for A in NEW if x in A]
        t=stats(F)
        assert t['variance']-t['mean']>=Q(7,162)>0
        rows.append(dict(point=x,members=len(F),**t))
    assert len(rows)==21
    residual=[A-{0} for A in NEW if 0 in A]
    w=[Q(1,8) if 15 in A else Q(1,16) for A in residual]
    repaired,n=law_certificate(residual,w);laws+=1;restrictions+=n
    assert repaired['mean']==Q(63,64) and repaired['f2']==Q(29,32)
    assert repaired['variance']==Q(3775,4096) and repaired['R']==Q(19,8)
    assert repaired['good'] and 36*max(w)==Q(9,2)
    two=[A-{0,1} for A in NEW if {0,1}<=A]
    assert len(two)==6 and stats(two)['good']

    # The third moment is genuinely unbounded in the theorem's min-size-two
    # setting. This diagnostic is nonuniform and is explicitly labeled so.
    tail_rows=[]
    for L in [2,3,4,10,100,1000,10000]:
        F=[frozenset([0,1]+list(range(6,L+4)))]+two_triangles[1:]
        assert len(F[0])==L and sf_free(F)
        t=Q(1,4*L);r=(1-t)/5
        v=stats(F,[t]+[r]*5)
        assert v['mean']==Q(288*L*L-39*L-2,400*L*L)
        assert v['f2']==Q(185*L*L-105*L+10,400*L*L)
        assert v['R']==Q((4*L-1)**2,20*L*L)+Q(L-1,16)
        polynomial=8944*L**4+19536*L**3-3631*L**2+156*L+4
        assert v['mean']**2-v['f2']==Q(polynomial,160000*L**4)>0
        assert v['good'] and v['R']>=Q(L-1,16)
        tail_rows.append(dict(long_member_size=L,**v))

    # Mean alone is insufficient, even for uniform sunflower-free families.
    star_rows=[]
    for t in [4,8,16]:
        F=[frozenset((c,min(i,j),max(i,j)) for j in range(t) if j!=i)
           for c in [0,1] for i in range(t)]
        assert sf_free(F)
        v=stats(F)
        assert v['mean']==Q(t-1,t) and v['f2']==Q((t-1)*(t-2),2*t)
        assert v['variance']>v['mean']
        star_rows.append(dict(component_size=t,rank=t-1,members=2*t,q=Q(1,t),**v))

    return dict(status='All exact checks passed; universal proof is in README.txt.',
                weighted_laws_checked=laws,restriction_checks=restrictions,
                rank_two_families_checked=graphs,
                example_laws=examples,
                larger_core_sunflowers_allowed=larger_core_stats,
                new_closure_witness=dict(fibres=FIBRES,sets=[sorted(A) for A in NEW],
                    statistics=s,distinct_triples_checked=7140,point_links=rows,
                    repaired_law=repaired,density_cost=Q(9,2)),
                nonuniform_unbounded_tail_examples=tail_rows,
                uniform_mean_only_counterexamples=star_rows,
                scope='Conditional constant-frequency result; no general sunflower bound or novelty claim.')

if __name__=='__main__':
    result=verify()
    def enc(x):
        if isinstance(x,Q):return str(x)
        raise TypeError(type(x).__name__)
    (ROOT/'verification_results.json').write_text(json.dumps(result,default=enc,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','weighted_laws_checked','restriction_checks','rank_two_families_checked']},indent=2))
