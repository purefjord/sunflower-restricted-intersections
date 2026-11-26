ERDOS #20: REVIEW PACKET
19 October 2026

START HERE

Read erdos20_review_note.pdf. It contains the general overlap-moment
criterion and its proof, a fixed-petal extension, one precise unproved
extraction statement, and a complete proof of the exponential bound that
the extraction statement would imply.

The extraction statement is conjecture-strength in its existence-of-
constants form. Stating it is not progress toward proving it. The note
also gives a quantitative version: a threshold h(k) would yield the
general family bound h(k)^k. None of these extraction targets is proved.

The work is a research-review draft. Correctness, novelty, and importance
have not been assessed by an independent expert. No public submission or
external contact has been made.

FILES

erdos20_review_note.pdf        Main review note.
erdos20_review_note.tex        Complete mathematical source.
feedback_and_arxiv.txt         Suggested private review and publication route.
verify_tail_free.py            Earlier exact verifier, unchanged.
verification_results.json      Fresh output of that verifier.
prior_moment_note.txt          Earlier proof, examples, and verifier explanation.
verify_review_note.py          Exact checks specific to the present note.
review_verification_results.json  Fresh output of the new checks.
build_review_pdf.py            Alternative PDF renderer using the TeX as source.
SHA256.json                   File hashes for this packet.

VERIFY

With Python 3 and no third-party Python packages:

    python3 verify_tail_free.py
    python3 verify_review_note.py

The first script checks 768 weighted laws and 3,965 restrictions, plus
explicit examples including the 36-set conditioning counterexample.
The second checks 2,042 weighted laws at petal counts 3, 4, 5; 13,910
restriction inequalities; the displayed fixed-petal constant calculation
for r=3,...,100; and 8,557 maximizing cores in 3,073 finite cases.

These are finite stress checks. The universal proofs are in the note;
the checks do not establish the unproved extraction statement.

REBUILD THE DOCUMENT

With a complete standard LaTeX installation:

    pdflatex erdos20_review_note.tex
    pdflatex erdos20_review_note.tex

The execution environment provided TeX executables but not its format or
package files, so this direct compilation could not be run here. The PDF
was instead generated from the same TeX content by build_review_pdf.py,
using Pandoc, ReportLab, Matplotlib and Pillow. This renderer creates
temporary math assets locally and uses no network resources. It preserves
the displayed proof content and reference numbers. Its output was rendered
and visually inspected before delivery. Direct LaTeX compilation remains
to be checked before any arXiv upload.

The ZIP is a review package, not an arXiv upload bundle. A public submission
would use reviewed mathematical source and relevant ancillary files, with
human authorship and AI-use disclosure finalized first.
