# Algebraic Degrees of the Fermat–Weber Point for Five Reflection-Symmetric Rational Sites

**Kai Tang** and **Mingyang Li** contributed equally and share first authorship.

[Read the manuscript](paper.pdf) · [View the theorem map](../docs/TheoremMap.md) · [Citation information](../CITATION.cff)

This is a self-contained LaTeX source distribution. The entry file is `main.tex`.
Keep the files together and run the commands from this directory or a clean copy of it. The supplied `paper.pdf` is the reference copy. A local build writes `main.pdf`.
There are no external figures, data files, custom fonts or shell-escape steps.

## Build with Tectonic

The reference build used Tectonic 0.17.0 with its XeTeX, BibTeX and xdvipdfmx
engines. With a populated TeX resource cache, run

```sh
tectonic --only-cached --keep-logs --keep-intermediates main.tex
```

For a first build with an empty Tectonic cache, omit `--only-cached` to let
Tectonic obtain standard TeX resources. Tectonic runs the bibliography and
cross-reference passes automatically. The output is `main.pdf`.

## Build with a standard TeX distribution

Use a distribution with AMS-LaTeX, AMSFonts, Latin Modern, Computer Modern,
booktabs, geometry, hyperref, BibTeX and the amsplain bibliography style.
The conventional XeLaTeX sequence is

```sh
xelatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
xelatex -interaction=nonstopmode -halt-on-error main.tex
xelatex -interaction=nonstopmode -halt-on-error main.tex
```

The bibliography database is `references.bib`. A generated `main.bbl` is
included. With the citations unchanged, the XeLaTeX route can also use
the included file directly by skipping the BibTeX command. After changes
to the citations or bibliography, regenerate it. Rerun XeLaTeX if labels
are still changing. Page breaks can vary with the TeX distribution.

## Source map

| File | Contents |
| --- | --- |
| `main.tex` | Preamble, title, authors, equal contribution, abstract, input order, formal verification and AI disclosure (p. 15) |
| `introduction.tex` | The two main theorems, prior work and proof outline |
| `median.tex` | Rational similarity, real root selection and four lattice examples |
| `curve.tex` | Fixed curve, zero scheme and parity |
| `classes.tex` | Double cover, divisor classes and complementary sections |
| `products.tex` | Three products and the matrix obstruction |
| `determinant.tex` | The determinant modulo 32 and conclusion |
| `descent.tex` | Appendix on the two isogeny descents |

The reference PDF has 15 pages, two main theorems, 34 numbered displays
and eight bibliography entries. The mathematical proof requires no
computer algebra or external verification scripts.
