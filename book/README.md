# The Appendix as a book

Latin text of 1832, translation, drawings, and the checked theorems, section by section.

    latexmk -xelatex appendix-en.tex
    latexmk -xelatex appendix-hu.tex

* `latin/` the text, once for both books; `en/`, `hu/` the translations and notes, made from the Latin for this edition;
* `fig/` the drawings (TikZ); `fig/make.py` computes the ones that are true to scale (`python3 fig/make.py` for §1–§15, `make2.py` for §16–§31, `make3.py` for §32–§43);
* `preamble.tex` the layout and Bolyai's signs; `fonts/` TeX Gyre Pagella Math (GUST Font License).
