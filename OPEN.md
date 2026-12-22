# What is not proved yet

The Latin text of 1832 was read sentence by sentence against the statements of the Lean theorems (22 December 2026).
Sections that are not named here have no open claim that we know of.

## 1. The foundation

* Closed by `Space.lean` (22 December 2026): hyperbolic space is a checked model of the space S, Axiom XI in space is
  the negation of S, and the last sentence of the Appendix holds in space.
* **"Et quodnam S"** is closed by `Quodnam.lean` (22 December 2026): all spaces S are the same, point by point
  (`spaces_S_same`), so only the length of i, compared with a given thing, is left to ask.
* **"Num Σ"** is closed by `Sigma.lean`: every space Σ is ℝ³, so an absolute space is one of exactly two (`space_two`).

## 2. Claims of the text without a theorem

None that we know of (22 December 2026). The last one, the equations and areas of §32 III, is closed by `Conic.lean`.

## 3. Small consequences that are not stated

None that we know of (22 December 2026). The five that were listed here, in §17, §24, §27, §31 and §32 VI and VII, are
proved in `Corollaries.lean`.

## 4. Proved in another way than Bolyai's

None that we know of (22 December 2026).

* §31 II and Fig. 7 of §37 are now proved in Bolyai's way in every step (`OwnWay.lean`).
* The three routes of §43 are in `Ending.lean`: the unit area by the strips of §32, tang² z by §37, the squared circle by
  §36–§38. The two limits in the first of them, evident for Bolyai, are computed with the trigonometry of §31.

## 5. Not true, or beyond the tools

* §43, last sentence on figures: "quaevis figura rectilinea in polygonum regulare n laterum" is true for n = 2ᵐ and false for
  every other n, also for those of Gauss's form (`bolyai_43_which`, in `Polygon.lean`; the case n = 3 is also in
  `bolyai_43_regular`). For Gauss's n a figure is converted exactly if the n-th part of its angle z can be constructed.
* §43, "et nonnisi": true for rational tang² z (`bolyai_43_only`), and not true for every z: seven right triangles whose legs
  are the radius are equal to one circle with an irrational tang² z (`bolyai_43_seven`, in `Nonnisi.lean`).
* For irrational algebraic tang² z "et nonnisi" follows from the theorem of Gelfond and Schneider (1934), which is a named
  hypothesis (`bolyai_43_algebraic`). That theorem is not proved here. It is the only hypothesis of this kind.
* §32 III: the coefficient ½ printed for the solid is wrong; ⅛ is proved.
