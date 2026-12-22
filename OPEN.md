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

* §31 II: the limit of §27 is now proved in Bolyai's way (`ByLimit.lean`), only its last step, 1 : sin u = ½(A + A⁻¹), is
  taken from the other proof, not from §29.
* §37: Fig. 7 is now proved in Bolyai's way (`FigSeven.lean`). Only that the angle at gt can be laid off with ruler and
  compass is assumed there; `bolyai_37` (`OnF.lean`) proves the whole construction in another way.
* The unit area in §43, not by the strips of §32; tang² z as a ratio of two
  uniform lines in §43 (`bolyai_43_tan`), not by §37; the squared circle, not
  by §36–§38.

## 5. Not true, or beyond the tools

* §43, last sentence on figures: "quaevis figura rectilinea in polygonum regulare n laterum" is refuted for n = 3
  (`bolyai_43_regular`). For which n and which figures it holds is open here.
* §43, "et nonnisi": proved for rational tang² z (`bolyai_43_only`). For irrational algebraic values it needs the theorem of
  Gelfond and Schneider (1934).
* §32 III: the coefficient ½ printed for the solid is wrong; ⅛ is proved.
