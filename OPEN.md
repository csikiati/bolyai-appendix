# What is not proved yet

The Latin text of 1832 was read sentence by sentence against the statements of the Lean theorems (22 December 2026).
Sections that are not named here have no open claim that we know of.

## 1. The foundation

* **Space S has no checked model.** §9 and almost everything from §11 on use the axioms of space (A1–A8, A11,
  `Normal3`, `Upper3`). They are checked in Euclidean space ℝ³ (`euclid3_absolute3`), and the plane S is checked in
  the hyperboloid (`hyper_absolute`, `hyper_not_a10`), but hyperbolic space is not. So
  * Lean does not yet show that a space S satisfies the axioms at all, and the theorems "in S" need one to be about
    something;
  * the last sentence of the Appendix ("impossibilitatem … decidendi, num Σ, aut aliquod … S sit") is proved for the
    plane (`axiomXI_not_provable`, `axiomXI_not_refutable`), not yet for space.
* **S and "Axiom XI fails".** The theorems take S as Bolyai's §14 does: the angles at two parallels make less than 2R
  (`SPar`). That Axiom XI holds if this does not is proved (`a10_of_sigma`); that it fails if this does is not stated.
* **"Et quodnam S"**: that spaces S differ only by the unit of length, so that no experiment without a unit can tell
  which one it is, is not stated.

## 2. Claims of the text without a theorem

| Where | Claim | What there is |
|---|---|---|
| §32 III | the equations of the circle, the straight line and the conic sections in S, and the areas that they enclose | the area of the circle, of figures under a line at a constant distance, and under any curve y = f(x) |
| §32 III | the surfaces of solids in general | plane figures, the sphere, the tube, F |
| §33 III | without A for some length a, a triangle given by x, y and the angle between them cannot be solved | the equations that would show it |
| §43 | the figures between parallels: bacn = zi², bdcn : bacn = tang z : z | bdcn = ri as a limit (§32 V) |
| §43 | the area between three lines parallel to each other in pairs is □ = πi² | □ as the limit of the triangles |
| §43 | ⊙s = tang² z · □ for every circle, and tang² z as the ratio of two uniform lines | the cases tang² z = m/n |
| §43 | the regular quadrilateral equal to □ (Fig. 23) | the eight triangles R, ½R, ¼R that make it up |
| §43 | §42 for all polygons ("facile ad quaelibet polygona extenso") | triangles |

## 3. Small consequences that are not stated

* §17: the plane of a circle on F is perpendicular to no other axis.
* §24: in S the ratio X takes every value above 1, so an arc cdf can be equal to any part of abe.
* §27: cd : ab = 1 : sin z, with z the angle of parallelism (used in §29 and §31, not stated by itself).
* §31: the equations that follow from the three "per eliminationem", collected in one theorem.

## 4. Proved in another way than Bolyai's

* §31 II, not by the limit; §37, not by Fig. 7; the unit area in §43, not by the strips of §32; the squared circle, not
  by §36–§38.

## 5. Not true, or beyond the tools

* §43, last sentence on figures: "quaevis figura rectilinea in polygonum regulare n laterum" is refuted for n = 3
  (`bolyai_43_regular`). For which n and which figures it holds is open here.
* §43, "et nonnisi": proved for rational tang² z (`bolyai_43_only`). For irrational algebraic values it needs the theorem of
  Gelfond and Schneider (1934).
* §32 III: the coefficient ½ printed for the solid is wrong; ⅛ is proved.
