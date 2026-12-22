# What is not proved yet

The Latin text of 1832 was read sentence by sentence against the statements of the Lean theorems (22 December 2026).
Sections that are not named here have no open claim that we know of.

## 1. The foundation

* Closed by `Space.lean` (22 December 2026): hyperbolic space is a checked model of the space S, Axiom XI in space is
  the negation of S, and the last sentence of the Appendix holds in space.
* **"Et quodnam S"** is proved for the planes (`plane_S_iso`): the planes of all spaces S are the same. That the spaces
  as a whole are the same is not stated.

## 2. Claims of the text without a theorem

| Where | Claim | What there is |
|---|---|---|
| §32 III | the equations of the circle, the straight line and the conic sections in S, and the areas that they enclose | the area of the circle, of figures under a line at a constant distance, and under any curve y = f(x) |
| §32 III | the surfaces of solids in general | plane figures, the sphere, the tube, F |
| §33 III | without A for some length a, a triangle given by x, y and the angle between them cannot be solved | the equations that would show it |
| §43 | tang² z as the ratio of two uniform lines, to be constructed for every circle | ⊙s = tang² z · □ for every circle (`bolyai_43_figures`); the construction where tang² z = m/n |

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
