import Mathlib

/-!
# Absolute geometry as a Lean structure (Tarski's axioms), with two models

Bolyai, §15: "Omnia, quae expresse non dicentur, in Σ vel in S esse; absolute enuntiari"
— a statement not marked Σ or S is meant ABSOLUTELY: true whether or not Euclid's Axiom XI
holds. This file makes "absolute" precise.

## The axioms

Tarski's system for plane geometry (as in Schwabhäuser–Szmielew–Tarski and the Coq library
GeoCoq): one sort of points and two relations,
* `Bet A B C` — B lies between A and C (B may coincide with A or C),
* `Cong A B C D` — the segments AB and CD are congruent.

Each axiom is a separate `Prop`, so a theorem can assume exactly the axioms it uses:
**its hypothesis list is its axiom footprint, checked by Lean** (cf. Layer 2 of the graph).

| Tarski | content | Hilbert group (as in our graph) |
|---|---|---|
| A1–A3, A5 | congruence | III |
| A4 | segment construction | III (with II) |
| A6, A7 | betweenness, inner Pasch | II |
| A8, A9 | lower / upper dimension (a plane) | I |
| A11 | continuity (Dedekind) | V |
| A10 | Euclid's axiom | IV — Axiom XI |

`IsAbsolute` = all but A10. Bolyai's Σ: `IsAbsolute ∧ A10`; his S: `IsAbsolute ∧ ¬A10`.

## The models (first step)

* `euclid` — the Euclidean plane ℝ²: segment betweenness, Cong by squared distances.
* `hyper` — the hyperboloid model of S (as in Sec21/29/31/43): Bet B on the geodesic segment
  AC (B a non-negative combination of A and C), Cong by the Minkowski form
  (cosh d = −⟨a, b⟩, so ⟨a, b⟩ = ⟨c, d⟩ iff d(a, b) = d(c, d)).

* `euclid3` — Euclidean space ℝ³, for the space axioms (`euclid3_absolute3`: A1–A8, A11, `Normal3`,
  `Upper3`), so the axioms used for §9 are consistent.

Proved: every absolute axiom (A1–A9, A11) in BOTH plane models; A10 in `euclid`, ¬A10 in `hyper`
(`hyper_not_a10`, an explicit configuration). Hence `euclid_isSigma`, `hyper_isS`, and
`axiomXI_not_provable` / `axiomXI_not_refutable`: Bolyai's last sentence ("impossibilitatem …
decidendi, num Σ aut aliquod S sit, demonstrare … occasioni magis idoneae reservatur").

STATUS: compiles (Lean 4 + Mathlib, 2026-12-14) — all theorems proved, no sorry.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute

/-- A Tarski geometry signature: points of type `P`, betweenness and congruence. -/
structure Tarski (P : Type*) where
  Bet : P → P → P → Prop
  Cong : P → P → P → P → Prop

namespace Tarski

variable {P : Type*} (G : Tarski P)

/-- A1 Pseudo-reflexivity of congruence: AB ≡ BA. -/
def A1 : Prop := ∀ A B : P, G.Cong A B B A
/-- A2 Inner transitivity of congruence. -/
def A2 : Prop := ∀ A B C D E F : P, G.Cong A B C D → G.Cong A B E F → G.Cong C D E F
/-- A3 Identity of congruence: a segment congruent to a null segment is null. -/
def A3 : Prop := ∀ A B C : P, G.Cong A B C C → A = B
/-- A4 Segment construction: AB can be extended beyond B by a segment congruent to CD. -/
def A4 : Prop := ∀ A B C D : P, ∃ E, G.Bet A B E ∧ G.Cong B E C D
/-- A5 The five-segment axiom (side-angle-side, in Tarski's form). -/
def A5 : Prop := ∀ A B C D A' B' C' D' : P, A ≠ B → G.Bet A B C → G.Bet A' B' C' →
  G.Cong A B A' B' → G.Cong B C B' C' → G.Cong A D A' D' → G.Cong B D B' D' →
  G.Cong C D C' D'
/-- A6 Identity of betweenness. -/
def A6 : Prop := ∀ A B : P, G.Bet A B A → A = B
/-- A7 Inner Pasch axiom. -/
def A7 : Prop := ∀ A B C X Y : P, G.Bet A X C → G.Bet B Y C →
  ∃ Z, G.Bet X Z B ∧ G.Bet Y Z A
/-- A8 Lower dimension: three non-collinear points exist. -/
def A8 : Prop := ∃ A B C : P, ¬G.Bet A B C ∧ ¬G.Bet B C A ∧ ¬G.Bet C A B
/-- A9 Upper dimension: three points equidistant from two distinct points are collinear. -/
def A9 : Prop := ∀ A B C X Y : P, X ≠ Y → G.Cong A X A Y → G.Cong B X B Y →
  G.Cong C X C Y → G.Bet A B C ∨ G.Bet B C A ∨ G.Bet C A B
/-- A10 **Euclid's axiom** (Tarski's form; equivalent to Axiom XI in absolute geometry). -/
def A10 : Prop := ∀ A B C D T : P, G.Bet A D T → G.Bet B D C → A ≠ D →
  ∃ X Y, G.Bet A B X ∧ G.Bet A C Y ∧ G.Bet X T Y
/-- A11 Continuity (Dedekind's axiom, second-order form). -/
def A11 : Prop := ∀ X Y : Set P, (∃ A, ∀ x ∈ X, ∀ y ∈ Y, G.Bet A x y) →
  ∃ B, ∀ x ∈ X, ∀ y ∈ Y, G.Bet x B y

/-- **Absolute geometry** (Bolyai's "absolute"): every axiom except Euclid's. -/
structure IsAbsolute : Prop where
  a1 : G.A1
  a2 : G.A2
  a3 : G.A3
  a4 : G.A4
  a5 : G.A5
  a6 : G.A6
  a7 : G.A7
  a8 : G.A8
  a9 : G.A9
  a11 : G.A11

/-- Bolyai's Σ: absolute geometry with Axiom XI. -/
def IsSigma : Prop := G.IsAbsolute ∧ G.A10
/-- Bolyai's S: absolute geometry with the negation of Axiom XI. -/
def IsS : Prop := G.IsAbsolute ∧ ¬G.A10

/-! ## First synthetic theorems, each with its exact axiom footprint
(Schwabhäuser–Szmielew–Tarski, Satz 2.1, 2.2, 2.3, 2.8, 3.1) -/

variable {G}

/-- Satz 2.1: AB ≡ AB.  Footprint: A1, A2. -/
theorem cong_refl (h1 : G.A1) (h2 : G.A2) (A B : P) : G.Cong A B A B :=
  h2 B A A B A B (h1 B A) (h1 B A)

/-- Satz 2.2: AB ≡ CD → CD ≡ AB.  Footprint: A1, A2. -/
theorem cong_symm (h1 : G.A1) (h2 : G.A2) {A B C D : P} (h : G.Cong A B C D) :
    G.Cong C D A B :=
  h2 A B C D A B h (cong_refl h1 h2 A B)

/-- Satz 2.3: AB ≡ CD → CD ≡ EF → AB ≡ EF.  Footprint: A1, A2. -/
theorem cong_trans (h1 : G.A1) (h2 : G.A2) {A B C D E F : P}
    (h : G.Cong A B C D) (h' : G.Cong C D E F) : G.Cong A B E F :=
  h2 C D A B E F (cong_symm h1 h2 h) h'

/-- Satz 2.8: AA ≡ BB.  Footprint: A3, A4. -/
theorem cong_null (h3 : G.A3) (h4 : G.A4) (A B : P) : G.Cong A A B B := by
  obtain ⟨E, -, hE⟩ := h4 B A B B
  have hAE : A = E := h3 A E B hE
  subst hAE
  exact hE

/-- Satz 3.1: B lies between A and B.  Footprint: A3, A4. -/
theorem bet_trivial (h3 : G.A3) (h4 : G.A4) (A B : P) : G.Bet A B B := by
  obtain ⟨E, hBet, hE⟩ := h4 A B B B
  have hBE : B = E := h3 B E B hE
  subst hBE
  exact hBet

/-! ## Synthetic development: the reformulation route

The first direction: re-derive Bolyai from the axioms alone, every theorem with its exact axiom
footprint (its hypothesis list). The route follows Schwabhäuser–Szmielew–Tarski (SST):
chapter 2 (congruence) and 3 (betweenness) below; next chapters 4–6 (collinearity, lines),
8 (perpendiculars), angles — and then Bolyai §1, the parallel as the limit of a rotating line,
which is where continuity (A11) enters. Nothing here uses a model. -/

/-- Satz 2.4: AB ≡ CD → BA ≡ CD.  Footprint: A1, A2. -/
theorem cong_left_comm (h1 : G.A1) (h2 : G.A2) {A B C D : P} (h : G.Cong A B C D) :
    G.Cong B A C D :=
  h2 A B B A C D (h1 A B) h

/-- Satz 2.5: AB ≡ CD → AB ≡ DC.  Footprint: A1, A2. -/
theorem cong_right_comm (h1 : G.A1) (h2 : G.A2) {A B C D : P} (h : G.Cong A B C D) :
    G.Cong A B D C :=
  cong_trans h1 h2 h (h1 C D)

/-- AB ≡ CD → BA ≡ DC.  Footprint: A1, A2. -/
theorem cong_comm (h1 : G.A1) (h2 : G.A2) {A B C D : P} (h : G.Cong A B C D) :
    G.Cong B A D C :=
  cong_right_comm h1 h2 (cong_left_comm h1 h2 h)

/-- Satz 2.13: CC ≡ AB → A = B.  Footprint: A1, A2, A3. -/
theorem eq_of_cong_null (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) {A B C : P}
    (h : G.Cong C C A B) : A = B :=
  h3 A B C (cong_symm h1 h2 h)

/-- Satz 2.11: segment addition — if B is between A and C, B' between A' and C', and the parts
are congruent, so are the wholes.  Footprint: A1–A5. -/
theorem seg_add (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    {A B C A' B' C' : P} (hb : G.Bet A B C) (hb' : G.Bet A' B' C')
    (e1 : G.Cong A B A' B') (e2 : G.Cong B C B' C') : G.Cong A C A' C' := by
  by_cases hAB : A = B
  · subst hAB
    have h' := eq_of_cong_null h1 h2 h3 e1
    subst h'
    exact e2
  · have h := h5 A B C A A' B' C' A' hAB hb hb' e1 e2 (cong_null h3 h4 A A')
      (cong_comm h1 h2 e1)
    exact cong_comm h1 h2 h

/-- Satz 2.12: segment construction is unique — on the ray from Q through A, beyond A, there is
only one point at a given distance from A.  Footprint: A1, A2, A3, A5. -/
theorem construction_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h5 : G.A5)
    {Q A X X' B C : P} (hQA : Q ≠ A) (hX : G.Bet Q A X) (eX : G.Cong A X B C)
    (hX' : G.Bet Q A X') (eX' : G.Cong A X' B C) : X = X' := by
  have e : G.Cong A X A X' := cong_trans h1 h2 eX (cong_symm h1 h2 eX')
  have h := h5 Q A X X Q A X' X hQA hX hX' (cong_refl h1 h2 Q A) e (cong_refl h1 h2 Q X)
    (cong_refl h1 h2 A X)
  exact (h3 X' X X (cong_symm h1 h2 h)).symm

/-- Satz 3.2: betweenness is symmetric.  Footprint: A3, A4, A6, A7. -/
theorem bet_symm (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {A B C : P}
    (h : G.Bet A B C) : G.Bet C B A := by
  obtain ⟨Z, hZ1, hZ2⟩ := h7 A B C B C h (bet_trivial h3 h4 B C)
  have e := h6 B Z hZ1
  subst e
  exact hZ2

/-- Satz 3.3: A lies between A and B.  Footprint: A3, A4, A6, A7. -/
theorem bet_trivial_left (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) (A B : P) :
    G.Bet A A B :=
  bet_symm h3 h4 h6 h7 (bet_trivial h3 h4 B A)

/-- Satz 3.4: if B is between A and C and A between B and C, then A = B.  Footprint: A6, A7. -/
theorem bet_antisymm (h6 : G.A6) (h7 : G.A7) {A B C : P} (h : G.Bet A B C)
    (h' : G.Bet B A C) : A = B := by
  obtain ⟨Z, hZ1, hZ2⟩ := h7 A B C B A h h'
  exact (h6 A Z hZ2).trans (h6 B Z hZ1).symm

/-- Satz 3.5: Bet A B D → Bet B C D → Bet A B C.  Footprint: A3, A4, A6, A7. -/
theorem bet_inner_trans (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {A B C D : P}
    (h : G.Bet A B D) (h' : G.Bet B C D) : G.Bet A B C := by
  obtain ⟨Z, hZ1, hZ2⟩ := h7 A B D B C h h'
  have e := h6 B Z hZ1
  subst e
  exact bet_symm h3 h4 h6 h7 hZ2

/-- Satz 3.6: Bet A B C → Bet A C D → Bet B C D.  Footprint: A3, A4, A6, A7. -/
theorem bet_trans_right (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {A B C D : P}
    (h : G.Bet A B C) (h' : G.Bet A C D) : G.Bet B C D :=
  bet_symm h3 h4 h6 h7
    (bet_inner_trans h3 h4 h6 h7 (bet_symm h3 h4 h6 h7 h') (bet_symm h3 h4 h6 h7 h))

/-- Satz 3.7: Bet A B C → Bet B C D → B ≠ C → Bet A C D (outer transitivity).
Footprint: A1–A7. -/
theorem bet_outer_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) {A B C D : P} (h : G.Bet A B C) (h' : G.Bet B C D)
    (hBC : B ≠ C) : G.Bet A C D := by
  obtain ⟨D', hD', eD'⟩ := h4 A C C D
  have hB : G.Bet B C D' := bet_trans_right h3 h4 h6 h7 h hD'
  have e : D = D' := construction_unique h1 h2 h3 h5 hBC h' (cong_refl h1 h2 C D) hB eD'
  rw [e]
  exact hD'

/-- Satz 3.13: there are two distinct points.  Footprint: A3, A4, A6, A7, A8. -/
theorem two_distinct (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) :
    ∃ A B : P, A ≠ B := by
  obtain ⟨A, B, C, hABC, -, -⟩ := h8
  refine ⟨A, B, fun e => hABC ?_⟩
  subst e
  exact bet_trivial_left h3 h4 h6 h7 A C

/-- Satz 3.14: every segment AB can be extended beyond B to a point C ≠ B.
Footprint: A1–A4, A6–A8. -/
theorem extend_distinct (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (A B : P) : ∃ C, G.Bet A B C ∧ B ≠ C := by
  obtain ⟨X, Y, hXY⟩ := two_distinct h3 h4 h6 h7 h8
  obtain ⟨C, hC, eC⟩ := h4 A B X Y
  refine ⟨C, hC, fun e => hXY ?_⟩
  subst e
  exact eq_of_cong_null h1 h2 h3 eC

/-! ### SST chapter 4: triangles, collinearity -/

/-- Congruence of triangles (point triples). -/
abbrev Cong3 (G : Tarski P) (A B C A' B' C' : P) : Prop :=
  G.Cong A B A' B' ∧ G.Cong A C A' C' ∧ G.Cong B C B' C'

/-- Collinearity: one of the three points lies between the other two. -/
abbrev Col (G : Tarski P) (A B C : P) : Prop :=
  G.Bet A B C ∨ G.Bet B C A ∨ G.Bet C A B

/-- Satz 4.2: the inner five-segment theorem.  Footprint: A1–A7. -/
theorem ifsc (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D A' B' C' D' : P} (hb : G.Bet A B C) (hb' : G.Bet A' B' C')
    (e1 : G.Cong A C A' C') (e2 : G.Cong B C B' C') (e3 : G.Cong A D A' D')
    (e4 : G.Cong C D C' D') : G.Cong B D B' D' := by
  by_cases hAC : A = C
  · subst hAC
    have eAB : A = B := h6 A B hb
    have eAC' : A' = C' := eq_of_cong_null h1 h2 h3 e1
    subst eAC'
    have eAB' : A' = B' := h6 A' B' hb'
    rw [← eAB, ← eAB']
    exact e3
  · obtain ⟨E, hE, eE⟩ := h4 A C A C
    obtain ⟨E', hE', eE'⟩ := h4 A' C' C E
    have hCE : C ≠ E := by
      intro h
      subst h
      exact hAC (eq_of_cong_null h1 h2 h3 eE)
    have eCE : G.Cong C E C' E' := cong_symm h1 h2 eE'
    have eED : G.Cong E D E' D' := h5 A C E D A' C' E' D' hAC hE hE' e1 eCE e3 e4
    have hb2 : G.Bet E C B := bet_symm h3 h4 h6 h7 (bet_trans_right h3 h4 h6 h7 hb hE)
    have hb2' : G.Bet E' C' B' := bet_symm h3 h4 h6 h7 (bet_trans_right h3 h4 h6 h7 hb' hE')
    exact h5 E C B D E' C' B' D' (Ne.symm hCE) hb2 hb2' (cong_comm h1 h2 eCE)
      (cong_comm h1 h2 e2) eED e4

/-- Satz 4.3: subtraction of segments — AC ≡ A'C' and BC ≡ B'C' give AB ≡ A'B'.
Footprint: A1–A7. -/
theorem cong_inner (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C A' B' C' : P} (hb : G.Bet A B C) (hb' : G.Bet A' B' C')
    (e1 : G.Cong A C A' C') (e2 : G.Cong B C B' C') : G.Cong A B A' B' := by
  have h := ifsc h1 h2 h3 h4 h5 h6 h7 hb hb' e1 e2 (cong_null h3 h4 A A') (cong_comm h1 h2 e1)
  exact cong_comm h1 h2 h

/-- Satz 4.5: a point between A and C can be transferred to any congruent segment A'C'.
Footprint: A1–A8. -/
theorem transfer (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' C' : P} (hb : G.Bet A B C) (e : G.Cong A C A' C') :
    ∃ B', G.Bet A' B' C' ∧ G.Cong3 A B C A' B' C' := by
  obtain ⟨D, hD, hAD⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 C' A'
  obtain ⟨B', hB', eB'⟩ := h4 D A' A B
  obtain ⟨C'', hC'', eC''⟩ := h4 D B' B C
  have hb1 : G.Bet A' B' C'' := bet_trans_right h3 h4 h6 h7 hB' hC''
  have hb2 : G.Bet D A' C'' := by
    by_cases hAB : A' = B'
    · rw [hAB]; exact hC''
    · exact bet_symm h3 h4 h6 h7 (bet_outer_trans h1 h2 h3 h4 h5 h6 h7
        (bet_symm h3 h4 h6 h7 hb1) (bet_symm h3 h4 h6 h7 hB') (Ne.symm hAB))
  have eAC : G.Cong A' C'' A C := seg_add h1 h2 h3 h4 h5 hb1 hb eB' eC''
  have hC : C'' = C' :=
    construction_unique h1 h2 h3 h5 (Ne.symm hAD) hb2 eAC (bet_symm h3 h4 h6 h7 hD)
      (cong_symm h1 h2 e)
  subst hC
  exact ⟨B', hb1, cong_symm h1 h2 eB', cong_symm h1 h2 eAC, cong_symm h1 h2 eC''⟩

/-- Satz 4.6: congruent triangles preserve betweenness.  Footprint: A1–A8. -/
theorem bet_of_cong3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' B' C' : P} (hb : G.Bet A B C)
    (hc : G.Cong3 A B C A' B' C') : G.Bet A' B' C' := by
  obtain ⟨eAB, eAC, eBC⟩ := hc
  obtain ⟨B'', hB'', eAB'', -, eBC''⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 hb eAC
  have e3 : G.Cong A' B'' A' B' := cong_trans h1 h2 (cong_symm h1 h2 eAB'') eAB
  have e4 : G.Cong C' B'' C' B' :=
    cong_comm h1 h2 (cong_trans h1 h2 (cong_symm h1 h2 eBC'') eBC)
  have k := ifsc h1 h2 h3 h4 h5 h6 h7 hB'' hB'' (cong_refl h1 h2 A' C')
    (cong_refl h1 h2 B'' C') e3 e4
  have e : B'' = B' := eq_of_cong_null h1 h2 h3 k
  rw [← e]
  exact hB''

/-- Collinearity is invariant under rotation of the triple (pure logic, no axioms). -/
theorem col_rot {A B C : P} (h : G.Col A B C) : G.Col B C A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Collinearity is invariant under swapping the first two points.  Footprint: A3, A4, A6, A7. -/
theorem col_swap (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {A B C : P}
    (h : G.Col A B C) : G.Col B A C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (bet_symm h3 h4 h6 h7 h))
  · exact Or.inr (Or.inl (bet_symm h3 h4 h6 h7 h))
  · exact Or.inl (bet_symm h3 h4 h6 h7 h)

/-- Satz 4.13: congruent triangles preserve collinearity.  Footprint: A1–A8. -/
theorem col_of_cong3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' B' C' : P} (h : G.Col A B C)
    (hc : G.Cong3 A B C A' B' C') : G.Col A' B' C' := by
  obtain ⟨eAB, eAC, eBC⟩ := hc
  rcases h with h | h | h
  · exact Or.inl (bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h ⟨eAB, eAC, eBC⟩)
  · exact Or.inr (Or.inl (bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h
      ⟨eBC, cong_comm h1 h2 eAB, cong_comm h1 h2 eAC⟩))
  · exact Or.inr (Or.inr (bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h
      ⟨cong_comm h1 h2 eAC, cong_comm h1 h2 eBC, eAB⟩))

/-- Satz 4.17: if C is collinear with A ≠ B, and both A and B are equidistant from P and Q,
so is C.  Footprint: A1–A7. -/
theorem l4_17 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C Pp Q : P} (hcol : G.Col A B C) (hAB : A ≠ B)
    (e1 : G.Cong A Pp A Q) (e2 : G.Cong B Pp B Q) : G.Cong C Pp C Q := by
  rcases hcol with h | h | h
  · exact h5 A B C Pp A B C Q hAB h h (cong_refl h1 h2 A B) (cong_refl h1 h2 B C) e1 e2
  · exact ifsc h1 h2 h3 h4 h5 h6 h7 h h (cong_refl h1 h2 B A) (cong_refl h1 h2 C A) e2 e1
  · exact h5 B A C Pp B A C Q (Ne.symm hAB) (bet_symm h3 h4 h6 h7 h)
      (bet_symm h3 h4 h6 h7 h) (cong_refl h1 h2 B A) (cong_refl h1 h2 A C) e2 e1

/-- Satz 4.18: a point C collinear with A ≠ B is determined by its distances from A and B.
Footprint: A1–A7. -/
theorem l4_18 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C C' : P} (hAB : A ≠ B) (hcol : G.Col A B C)
    (e1 : G.Cong A C A C') (e2 : G.Cong B C B C') : C = C' :=
  eq_of_cong_null h1 h2 h3 (l4_17 h1 h2 h3 h4 h5 h6 h7 hcol hAB e1 e2)

/-! ### SST chapter 5: the order of points on a line -/

/-- Satz 3.5b: Bet A B D → Bet B C D → Bet A C D.  Footprint: A1–A7. -/
theorem bet_exch2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D : P} (h : G.Bet A B D) (h' : G.Bet B C D) : G.Bet A C D := by
  by_cases hBC : B = C
  · rw [← hBC]; exact h
  · exact bet_outer_trans h1 h2 h3 h4 h5 h6 h7 (bet_inner_trans h3 h4 h6 h7 h h') h' hBC

/-- Satz 3.6b: Bet A B C → Bet A C D → Bet A B D.  Footprint: A1–A7. -/
theorem bet_exch3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D : P} (h : G.Bet A B C) (h' : G.Bet A C D) : G.Bet A B D :=
  bet_symm h3 h4 h6 h7
    (bet_exch2 h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 h') (bet_symm h3 h4 h6 h7 h))

/-- **Satz 5.1** (Gupta): two points C, D beyond B on the ray from A are ordered — one of them
lies between A and the other. Once an axiom of Tarski's, proved from the others by H. N. Gupta
(1965). Proof: C' beyond D and D' beyond C at distance CD make a rhombus C D' C' D whose
diagonals meet at their common midpoint E; three more points P, R, Q then collapse it, forcing
C = C' or D = D'.  Footprint: A1–A7. -/
theorem l5_1 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D : P} (hAB : A ≠ B) (hC : G.Bet A B C) (hD : G.Bet A B D) :
    G.Bet A C D ∨ G.Bet A D C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  have clc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X Z W := fun h => cong_left_comm h1 h2 h
  have crc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong X Y W Z := fun h => cong_right_comm h1 h2 h
  have ct : ∀ {X Y Z W U V : P}, G.Cong X Y Z W → G.Cong Z W U V → G.Cong X Y U V :=
    fun h h' => cong_trans h1 h2 h h'
  by_cases hBC : B = C
  · left; rw [← hBC]; exact hD
  by_cases hCD : C = D
  · left; rw [← hCD]; exact bet_trivial h3 h4 A C
  obtain ⟨C', hC', eC'⟩ := h4 A D C D
  obtain ⟨D', hD', eD'⟩ := h4 A C C D
  by_cases hCC : C = C'
  · right; rw [hCC]; exact hC'
  by_cases hDD : D = D'
  · left; rw [hDD]; exact hD'
  obtain ⟨B', hB', eB'⟩ := h4 A C' C B
  obtain ⟨B'', hB'', eB''⟩ := h4 A D' D B
  -- betweenness bookkeeping
  have bBDC' : G.Bet B D C' := bet_trans_right h3 h4 h6 h7 hD hC'
  have bB''D'C : G.Bet B'' D' C := bs (bet_trans_right h3 h4 h6 h7 hD' hB'')
  have bABC' : G.Bet A B C' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hD hC'
  have bBC'B' : G.Bet B C' B' := bet_trans_right h3 h4 h6 h7 bABC' hB'
  have bACB'' : G.Bet A C B'' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hD' hB''
  have bBCB'' : G.Bet B C B'' := bet_trans_right h3 h4 h6 h7 hC bACB''
  have bABB' : G.Bet A B B' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bABC' hB'
  have bABB'' : G.Bet A B B'' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hC bACB''
  -- B' = B''
  have k1 : G.Cong B D B'' D' := cc (cs eB'')
  have k2 : G.Cong D C' D' C := crc (ct eC' (cs eD'))
  have k3 : G.Cong B C' B'' C := seg_add h1 h2 h3 h4 h5 bBDC' bB''D'C k1 k2
  have k4 : G.Cong B B' B'' B := seg_add h1 h2 h3 h4 h5 bBC'B' (bs bBCB'') k3 eB'
  have hB'B'' : B' = B'' :=
    construction_unique h1 h2 h3 h5 hAB bABB' (crc k4) bABB'' (cong_refl h1 h2 B B'')
  rw [← hB'B''] at k3 bBCB''
  -- the rhombus C D' C' D
  have bBCD' : G.Bet B C D' := bet_trans_right h3 h4 h6 h7 hC hD'
  have bB'C'D : G.Bet B' C' D := bs (bet_trans_right h3 h4 h6 h7 hC' hB')
  have k5 : G.Cong B C B' C' := cc (cs eB')
  have k6 : G.Cong C D' C' D := ct eD' (cs (clc eC'))
  have k7 : G.Cong D' C' D C := h5 B C D' C' B' C' D C hBC bBCD' bB'C'D k5 k6 k3 (h1 C C')
  -- its diagonals meet at E, the midpoint of both
  obtain ⟨E, hE1, hE2⟩ := h7 D' C' B C D (bs bBCD') (bs bBDC')
  have mE1 : G.Cong E C E C' :=
    ifsc h1 h2 h3 h4 h5 h6 h7 hE2 hE2 (cong_refl h1 h2 D D') (cong_refl h1 h2 E D')
      (clc (cs eC')) (ct (clc eD') (cs (crc k7)))
  have mE2 : G.Cong E D E D' :=
    ifsc h1 h2 h3 h4 h5 h6 h7 hE1 hE1 (cong_refl h1 h2 C C') (cong_refl h1 h2 E C')
      (cs eD') (ct (clc eC') (cs (cc k7)))
  -- the points P, R, Q
  obtain ⟨Pp, hP, eP⟩ := h4 C' C C D'
  obtain ⟨R, hR, eR⟩ := h4 D' C C E
  obtain ⟨Q, hQ, eQ⟩ := h4 Pp R R Pp
  have hD'C : D' ≠ C := by
    intro e
    rw [e] at eD'
    exact hCD (eq_of_cong_null h1 h2 h3 eD')
  have bPCE : G.Bet Pp C E := bet_inner_trans h3 h4 h6 h7 (bs hP) hE1
  have k8 : G.Cong R Pp E D' :=
    h5 D' C R Pp Pp C E D' hD'C hR bPCE (cc (cs eP)) eR (h1 D' Pp) eP
  have k9 : G.Cong R Q E D := ct (ct eQ k8) (cs mE2)
  by_cases hD'E : D' = E
  · exfalso
    apply hDD
    rw [hD'E] at mE2
    have e := h3 E D E mE2
    rw [hD'E, e]
  have k10 : G.Cong D C Q C :=
    h5 D' E D C Pp R Q C hD'E (bs hE2) hQ (cc (cs k8)) (cs k9) (cc (cs eP)) (cc (cs eR))
  have k11 : G.Cong C Pp C Q := ct (ct eP eD') (cc k10)
  by_cases hRC : R = C
  · exfalso
    apply hCC
    rw [hRC] at eR
    have hCE : C = E := eq_of_cong_null h1 h2 h3 eR
    rw [← hCE] at mE1
    exact eq_of_cong_null h1 h2 h3 mE1
  · have hBB' : B ≠ B' := by
      intro e
      rw [← e] at bBCB''
      exact hBC (h6 B C bBCB'')
    have q1 : G.Cong D' Pp D' Q :=
      l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs hR)) hRC (cs eQ) k11
    have q2 : G.Cong B Pp B Q :=
      l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs bBCD')) hD'C q1 k11
    have q3 : G.Cong B' Pp B' Q :=
      l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inl bBCB'') hBC q2 k11
    have q4 : G.Cong C' Pp C' Q :=
      l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bs bBC'B'))) hBB' q2 q3
    have hPQ : Pp = Q := l4_18 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hCC) (Or.inl hP) q4 k11
    rw [← hPQ] at hQ k9
    have hPR : Pp = R := h6 Pp R hQ
    rw [← hPR] at k8 k9
    have e1 := eq_of_cong_null h1 h2 h3 k8
    have e2 := eq_of_cong_null h1 h2 h3 k9
    exact absurd (e2.symm.trans e1) hDD

/-- Satz 5.2: Bet A B C → Bet A B D → A ≠ B → Bet B C D ∨ Bet B D C.  Footprint: A1–A7. -/
theorem l5_2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D : P} (hAB : A ≠ B) (hC : G.Bet A B C) (hD : G.Bet A B D) :
    G.Bet B C D ∨ G.Bet B D C := by
  rcases l5_1 h1 h2 h3 h4 h5 h6 h7 hAB hC hD with h | h
  · exact Or.inl (bet_trans_right h3 h4 h6 h7 hC h)
  · exact Or.inr (bet_trans_right h3 h4 h6 h7 hD h)

/-- Satz 5.3: two points B, C on a segment AD are ordered from A.  Footprint: A1–A8. -/
theorem l5_3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D : P} (hB : G.Bet A B D) (hC : G.Bet A C D) :
    G.Bet A B C ∨ G.Bet A C B := by
  obtain ⟨Pp, hP, hAP⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 D A
  have bPAD : G.Bet Pp A D := bet_symm h3 h4 h6 h7 hP
  exact l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hAP) (bet_inner_trans h3 h4 h6 h7 bPAD hB)
    (bet_inner_trans h3 h4 h6 h7 bPAD hC)

/-! ### SST chapter 6: rays and lines -/

/-- `Out O A B`: A and B lie on the same ray from O (both ≠ O). -/
abbrev Out (G : Tarski P) (O A B : P) : Prop :=
  A ≠ O ∧ B ≠ O ∧ (G.Bet O A B ∨ G.Bet O B A)

/-- Satz 6.5: a ray contains its points.  Footprint: A3, A4. -/
theorem out_refl (h3 : G.A3) (h4 : G.A4) {O A : P} (h : A ≠ O) : G.Out O A A :=
  ⟨h, h, Or.inl (bet_trivial h3 h4 O A)⟩

/-- Satz 6.6: symmetry (pure logic). -/
theorem out_symm {O A B : P} (h : G.Out O A B) : G.Out O B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Satz 6.7: transitivity — a ray is determined by any of its points.  Footprint: A1–A8. -/
theorem out_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {O A B C : P} (hab : G.Out O A B) (hbc : G.Out O B C) :
    G.Out O A C := by
  obtain ⟨hA, hB, h⟩ := hab
  obtain ⟨-, hC, h'⟩ := hbc
  refine ⟨hA, hC, ?_⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (bet_exch3 h1 h2 h3 h4 h5 h6 h7 h h')
  · exact l5_3 h1 h2 h3 h4 h5 h6 h7 h8 h h'
  · exact l5_1 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hB) h h'
  · exact Or.inr (bet_exch3 h1 h2 h3 h4 h5 h6 h7 h' h)

/-- Satz 6.2 (⇐): if O is between A and C and between B and C, then A, B are on one ray from O.
Footprint: A1–A7. -/
theorem out_of_bet_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {O A B C : P} (hA : A ≠ O) (hB : B ≠ O) (hC : C ≠ O) (ha : G.Bet A O C)
    (hb : G.Bet B O C) : G.Out O A B :=
  ⟨hA, hB, l5_2 h1 h2 h3 h4 h5 h6 h7 hC (bet_symm h3 h4 h6 h7 ha) (bet_symm h3 h4 h6 h7 hb)⟩

/-- Satz 6.2 (⇒): if A, B are on one ray from O and O is between A and C, then O is between
B and C.  Footprint: A1–A7. -/
theorem bet_of_out_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {O A B C : P} (hout : G.Out O A B) (h : G.Bet A O C) : G.Bet B O C := by
  obtain ⟨hA, -, hb⟩ := hout
  have hc : G.Bet C O A := bet_symm h3 h4 h6 h7 h
  rcases hb with hb | hb
  · exact bet_symm h3 h4 h6 h7
      (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hc (bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hc hb (Ne.symm hA)))
  · exact bet_symm h3 h4 h6 h7 (bet_inner_trans h3 h4 h6 h7 hc hb)

/-- Points of a ray are collinear with its origin.  Footprint: A3, A4, A6, A7. -/
theorem col_of_out (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {O A B : P}
    (h : G.Out O A B) : G.Col O A B := by
  rcases h.2.2 with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (bet_symm h3 h4 h6 h7 h))

/-- Satz 6.4 (⇒, second half): the origin of a ray is not between two of its points.
Footprint: A3, A4, A6, A7. -/
theorem not_bet_of_out (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {O A B : P}
    (h : G.Out O A B) : ¬ G.Bet A O B := by
  intro hb
  obtain ⟨hA, hB, h'⟩ := h
  rcases h' with h' | h'
  · exact hA (bet_antisymm h6 h7 h' hb).symm
  · exact hB (bet_antisymm h6 h7 h' (bet_symm h3 h4 h6 h7 hb)).symm

/-- Satz 6.4 (⇐): collinear, distinct from O, and O not between them ⇒ on one ray.
Footprint: A3, A4, A6, A7. -/
theorem out_of_col (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {O A B : P} (hA : A ≠ O)
    (hB : B ≠ O) (hcol : G.Col A O B) (hn : ¬ G.Bet A O B) : G.Out O A B := by
  refine ⟨hA, hB, ?_⟩
  rcases hcol with h | h | h
  · exact absurd h hn
  · exact Or.inr h
  · exact Or.inl (bet_symm h3 h4 h6 h7 h)

/-- Two points collinear with O (and ≠ O) are on one ray from O or on opposite rays.
Footprint: A3, A4, A6, A7. -/
theorem bet_or_out (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {O A B : P} (hA : A ≠ O)
    (hB : B ≠ O) (hcol : G.Col A O B) : G.Bet A O B ∨ G.Out O A B := by
  by_cases h : G.Bet A O B
  · exact Or.inl h
  · exact Or.inr (out_of_col h3 h4 h6 h7 hA hB hcol h)

/-- If B is between A and C and AB ≡ AC, then B = C.  Footprint: A1–A7. -/
theorem between_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C : P} (h : G.Bet A B C) (e : G.Cong A B A C) : B = C := by
  have k := cong_inner h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 h) (bet_trivial_left h3 h4 h6 h7 C A)
    (cong_refl h1 h2 C A) (cong_comm h1 h2 e)
  exact (h3 C B C k).symm

/-- Satz 6.11 (existence): on every ray from A there is a point at any given distance BC.
Footprint: A1–A8. -/
theorem out_construct (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A R B C : P} (hRA : R ≠ A) (hBC : B ≠ C) :
    ∃ X, G.Out A X R ∧ G.Cong A X B C := by
  obtain ⟨Q, hQ, hAQ⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 R A
  obtain ⟨X, hX, eX⟩ := h4 Q A B C
  have hXA : X ≠ A := by
    intro e
    rw [e] at eX
    exact hBC (eq_of_cong_null h1 h2 h3 eX)
  exact ⟨X, out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hXA hRA (Ne.symm hAQ) (bet_symm h3 h4 h6 h7 hX) hQ, eX⟩

/-- Two points on one ray at the same distance from its origin coincide.  Footprint: A1–A7. -/
theorem out_cong_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A X Y : P} (hout : G.Out A X Y) (e : G.Cong A X A Y) : X = Y := by
  obtain ⟨-, -, h⟩ := hout
  rcases h with h | h
  · exact between_cong h1 h2 h3 h4 h5 h6 h7 h e
  · exact (between_cong h1 h2 h3 h4 h5 h6 h7 h (cong_symm h1 h2 e)).symm

/-- Satz 6.11 (uniqueness).  Footprint: A1–A8. -/
theorem out_construct_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A R B C X Y : P} (hX : G.Out A X R)
    (hY : G.Out A Y R) (eX : G.Cong A X B C) (eY : G.Cong A Y B C) : X = Y :=
  out_cong_eq h1 h2 h3 h4 h5 h6 h7 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 hX (out_symm hY)) (cong_trans h1 h2 eX (cong_symm h1 h2 eY))

/-- Satz 6.16-type: collinearity is transitive along a line — if C and D are on the line AB
(A ≠ B), then A, C, D are collinear.  Footprint: A1–A8. -/
theorem col_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D : P} (hAB : A ≠ B) (hC : G.Col A B C)
    (hD : G.Col A B D) : G.Col A C D := by
  by_cases hCA : C = A
  · rw [hCA]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 A D)
  by_cases hDA : D = A
  · rw [hDA]; exact Or.inr (Or.inl (bet_trivial h3 h4 C A))
  have hBA : B ≠ A := Ne.symm hAB
  rcases bet_or_out h3 h4 h6 h7 hCA hBA (col_rot (col_rot hC)) with hc | hc <;>
  rcases bet_or_out h3 h4 h6 h7 hDA hBA (col_rot (col_rot hD)) with hd | hd
  · exact col_of_out h3 h4 h6 h7 (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hCA hDA hBA hc hd)
  · exact Or.inr (Or.inr (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm hd) (bet_symm h3 h4 h6 h7 hc)))
  · exact Or.inr (Or.inr (bet_symm h3 h4 h6 h7
      (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm hc) (bet_symm h3 h4 h6 h7 hd))))
  · exact col_of_out h3 h4 h6 h7 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 hc (out_symm hd))

/-- The same, seen from B: if C and D are on the line AB (A ≠ B), then B, C, D are collinear.
Footprint: A1–A8. -/
theorem col_trans2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D : P} (hAB : A ≠ B) (hC : G.Col A B C)
    (hD : G.Col A B D) : G.Col B C D :=
  col_trans h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (col_swap h3 h4 h6 h7 hC) (col_swap h3 h4 h6 h7 hD)

/-- Three points on the line XY (X ≠ Y) are collinear.  Footprint: A1–A8. -/
theorem col3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {X Y A B C : P} (hXY : X ≠ Y) (hA : G.Col X Y A)
    (hB : G.Col X Y B) (hC : G.Col X Y C) : G.Col A B C := by
  by_cases hXA : X = A
  · rw [← hXA]
    exact col_trans2 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXY) (col_swap h3 h4 h6 h7 hB) (col_swap h3 h4 h6 h7 hC)
  · exact col_trans2 h1 h2 h3 h4 h5 h6 h7 h8 hXA (col_trans h1 h2 h3 h4 h5 h6 h7 h8 hXY hA hB) (col_trans h1 h2 h3 h4 h5 h6 h7 h8 hXY hA hC)

/-- Satz 6.21: two distinct lines meet in at most one point — if C is off the line AB and
C ≠ D, the lines AB and CD have at most one common point.  Footprint: A1–A8. -/
theorem l6_21 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D X Y : P} (hAB : A ≠ B) (hCD : C ≠ D)
    (hnc : ¬ G.Col A B C) (hX1 : G.Col A B X) (hY1 : G.Col A B Y) (hX2 : G.Col C D X)
    (hY2 : G.Col C D Y) : X = Y := by
  by_contra hXY
  have kA : G.Col X Y A :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB hX1 hY1 (Or.inr (Or.inl (bet_trivial h3 h4 B A)))
  have kB : G.Col X Y B := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB hX1 hY1 (Or.inl (bet_trivial h3 h4 A B))
  have kC : G.Col X Y C := col3 h1 h2 h3 h4 h5 h6 h7 h8 hCD hX2 hY2 (Or.inr (Or.inl (bet_trivial h3 h4 D C)))
  exact hnc (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY kA kB kC)

/-! ### SST chapter 7: midpoints and point reflection -/

/-- `Midpoint M A B`: M is between A and B, equally far from both. -/
abbrev Midpoint (G : Tarski P) (M A B : P) : Prop := G.Bet A M B ∧ G.Cong A M M B

/-- Satz 7.2: the midpoint relation is symmetric in the endpoints.  Footprint: A1–A4, A6, A7. -/
theorem midpoint_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7)
    {M A B : P} (h : G.Midpoint M A B) : G.Midpoint M B A :=
  ⟨bet_symm h3 h4 h6 h7 h.1, cong_comm h1 h2 (cong_symm h1 h2 h.2)⟩

/-- Satz 7.3: M is the midpoint of AA only if M = A.  Footprint: A6. -/
theorem midpoint_self (h6 : G.A6) {M A : P} (h : G.Midpoint M A A) : M = A :=
  (h6 A M h.1).symm

/-- Satz 7.4 (existence): every point A has a mirror image in M.  Footprint: A1, A2, A4. -/
theorem reflect_exists (h1 : G.A1) (h2 : G.A2) (h4 : G.A4) (M A : P) :
    ∃ A', G.Midpoint M A A' := by
  obtain ⟨E, hE, eE⟩ := h4 A M A M
  exact ⟨E, hE, cong_symm h1 h2 eE⟩

/-- Satz 7.4 (uniqueness): the mirror image of A in M is unique.  Footprint: A1, A2, A3, A5. -/
theorem reflect_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h5 : G.A5) {M A B B' : P}
    (h : G.Midpoint M A B) (h' : G.Midpoint M A B') : B = B' := by
  by_cases hAM : A = M
  · rw [hAM] at h h'
    exact (eq_of_cong_null h1 h2 h3 h.2).symm.trans (eq_of_cong_null h1 h2 h3 h'.2)
  · exact construction_unique h1 h2 h3 h5 hAM h.1 (cong_symm h1 h2 h.2) h'.1
      (cong_symm h1 h2 h'.2)

/-- **Satz 7.13**: point reflection is an isometry — if M is the midpoint of AA' and of BB',
then AB ≡ A'B'. Proof (SST, after Gupta): extend both segments through M to X, X' and Y, Y',
all at distance AM + BM from M; the outer five-segment axiom gives XY' … X'Y ≡ YX, and two
inner five-segment steps bring it back to AB ≡ A'B'.  Footprint: A1–A7. -/
theorem l7_13 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {M A A' B B' : P} (hA : G.Midpoint M A A') (hB : G.Midpoint M B B') :
    G.Cong A B A' B' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  have clc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X Z W := fun h => cong_left_comm h1 h2 h
  have crc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong X Y W Z := fun h => cong_right_comm h1 h2 h
  have ct : ∀ {X Y Z W U V : P}, G.Cong X Y Z W → G.Cong Z W U V → G.Cong X Y U V :=
    fun h h' => cong_trans h1 h2 h h'
  have mA : G.Bet A' M A := bs hA.1
  have eA : G.Cong M A M A' := clc hA.2
  have mB : G.Bet B' M B := bs hB.1
  have eB : G.Cong M B M B' := clc hB.2
  by_cases hMA : M = A
  · rw [← hMA] at hA ⊢
    have e : M = A' := eq_of_cong_null h1 h2 h3 hA.2
    rw [← e]
    exact eB
  obtain ⟨X, hX, eX⟩ := h4 A' A B M
  obtain ⟨X', hX', eX'⟩ := h4 X A' B M
  obtain ⟨Y, hY, eY⟩ := h4 B' B A M
  obtain ⟨Y', hY', eY'⟩ := h4 Y B' A M
  have bMAX : G.Bet M A X := bet_trans_right h3 h4 h6 h7 mA hX
  have bXMA' : G.Bet X M A' := bs (bet_exch3 h1 h2 h3 h4 h5 h6 h7 mA hX)
  have bMA'X' : G.Bet M A' X' := bet_trans_right h3 h4 h6 h7 bXMA' hX'
  have bXMX' : G.Bet X M X' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bXMA' hX'
  have bMBY : G.Bet M B Y := bet_trans_right h3 h4 h6 h7 mB hY
  have bYMB' : G.Bet Y M B' := bs (bet_exch3 h1 h2 h3 h4 h5 h6 h7 mB hY)
  have bMB'Y' : G.Bet M B' Y' := bet_trans_right h3 h4 h6 h7 bYMB' hY'
  have bYMY' : G.Bet Y M Y' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bYMB' hY'
  have c1 : G.Cong M X M X' := seg_add h1 h2 h3 h4 h5 bMAX bMA'X' eA (ct eX (cs eX'))
  have c2 : G.Cong M Y M Y' := seg_add h1 h2 h3 h4 h5 bMBY bMB'Y' eB (ct eY (cs eY'))
  have c3 : G.Cong X M M Y := seg_add h1 h2 h3 h4 h5 (bs bMAX) bMBY (cc eX) (cs eY)
  have hXM : X ≠ M := by
    intro e
    rw [e] at bMAX
    exact hMA (h6 M A bMAX)
  have k : G.Cong X' Y' Y X :=
    h5 X M X' Y' Y' M Y X hXM bXMX' (bs bYMY') (crc (ct c3 c2)) (ct (cs c1) (clc c3))
      (h1 X Y') (ct (cs c2) (cs (clc c3)))
  have k1 : G.Cong B X B' X' :=
    ifsc h1 h2 h3 h4 h5 h6 h7 (bs bMBY) (bs bMB'Y') (cc c2) (cc eB) (crc (cs k)) c1
  exact ifsc h1 h2 h3 h4 h5 h6 h7 (bs bMAX) (bs bMA'X') (cc c1) (cc eA) (cc k1) eB

/-- Satz 7.15: point reflection preserves betweenness.  Footprint: A1–A8. -/
theorem l7_15 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {M A B C A' B' C' : P} (hA : G.Midpoint M A A')
    (hB : G.Midpoint M B B') (hC : G.Midpoint M C C') (h : G.Bet A B C) : G.Bet A' B' C' :=
  bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 hA hB, l7_13 h1 h2 h3 h4 h5 h6 h7 hA hC, l7_13 h1 h2 h3 h4 h5 h6 h7 hB hC⟩

/-- Satz 7.16: point reflection preserves congruence.  Footprint: A1–A7. -/
theorem l7_16 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {M A B C D A' B' C' D' : P} (hA : G.Midpoint M A A') (hB : G.Midpoint M B B')
    (hC : G.Midpoint M C C') (hD : G.Midpoint M D D') (h : G.Cong A B C D) :
    G.Cong A' B' C' D' :=
  cong_trans h1 h2 (cong_trans h1 h2 (cong_symm h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 hA hB)) h) (l7_13 h1 h2 h3 h4 h5 h6 h7 hC hD)

/-- Satz 4.19: if B is between A and C, a point D with AD ≡ AB and CD ≡ CB is B itself.
Footprint: A1–A7. -/
theorem l4_19 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C D : P} (hb : G.Bet A B C) (e1 : G.Cong A B A D) (e2 : G.Cong C B C D) :
    B = D := by
  by_cases hAC : A = C
  · rw [← hAC] at hb
    have eAB : A = B := h6 A B hb
    rw [← eAB] at e1
    exact eAB.symm.trans (eq_of_cong_null h1 h2 h3 e1)
  · exact l4_18 h1 h2 h3 h4 h5 h6 h7 hAC (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 hb))) e1 e2

/-- Satz 7.17: a segment has at most one midpoint. Proof: reflect the second midpoint M' in the
first; the image has the same distances from A and B as M', so by 4.19 it is M' itself.
Footprint: A1–A7. -/
theorem l7_17 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {M M' A B : P} (h : G.Midpoint M A B) (h' : G.Midpoint M' A B) : M = M' := by
  obtain ⟨x, hx⟩ := reflect_exists h1 h2 h4 M M'
  have k1 : G.Cong A M' B x := l7_13 h1 h2 h3 h4 h5 h6 h7 h hx
  have k2 : G.Cong B M' A x := l7_13 h1 h2 h3 h4 h5 h6 h7 (midpoint_symm h1 h2 h3 h4 h6 h7 h) hx
  have e : M' = x := l4_19 h1 h2 h3 h4 h5 h6 h7 h'.1
    (cong_trans h1 h2 (cong_right_comm h1 h2 h'.2) k2)
    (cong_trans h1 h2 (cong_right_comm h1 h2 (cong_comm h1 h2 (cong_symm h1 h2 h'.2))) k1)
  rw [← e] at hx
  exact midpoint_self h6 hx

/-- Satz 7.20: on a line, a point M equidistant from A and B is their midpoint (or A = B).
Footprint: A1–A7. -/
theorem l7_20 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A M B : P} (hcol : G.Col A M B) (e : G.Cong M A M B) :
    A = B ∨ G.Midpoint M A B := by
  rcases hcol with h | h | h
  · exact Or.inr ⟨h, cong_left_comm h1 h2 e⟩
  · exact Or.inl (between_cong h1 h2 h3 h4 h5 h6 h7 h (cong_symm h1 h2 e)).symm
  · exact Or.inl (between_cong h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 h) e)

/-- Satz 7.25: if C is equidistant from A and B, the segment AB has a midpoint. Proof (SST):
extend CA by AP and CB by BQ ≡ AP; then AQ ≡ BP and the crossing point R of AQ and BP is
equidistant from A and B (it is unique by 6.21); the point X where CR meets AB is the midpoint.
Footprint: A1–A8. -/
theorem l7_25 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (e : G.Cong C A C B) : ∃ X, G.Midpoint X A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  by_cases hcol : G.Col A B C
  · rcases l7_20 h1 h2 h3 h4 h5 h6 h7 (col_rot (col_swap h3 h4 h6 h7 hcol)) e with h | h
    · rw [h]; exact ⟨B, bet_trivial h3 h4 B B, cong_refl h1 h2 B B⟩
    · exact ⟨C, h⟩
  have hAB : A ≠ B := by
    intro h; rw [h] at hcol; exact hcol (Or.inl (bet_trivial_left h3 h4 h6 h7 B C))
  have hCA : C ≠ A := by
    intro h; rw [h] at hcol; exact hcol (Or.inr (Or.inl (bet_trivial h3 h4 B A)))
  obtain ⟨Pp, hP, hAP⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 C A
  obtain ⟨Q, hQ, eQ⟩ := h4 C B A Pp
  have hBQ : B ≠ Q := by
    intro h; rw [← h] at eQ; exact hAP (eq_of_cong_null h1 h2 h3 eQ)
  have hAQ : A ≠ Q := by
    intro h; rw [← h] at hQ
    exact hAB (between_cong h1 h2 h3 h4 h5 h6 h7 hQ (cs e)).symm
  have hBP : B ≠ Pp := by
    intro h; rw [← h] at hP
    exact hAB (between_cong h1 h2 h3 h4 h5 h6 h7 hP e)
  -- AQ ≡ BP
  have kPB : G.Cong Pp B Q A :=
    h5 C A Pp B C B Q A hCA hP hQ e (cs eQ) (cs e) (h1 A B)
  -- R = AQ ∩ BP, and X on AB with R, X, C in line
  obtain ⟨R, hR1, hR2⟩ := h7 Pp Q C A B (bs hP) (bs hQ)
  obtain ⟨X, hX1, hX2⟩ := h7 A C Q R B hR1 hQ
  -- RA ≡ RB
  obtain ⟨R', hR', eR⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 hR1 (cs (cc kPB))
  obtain ⟨eAR, -, eRQ⟩ := eR
  have i1 : G.Cong R' A R B :=
    ifsc h1 h2 h3 h4 h5 h6 h7 hR' hR1 (cc kPB) (cs eRQ) (h1 B A) (cc (cs eQ))
  have i2 : G.Cong R' Q R Pp :=
    ifsc h1 h2 h3 h4 h5 h6 h7 hR' hR1 (cc kPB) (cs eRQ) eQ (h1 Pp Q)
  have cR' : G.Col A R' Q :=
    col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 (Or.inl hR2) ⟨cs (cc i1), cc kPB, cs i2⟩
  have hnc : ¬ G.Col A Q B := by
    intro h
    exact hcol (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ (col_swap h3 h4 h6 h7 (col_rot h)) (Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
      (col_rot (Or.inl hQ)))
  have hRR : R = R' :=
    l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAQ hBP hnc (Or.inr (Or.inl (bs hR1)))
      (col_swap h3 h4 h6 h7 (col_rot (col_rot cR')))
      (Or.inr (Or.inl (bs hR2))) (Or.inr (Or.inl (bs hR')))
  rw [← hRR] at eAR
  have eRAB : G.Cong R A R B := cc eAR
  -- X is equidistant from A and B
  have eX : G.Cong X A X B := by
    by_cases hRC : R = C
    · rw [hRC] at hX1
      rw [← h6 C X hX1]
      exact e
    · exact l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bs hX1))) hRC eRAB e
  exact ⟨X, bs hX2, cong_left_comm h1 h2 eX⟩

/-! ### SST chapter 5 (continued): comparing segments -/

/-- `Le A B C D`: the segment AB is at most CD — some y between C and D has AB ≡ Cy. -/
abbrev Le (G : Tarski P) (A B C D : P) : Prop := ∃ y, G.Bet C y D ∧ G.Cong A B C y

/-- `Lt A B C D`: AB is shorter than CD. -/
abbrev Lt (G : Tarski P) (A B C D : P) : Prop := G.Le A B C D ∧ ¬ G.Cong A B C D

/-- Satz 5.5 (⇒): AB ≤ CD gives an extension of AB to the length of CD.  Footprint: A1–A5. -/
theorem le_ext (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) {A B C D : P}
    (h : G.Le A B C D) : ∃ x, G.Bet A B x ∧ G.Cong A x C D := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨x, hx, ex⟩ := h4 A B y D
  exact ⟨x, hx, seg_add h1 h2 h3 h4 h5 hx hy ey ex⟩

/-- Satz 5.5 (⇐).  Footprint: A1–A8. -/
theorem le_of_ext (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D : P} (h : ∃ x, G.Bet A B x ∧ G.Cong A x C D) :
    G.Le A B C D := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, hc⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 hx ex
  exact ⟨y, hy, hc.1⟩

/-- Satz 5.7: AB ≤ AB.  Footprint: A1–A4. -/
theorem le_refl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (A B : P) : G.Le A B A B :=
  ⟨B, bet_trivial h3 h4 A B, cong_refl h1 h2 A B⟩

/-- A part is at most the whole: Bet A B C → AB ≤ AC.  Footprint: A1, A2. -/
theorem le_of_bet (h1 : G.A1) (h2 : G.A2) {A B C : P} (h : G.Bet A B C) : G.Le A B A C :=
  ⟨B, h, cong_refl h1 h2 A B⟩

/-- The null segment is at most every segment.  Footprint: A3, A4, A6, A7. -/
theorem le_zero (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) (A C D : P) : G.Le A A C D :=
  ⟨C, bet_trivial_left h3 h4 h6 h7 C D, cong_null h3 h4 A C⟩

/-- Satz 5.6: ≤ respects congruence.  Footprint: A1–A8. -/
theorem le_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D A' B' C' D' : P} (h : G.Le A B C D)
    (e1 : G.Cong A B A' B') (e2 : G.Cong C D C' D') : G.Le A' B' C' D' := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨y', hy', hc⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 hy e2
  exact ⟨y', hy', cong_trans h1 h2 (cong_symm h1 h2 e1) (cong_trans h1 h2 ey hc.1)⟩

/-- Satz 5.8: ≤ is transitive.  Footprint: A1–A8. -/
theorem le_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (h : G.Le A B C D) (h' : G.Le C D E F) :
    G.Le A B E F := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨z, hz, ez⟩ := h'
  obtain ⟨y', hy', hc⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 hy ez
  exact ⟨y', bet_exch3 h1 h2 h3 h4 h5 h6 h7 hy' hz, cong_trans h1 h2 ey hc.1⟩

/-- Satz 5.9: ≤ is antisymmetric up to congruence.  Footprint: A1–A8. -/
theorem le_antisymm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D : P} (h : G.Le A B C D) (h' : G.Le C D A B) :
    G.Cong A B C D := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨z, hz, ez⟩ := le_cong h1 h2 h3 h4 h5 h6 h7 h8 h' (cong_refl h1 h2 C D) ey
  have hzD : z = D := between_cong h1 h2 h3 h4 h5 h6 h7 (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hz hy) (cong_symm h1 h2 ez)
  rw [hzD] at hz
  have hyD : y = D := bet_antisymm h6 h7 (bet_symm h3 h4 h6 h7 hz) (bet_symm h3 h4 h6 h7 hy)
  rw [hyD] at ey
  exact ey

/-- Satz 5.10: any two segments are comparable.  Footprint: A1–A8. -/
theorem le_cases (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (A B C D : P) : G.Le A B C D ∨ G.Le C D A B := by
  by_cases hAB : A = B
  · left; rw [hAB]; exact le_zero h3 h4 h6 h7 B C D
  by_cases hCD : C = D
  · right; rw [hCD]; exact le_zero h3 h4 h6 h7 D A B
  obtain ⟨X, hX, eX⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) hCD
  obtain ⟨-, -, h⟩ := hX
  rcases h with h | h
  · exact Or.inr ⟨X, h, cong_symm h1 h2 eX⟩
  · exact Or.inl (le_of_ext h1 h2 h3 h4 h5 h6 h7 h8 ⟨X, h, eX⟩)

/-- On a ray from C, the shorter segment is the inner one: Out C A X → CA ≤ CX → Bet C A X.
Footprint: A1–A7. -/
theorem bet_of_out_le (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {C A X : P} (hout : G.Out C A X) (hle : G.Le C A C X) : G.Bet C A X := by
  obtain ⟨-, -, h⟩ := hout
  rcases h with h | h
  · exact h
  · obtain ⟨y, hy, ey⟩ := hle
    have e : y = A := between_cong h1 h2 h3 h4 h5 h6 h7 (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hy h) (cong_symm h1 h2 ey)
    rw [e] at hy
    exact hy

/-! ### The Krippenlemma (SST 7.22) -/

/-- Satz 3.17: if B is on AC, B' on A'C, and P on AA', then PC and BB' meet.
Footprint: A1–A7. -/
theorem l3_17 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C A' B' Pp : P} (hb : G.Bet A B C) (hb' : G.Bet A' B' C)
    (hp : G.Bet A Pp A') : ∃ Q, G.Bet Pp Q C ∧ G.Bet B Q B' := by
  obtain ⟨R, hR1, hR2⟩ := h7 A C A' Pp B' hp (bet_symm h3 h4 h6 h7 hb')
  obtain ⟨Q, hQ1, hQ2⟩ := h7 C B' A B R (bet_symm h3 h4 h6 h7 hb) hR2
  exact ⟨Q, bet_exch2 h1 h2 h3 h4 h5 h6 h7 hR1 hQ2, hQ1⟩

/-- Point reflection maps midpoints to midpoints.  Footprint: A1–A8. -/
theorem midpoint_reflect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {Z A B C D E F : P} (hA : G.Midpoint Z A D)
    (hB : G.Midpoint Z B E) (hC : G.Midpoint Z C F) (h : G.Midpoint B A C) :
    G.Midpoint E D F :=
  ⟨l7_15 h1 h2 h3 h4 h5 h6 h7 h8 hA hB hC h.1,
    cong_trans h1 h2 (cong_trans h1 h2 (cong_symm h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 hA hB)) h.2) (l7_13 h1 h2 h3 h4 h5 h6 h7 hB hC)⟩

/-- The Krippenlemma, case CA₁ ≤ CA₂. Reflect A₂, B₂, M₂ in C to X, X₀, X₁ (X₁ is the
midpoint of XX₀); A₁ lies on CX and B₁ on CX₀; the segment X₁C meets A₁B₁ in a point Q
equidistant from A₁ and B₁ — so Q = M₁, and C lies between M₁ and M₂.  Footprint: A1–A8. -/
theorem krippen_aux (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A1 A2 B1 B2 C M1 M2 : P} (hA : G.Bet A1 C A2)
    (hB : G.Bet B1 C B2) (e1 : G.Cong C A1 C B1) (e2 : G.Cong C A2 C B2)
    (hM1 : G.Midpoint M1 A1 B1) (hM2 : G.Midpoint M2 A2 B2) (hle : G.Le C A1 C A2) :
    G.Bet M1 C M2 := by
  by_cases hA1 : A1 = C
  · rw [hA1] at e1 hM1
    have hCB1 : C = B1 := eq_of_cong_null h1 h2 h3 e1
    rw [← hCB1] at hM1
    rw [midpoint_self h6 hM1]
    exact bet_trivial_left h3 h4 h6 h7 C M2
  have hA2 : A2 ≠ C := by
    intro h
    rw [h] at hle
    obtain ⟨y, hy, ey⟩ := hle
    have hy' : C = y := h6 C y hy
    rw [← hy'] at ey
    exact hA1 (h3 C A1 C ey).symm
  have hB1 : B1 ≠ C := by
    intro h; rw [h] at e1; exact hA1 (h3 C A1 C e1).symm
  have hB2 : B2 ≠ C := by
    intro h; rw [h] at e2; exact hA2 (h3 C A2 C e2).symm
  obtain ⟨X, hX⟩ := reflect_exists h1 h2 h4 C A2
  obtain ⟨X0, hX0⟩ := reflect_exists h1 h2 h4 C B2
  obtain ⟨X1, hX1⟩ := reflect_exists h1 h2 h4 C M2
  have hXX : G.Midpoint X1 X X0 := midpoint_reflect h1 h2 h3 h4 h5 h6 h7 h8 hX hX1 hX0 hM2
  have eCX : G.Cong C A2 C X := cong_left_comm h1 h2 hX.2
  have eCX0 : G.Cong C B2 C X0 := cong_left_comm h1 h2 hX0.2
  have hXC : X ≠ C := by
    intro h; rw [h] at eCX; exact hA2 (h3 C A2 C eCX).symm
  have hX0C : X0 ≠ C := by
    intro h; rw [h] at eCX0; exact hB2 (h3 C B2 C eCX0).symm
  have bA1X : G.Bet C A1 X :=
    bet_of_out_le h1 h2 h3 h4 h5 h6 h7 (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hA1 hXC hA2 hA (bet_symm h3 h4 h6 h7 hX.1))
      (le_cong h1 h2 h3 h4 h5 h6 h7 h8 hle (cong_refl h1 h2 C A1) eCX)
  have bB1X0 : G.Bet C B1 X0 :=
    bet_of_out_le h1 h2 h3 h4 h5 h6 h7 (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hB1 hX0C hB2 hB (bet_symm h3 h4 h6 h7 hX0.1))
      (le_cong h1 h2 h3 h4 h5 h6 h7 h8 hle e1 (cong_trans h1 h2 e2 eCX0))
  obtain ⟨Q, hQ1, hQ2⟩ :=
    l3_17 h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 bA1X) (bet_symm h3 h4 h6 h7 bB1X0) hXX.1
  have eX1 : G.Cong A1 X1 B1 X1 :=
    ifsc h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 bA1X) (bet_symm h3 h4 h6 h7 bB1X0)
      (cong_comm h1 h2 (cong_trans h1 h2 (cong_symm h1 h2 eCX) (cong_trans h1 h2 e2 eCX0)))
      (cong_comm h1 h2 e1) (cong_right_comm h1 h2 hXX.2) (cong_refl h1 h2 C X1)
  have eQ : G.Cong Q A1 Q B1 := by
    by_cases hCX1 : C = X1
    · rw [← hCX1] at hQ1
      rw [← h6 C Q hQ1]
      exact e1
    · exact l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl hQ1)) hCX1 e1 (cong_comm h1 h2 eX1)
  have hQM : Q = M1 := l7_17 h1 h2 h3 h4 h5 h6 h7 ⟨hQ2, cong_left_comm h1 h2 eQ⟩ hM1
  rw [← hQM]
  exact bet_trans_right h3 h4 h6 h7 hQ1 (bet_symm h3 h4 h6 h7 hX1.1)

/-- **Satz 7.22, the Krippenlemma**: if C lies on A₁A₂ and on B₁B₂ with CA₁ ≡ CB₁ and
CA₂ ≡ CB₂, then C lies between the midpoints M₁ of A₁B₁ and M₂ of A₂B₂.
Footprint: A1–A8. -/
theorem l7_22 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A1 A2 B1 B2 C M1 M2 : P} (hA : G.Bet A1 C A2)
    (hB : G.Bet B1 C B2) (e1 : G.Cong C A1 C B1) (e2 : G.Cong C A2 C B2)
    (hM1 : G.Midpoint M1 A1 B1) (hM2 : G.Midpoint M2 A2 B2) : G.Bet M1 C M2 := by
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 C A1 C A2 with h | h
  · exact krippen_aux h1 h2 h3 h4 h5 h6 h7 h8 hA hB e1 e2 hM1 hM2 h
  · exact bet_symm h3 h4 h6 h7 (krippen_aux h1 h2 h3 h4 h5 h6 h7 h8 (bet_symm h3 h4 h6 h7 hA)
      (bet_symm h3 h4 h6 h7 hB) e2 e1 hM2 hM1 h)

/-! ### SST chapter 8: right angles -/

/-- `Per A B C`: the angle ABC is right — A is equally far from C and from C's mirror image in B.
(No angle measure: Bolyai's "⊥" in Tarski's language.) -/
abbrev Per (G : Tarski P) (A B C : P) : Prop := ∃ C', G.Midpoint B C C' ∧ G.Cong A C A C'

/-- Satz 8.2: a right angle is right from either side.  Footprint: A1–A7. -/
theorem per_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C : P} (h : G.Per A B C) : G.Per C B A := by
  obtain ⟨C', hC', e⟩ := h
  obtain ⟨A', hA'⟩ := reflect_exists h1 h2 h4 B A
  refine ⟨A', hA', ?_⟩
  have k : G.Cong A C' A' C := l7_13 h1 h2 h3 h4 h5 h6 h7 hA' (midpoint_symm h1 h2 h3 h4 h6 h7 hC')
  exact cong_trans h1 h2 (h1 C A) (cong_trans h1 h2 e (cong_trans h1 h2 k (h1 A' C)))

/-- Satz 8.3: the leg BA of a right angle at B may be replaced by any point of its line.
Footprint: A1–A7. -/
theorem per_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C A' : P} (h : G.Per A B C) (hAB : A ≠ B) (hcol : G.Col B A A') :
    G.Per A' B C := by
  obtain ⟨C', hC', e⟩ := h
  exact ⟨C', hC', l4_17 h1 h2 h3 h4 h5 h6 h7 hcol (Ne.symm hAB) (cong_left_comm h1 h2 hC'.2) e⟩

/-- Satz 8.5: every angle ABB is right (degenerate).  Footprint: A1–A4. -/
theorem per_trivial (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (A B : P) : G.Per A B B :=
  ⟨B, ⟨bet_trivial h3 h4 B B, cong_refl h1 h2 B B⟩, cong_refl h1 h2 A B⟩

/-- Satz 8.6: if ABC and A'BC are right and C is between A and A', then B = C.
Footprint: A1–A7. -/
theorem per_per_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A A' B C : P} (h : G.Per A B C) (h' : G.Per A' B C) (hb : G.Bet A C A') :
    B = C := by
  obtain ⟨C', hC', e⟩ := h
  obtain ⟨C'', hC'', e'⟩ := h'
  rw [← reflect_unique h1 h2 h3 h5 hC' hC''] at e'
  have hCC : C = C' := l4_19 h1 h2 h3 h4 h5 h6 h7 hb e e'
  rw [← hCC] at hC'
  exact midpoint_self h6 hC'

/-- Satz 8.7: a triangle has at most one right angle on a side — Per A B C and Per A C B force
B = C.  Footprint: A1–A7. -/
theorem per_per_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C : P} (h : G.Per A B C) (h' : G.Per A C B) : B = C := by
  by_contra hBC
  obtain ⟨C', hC', e⟩ := h
  have k : G.Per C' C A :=
    per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 h') hBC (Or.inl hC'.1)
  obtain ⟨A', hA', e'⟩ := k
  have hper : G.Per A' B C :=
    ⟨C', hC', cong_trans h1 h2 (cong_left_comm h1 h2 (cong_symm h1 h2 hA'.2))
      (cong_trans h1 h2 e (cong_comm h1 h2 e'))⟩
  exact hBC (per_per_bet h1 h2 h3 h4 h5 h6 h7 ⟨C', hC', e⟩ hper hA'.1)

/-- Satz 8.8: Per A B A forces A = B.  Footprint: A1–A7. -/
theorem per_self (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B : P} (h : G.Per A B A) : A = B := by
  obtain ⟨B', hB'⟩ := reflect_exists h1 h2 h4 A B
  exact (per_per_eq h1 h2 h3 h4 h5 h6 h7 h ⟨B', hB', cong_left_comm h1 h2 hB'.2⟩).symm

/-- Satz 8.9: a right angle with collinear legs is degenerate.  Footprint: A1–A7 (no A8). -/
theorem per_col_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C : P} (h : G.Per A B C) (hcol : G.Col A B C) :
    A = B ∨ C = B := by
  by_cases hAB : A = B
  · exact Or.inl hAB
  · exact Or.inr (per_self h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 h hAB (col_swap h3 h4 h6 h7 hcol)))

/-- Satz 8.10: right angles are preserved by congruent triangles.  Footprint: A1–A5 only —
no betweenness axioms beyond construction, no Pasch. -/
theorem per_cong3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    {A B C A' B' C' : P} (h : G.Per A B C) (hc : G.Cong3 A B C A' B' C') :
    G.Per A' B' C' := by
  obtain ⟨eAB, eAC, eBC⟩ := hc
  by_cases hCB : C = B
  · rw [hCB] at eBC
    rw [← eq_of_cong_null h1 h2 h3 eBC]
    exact per_trivial h1 h2 h3 h4 A' B'
  obtain ⟨D, hD, eD⟩ := h
  obtain ⟨D', hD'⟩ := reflect_exists h1 h2 h4 B' C'
  have eBD : G.Cong B D B' D' :=
    cong_trans h1 h2 (cong_symm h1 h2 (cong_left_comm h1 h2 hD.2))
      (cong_trans h1 h2 eBC (cong_left_comm h1 h2 hD'.2))
  have k : G.Cong D A D' A' :=
    h5 C B D A C' B' D' A' hCB hD.1 hD'.1 (cong_comm h1 h2 eBC) eBD (cong_comm h1 h2 eAC)
      (cong_comm h1 h2 eAB)
  exact ⟨D', hD', cong_trans h1 h2 (cong_symm h1 h2 eAC)
    (cong_trans h1 h2 eD (cong_comm h1 h2 k))⟩

/-- **Satz 8.18, dropping a perpendicular**: from a point C off the line AB there is a foot X
on AB such that every point U of the line makes a right angle UXC. Proof (SST): put Y on AB
with AY ≡ AC, let P be the midpoint of CY; by reflections build Z, Q, Q', C' with a right
angle at Z; the Krippenlemma puts the midpoint X of CC' on the line AB.  Footprint: A1–A8. -/
theorem perp_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (hnc : ¬ G.Col A B C) :
    ∃ X, G.Col A B X ∧ ∀ U, G.Col A B U → G.Per U X C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  have hAB : A ≠ B := by
    intro h; rw [h] at hnc; exact hnc (Or.inl (bet_trivial_left h3 h4 h6 h7 B C))
  obtain ⟨Y, hY, eY⟩ := h4 B A A C
  have cY : G.Col A B Y := Or.inr (Or.inr (bs hY))
  have hYC : Y ≠ C := by
    intro h; rw [h] at cY; exact hnc cY
  have hAY : A ≠ Y := by
    intro h
    rw [← h] at eY
    have e := eq_of_cong_null h1 h2 h3 eY
    rw [← e] at hnc
    exact hnc (Or.inr (Or.inl (bet_trivial h3 h4 B A)))
  obtain ⟨Pm, hPm⟩ := l7_25 h1 h2 h3 h4 h5 h6 h7 h8 (cs eY)
  have hPY : Pm ≠ Y := by
    intro h; rw [h] at hPm; exact hYC (h3 C Y Y hPm.2).symm
  have hper1 : G.Per A Pm Y := ⟨C, midpoint_symm h1 h2 h3 h4 h6 h7 hPm, eY⟩
  obtain ⟨Z, hZ, eZ⟩ := h4 A Y Y Pm
  obtain ⟨Q, hQ, eQ⟩ := h4 Pm Y Y A
  obtain ⟨Q', hQ', eQ'⟩ := h4 Q Z Q Z
  obtain ⟨C', hC', eC'⟩ := h4 Q' Y Y C
  obtain ⟨X, hX⟩ := l7_25 h1 h2 h3 h4 h5 h6 h7 h8 (cs eC')
  have mZ : G.Midpoint Z Q Q' := ⟨hQ', cs eQ'⟩
  have kZQ : G.Cong Z Q Pm A := h5 A Y Z Q Q Y Pm A hAY hZ (bs hQ) (cs (cc eQ)) eZ (h1 A Q) eQ
  have hper2 : G.Per Q Z Y :=
    per_cong3 h1 h2 h3 h4 h5 hper1 ⟨cs (cc kZQ), cs (cc eQ), cs (cc eZ)⟩
  obtain ⟨Q'', hQ'', eQ''⟩ := per_symm h1 h2 h3 h4 h5 h6 h7 hper2
  rw [← reflect_unique h1 h2 h3 h5 mZ hQ''] at eQ''
  have bQYC : G.Bet Q Y C := bs (bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hPm.1 hQ hPY)
  have bZYX : G.Bet Z Y X := l7_22 h1 h2 h3 h4 h5 h6 h7 h8 bQYC hC' eQ'' (cs eC') mZ hX
  have hperX : G.Per Y X C := ⟨C', hX, cs eC'⟩
  have hYZ : Y ≠ Z := by
    intro h; rw [← h] at eZ; exact hPY (eq_of_cong_null h1 h2 h3 eZ).symm
  have bBYZ : G.Bet B Y Z := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hY hZ hAY
  have cZ : G.Col A B Z := Or.inr (Or.inr (bs (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hY bBYZ)))
  have hQQ : Q ≠ Q' := by
    intro h
    rw [← h] at mZ
    have hZQ : Z = Q := midpoint_self h6 mZ
    have cQ : G.Col A B Q := hZQ ▸ cZ
    have hYQ : Y ≠ Q := hZQ ▸ hYZ
    have cYCQ : G.Col Y C Q := Or.inr (Or.inr bQYC)
    exact hnc (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cY cQ (Or.inr (Or.inl (bet_trivial h3 h4 B A))))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cY cQ (Or.inl (bet_trivial h3 h4 A B)))
      (col_swap h3 h4 h6 h7 (col_rot (col_rot cYCQ))))
  have hXY : X ≠ Y := by
    intro h
    rw [h] at hX
    have hYC' : Y ≠ C' := by
      intro h'; rw [← h'] at eC'; exact hYC (eq_of_cong_null h1 h2 h3 eC')
    have c1 : G.Col Y C' Q' := Or.inr (Or.inr hC')
    have c2 : G.Col Y C' C := Or.inr (Or.inr hX.1)
    have c3 : G.Col Y C Q' := col_trans h1 h2 h3 h4 h5 h6 h7 h8 hYC' c2 c1
    have c4 : G.Col Q Y Q' :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 hYC (Or.inr (Or.inr bQYC)) (Or.inr (Or.inl (bet_trivial h3 h4 C Y))) c3
    rcases l7_20 h1 h2 h3 h4 h5 h6 h7 c4 eQ'' with h' | h'
    · exact hQQ h'
    · exact hYZ (l7_17 h1 h2 h3 h4 h5 h6 h7 h' mZ)
  have cX : G.Col A B X :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYZ) (Or.inl (bs hZ)) (Or.inl (bs bBYZ)) (Or.inl bZYX)
  exact ⟨X, cX, fun U hU => per_col h1 h2 h3 h4 h5 h6 h7 hperX (Ne.symm hXY) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cX cY hU)⟩

/-- Satz 8.4: a right angle ABC stays right when C is replaced by its mirror image in B.
Footprint: A1–A7. -/
theorem per_reflect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {A B C C' : P} (h : G.Per A B C) (hC' : G.Midpoint B C C') : G.Per A B C' := by
  obtain ⟨D, hD, eD⟩ := h
  rw [reflect_unique h1 h2 h3 h5 hD hC'] at eD
  exact ⟨C, midpoint_symm h1 h2 h3 h4 h6 h7 hC', cong_symm h1 h2 eD⟩

/-- Satz 6.25: off every line there is a point.  Footprint: A1–A8. -/
theorem not_col_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B : P} (hAB : A ≠ B) : ∃ C, ¬ G.Col A B C := by
  have h8c := h8
  obtain ⟨P1, P2, P3, n1, n2, n3⟩ := h8c
  by_contra h
  have hall : ∀ C, G.Col A B C := fun C => by
    by_contra hc
    exact h ⟨C, hc⟩
  rcases col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB (hall P1) (hall P2) (hall P3) with c | c | c
  · exact n1 c
  · exact n2 c
  · exact n3 c

/-- Satz 8.20: from a right angle at B, a right angle at A. If ABC is right, C' is the mirror
image of C in A, D that of C in B, and P the midpoint of C'D, then BAP is right.
Footprint: A1–A8. -/
theorem l8_20_1 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C C' D Pp : P} (hper : G.Per A B C)
    (hP : G.Midpoint Pp C' D) (hA : G.Midpoint A C' C) (hB : G.Midpoint B D C) :
    G.Per B A Pp := by
  by_cases hAB : A = B
  · rw [← hAB]
    obtain ⟨Q, hQ⟩ := reflect_exists h1 h2 h4 A Pp
    exact ⟨Q, hQ, cong_left_comm h1 h2 hQ.2⟩
  obtain ⟨B', hB'⟩ := reflect_exists h1 h2 h4 A B
  obtain ⟨D', hD'⟩ := reflect_exists h1 h2 h4 A D
  obtain ⟨P', hP'⟩ := reflect_exists h1 h2 h4 A Pp
  have hA' : G.Midpoint A C C' := midpoint_symm h1 h2 h3 h4 h6 h7 hA
  have mB' : G.Midpoint B' D' C' := midpoint_reflect h1 h2 h3 h4 h5 h6 h7 h8 hD' hB' hA' hB
  have mP' : G.Midpoint P' C D' := midpoint_reflect h1 h2 h3 h4 h5 h6 h7 h8 hA hP' hD' hP
  have k1 : G.Per B' B C := per_col h1 h2 h3 h4 h5 h6 h7 hper hAB (Or.inl hB'.1)
  have k2 : G.Per B B' C' := per_cong3 h1 h2 h3 h4 h5 k1
    ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 (midpoint_symm h1 h2 h3 h4 h6 h7 hB') hB',
      l7_13 h1 h2 h3 h4 h5 h6 h7 (midpoint_symm h1 h2 h3 h4 h6 h7 hB') hA', l7_13 h1 h2 h3 h4 h5 h6 h7 hB' hA'⟩
  obtain ⟨E, hE, eE⟩ := k2
  rw [reflect_unique h1 h2 h3 h5 hE (midpoint_symm h1 h2 h3 h4 h6 h7 mB')] at eE
  have c1 : G.Cong C' D C D' := l7_13 h1 h2 h3 h4 h5 h6 h7 hA hD'
  have c3 : G.Cong Pp D P' C :=
    cong_trans h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 hP' hD') (cong_right_comm h1 h2 (cong_symm h1 h2 mP'.2))
  have k : G.Cong Pp B P' B :=
    ifsc h1 h2 h3 h4 h5 h6 h7 hP.1 (bet_symm h3 h4 h6 h7 mP'.1) (cong_right_comm h1 h2 c1) c3
      (cong_comm h1 h2 eE) (cong_right_comm h1 h2 hB.2)
  exact ⟨P', hP', cong_comm h1 h2 k⟩

/-- Satz 8.20, second half: in that configuration A ≠ P when B ≠ C.  Footprint: A1–A3, A5, A6. -/
theorem l8_20_2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h5 : G.A5) (h6 : G.A6)
    {A B C C' D Pp : P} (hP : G.Midpoint Pp C' D) (hA : G.Midpoint A C' C)
    (hB : G.Midpoint B D C) (hBC : B ≠ C) : A ≠ Pp := by
  intro h
  rw [← h] at hP
  have e := reflect_unique h1 h2 h3 h5 hA hP
  rw [← e] at hB
  exact hBC (midpoint_self h6 hB)

/-- **Satz 8.21, raising a perpendicular**: if C is off the line AB, there is a point P with
BAP a right angle (P ≠ A), and a point T of the line between C and P — the perpendicular at A
on the side opposite to C.  Footprint: A1–A8. -/
theorem perp_raise (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (hnc : ¬ G.Col A B C) :
    ∃ Pp T, G.Per B A Pp ∧ Pp ≠ A ∧ G.Col A B T ∧ G.Bet C T Pp := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨X, hX, hperp⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hnc
  have hXC : X ≠ C := by
    intro h; rw [h] at hX; exact hnc hX
  have cAA : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  obtain ⟨C'', hC''⟩ := reflect_exists h1 h2 h4 A C
  by_cases hAX : A = X
  · have hp : G.Per B A C := by
      rw [hAX]; exact hperp B (Or.inl (bet_trivial h3 h4 A B))
    have hC''A : C'' ≠ A := by
      intro h
      rw [h] at hC''
      have e : C = A := h3 C A A hC''.2
      rw [e] at hnc
      exact hnc cAA
    exact ⟨C'', A, per_reflect h1 h2 h3 h4 h5 h6 h7 hp hC'', hC''A, cAA, hC''.1⟩
  obtain ⟨C', hC', eC'⟩ := hperp A cAA
  obtain ⟨Pp, hPp⟩ :=
    l7_25 h1 h2 h3 h4 h5 h6 h7 h8 (cong_trans h1 h2 (cong_symm h1 h2 eC') (cong_left_comm h1 h2 hC''.2))
  have hPer : G.Per X A Pp :=
    l8_20_1 h1 h2 h3 h4 h5 h6 h7 h8 ⟨C', hC', eC'⟩ (midpoint_symm h1 h2 h3 h4 h6 h7 hPp)
      (midpoint_symm h1 h2 h3 h4 h6 h7 hC'') (midpoint_symm h1 h2 h3 h4 h6 h7 hC')
  have hAP : A ≠ Pp :=
    l8_20_2 h1 h2 h3 h5 h6 (midpoint_symm h1 h2 h3 h4 h6 h7 hPp)
      (midpoint_symm h1 h2 h3 h4 h6 h7 hC'') (midpoint_symm h1 h2 h3 h4 h6 h7 hC') hXC
  obtain ⟨T, hT1, hT2⟩ := l3_17 h1 h2 h3 h4 h5 h6 h7 (bs hC''.1) (bs hC'.1) (bs hPp.1)
  have cAXB : G.Col A X B := col_rot (col_swap h3 h4 h6 h7 hX)
  exact ⟨Pp, T, per_col h1 h2 h3 h4 h5 h6 h7 hPer (Ne.symm hAX) cAXB, Ne.symm hAP,
    col_trans h1 h2 h3 h4 h5 h6 h7 h8 hAX cAXB (Or.inr (Or.inl (bs hT2))), bs hT1⟩

/-- Satz 4.14: a point C collinear with A, B can be copied onto any congruent segment A'B'.
Footprint: A1–A8. -/
theorem l4_14 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' B' : P} (hcol : G.Col A B C) (e : G.Cong A B A' B') :
    ∃ C', G.Cong3 A B C A' B' C' := by
  rcases hcol with h | h | h
  · obtain ⟨C', hC', eC'⟩ := h4 A' B' B C
    exact ⟨C', e, seg_add h1 h2 h3 h4 h5 h hC' e (cong_symm h1 h2 eC'), cong_symm h1 h2 eC'⟩
  · obtain ⟨C', -, hc⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 h (cong_comm h1 h2 e)
    obtain ⟨eBC, -, eCA⟩ := hc
    exact ⟨C', e, cong_comm h1 h2 eCA, eBC⟩
  · obtain ⟨C', hC', eC'⟩ := h4 B' A' A C
    exact ⟨C', e, cong_symm h1 h2 eC',
      seg_add h1 h2 h3 h4 h5 (bet_symm h3 h4 h6 h7 h) hC' (cong_comm h1 h2 e) (cong_symm h1 h2 eC')⟩

/-- Satz 4.16: the five-segment theorem for collinear points.  Footprint: A1–A8. -/
theorem l4_16 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D A' B' C' D' : P} (hcol : G.Col A B C)
    (hc : G.Cong3 A B C A' B' C') (e1 : G.Cong A D A' D') (e2 : G.Cong B D B' D') (hAB : A ≠ B) :
    G.Cong C D C' D' := by
  obtain ⟨eAB, eAC, eBC⟩ := hc
  rcases hcol with h | h | h
  · exact h5 A B C D A' B' C' D' hAB h (bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h ⟨eAB, eAC, eBC⟩) eAB eBC e1 e2
  · have h' := bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h ⟨eBC, cong_comm h1 h2 eAB, cong_comm h1 h2 eAC⟩
    exact ifsc h1 h2 h3 h4 h5 h6 h7 h h' (cong_comm h1 h2 eAB) (cong_comm h1 h2 eAC) e2 e1
  · have h' := bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 h ⟨cong_comm h1 h2 eAC, cong_comm h1 h2 eBC, eAB⟩
    exact h5 B A C D B' A' C' D' (Ne.symm hAB) (bet_symm h3 h4 h6 h7 h)
      (bet_symm h3 h4 h6 h7 h') (cong_comm h1 h2 eAB) eAC e2 e1

/-- Satz 7.21: in a quadrilateral ABCD with AB ≡ CD and BC ≡ DA, the crossing point P of the
diagonals is the midpoint of AC. Proof (SST): copy P under the symmetry B ↔ D to X; the
collinear five-segment theorem puts X on both diagonals, so X = P by 6.21.  Footprint: A1–A8. -/
theorem l7_21 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D Pp : P} (hnc : ¬ G.Col A B C) (hBD : B ≠ D)
    (e1 : G.Cong A B C D) (e2 : G.Cong B C D A) (c1 : G.Col A Pp C) (c2 : G.Col B Pp D) :
    G.Midpoint Pp A C := by
  have cBDP : G.Col B D Pp := col_swap h3 h4 h6 h7 (col_rot (col_rot c2))
  obtain ⟨X, hX⟩ := l4_14 h1 h2 h3 h4 h5 h6 h7 h8 cBDP (h1 B D)
  have cDBX : G.Col D B X := col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 cBDP hX
  obtain ⟨k1, k2, k3⟩ := hX
  have f1 : G.Cong Pp A X C :=
    l4_16 h1 h2 h3 h4 h5 h6 h7 h8 cBDP ⟨k1, k2, k3⟩ (cong_comm h1 h2 e1) (cong_symm h1 h2 e2) hBD
  have f2 : G.Cong Pp C X A :=
    l4_16 h1 h2 h3 h4 h5 h6 h7 h8 cBDP ⟨k1, k2, k3⟩ e2 (cong_comm h1 h2 (cong_symm h1 h2 e1)) hBD
  have cCXA : G.Col C X A := col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 c1 ⟨cong_comm h1 h2 f1, h1 A C, f2⟩
  have hAC : A ≠ C := by
    intro h; rw [h] at hnc; exact hnc (Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have eX : Pp = X :=
    l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAC hBD (fun h => hnc (col_rot (col_swap h3 h4 h6 h7 h)))
      (col_rot (col_swap h3 h4 h6 h7 c1)) (col_rot (col_rot cCXA)) cBDP (col_swap h3 h4 h6 h7 cDBX)
  rw [← eX] at f1
  rcases l7_20 h1 h2 h3 h4 h5 h6 h7 c1 f1 with h | h
  · exact absurd h hAC
  · exact h

/-- Congruent right triangles across a line: right angles at A (to P) and at B (to R) with
AP ≡ BR, and PR crossing the line AB at X; then AR ≡ PB. Proof (SST/GeoCoq `per_cong`):
reflect P in A to P', extend P'X to R' with XR' ≡ XR, let M be the midpoint of RR'; the
Krippenlemma puts M on AB, uniqueness of the perpendicular foot gives M = B, and two
five-segment steps finish.  Footprint: A1–A8. -/
theorem per_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B Pp R X : P} (hAB : A ≠ B) (hAP : A ≠ Pp)
    (hp1 : G.Per B A Pp) (hp2 : G.Per A B R) (e : G.Cong A Pp B R) (hX : G.Col A B X)
    (hb : G.Bet Pp X R) : G.Cong A R Pp B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  have crc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong X Y W Z := fun h => cong_right_comm h1 h2 h
  have ct : ∀ {X Y Z W U V : P}, G.Cong X Y Z W → G.Cong Z W U V → G.Cong X Y U V :=
    fun h h' => cong_trans h1 h2 h h'
  have hBR : B ≠ R := by
    intro h; rw [← h] at e; exact hAP (h3 A Pp B e)
  have hPA : Pp ≠ A := Ne.symm hAP
  have hXA : X ≠ A := by
    intro h
    rw [h] at hb
    have k : G.Per R A B := per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 hp1) hPA (Or.inr (Or.inr (bs hb)))
    exact hAB (per_per_eq h1 h2 h3 h4 h5 h6 h7 k (per_symm h1 h2 h3 h4 h5 h6 h7 hp2))
  have hPX : Pp ≠ X := by
    intro h
    rw [← h] at hX
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hp1 (col_swap h3 h4 h6 h7 hX) with h' | h'
    · exact hAB h'.symm
    · exact hAP h'.symm
  obtain ⟨P', mA⟩ := reflect_exists h1 h2 h4 A Pp
  have hPP' : Pp ≠ P' := by
    intro h; rw [← h] at mA; exact hAP (midpoint_self h6 mA)
  have ePX : G.Cong X Pp X P' := by
    obtain ⟨P'', m'', e''⟩ := per_col h1 h2 h3 h4 h5 h6 h7 hp1 (Ne.symm hAB) hX
    rw [reflect_unique h1 h2 h3 h5 m'' mA] at e''
    exact e''
  have hnc : ¬ G.Col X Pp P' := by
    intro h
    rcases l7_20 h1 h2 h3 h4 h5 h6 h7 (col_swap h3 h4 h6 h7 h) ePX with h' | h'
    · exact hPP' h'
    · exact hXA (l7_17 h1 h2 h3 h4 h5 h6 h7 h' mA)
  obtain ⟨R', hR', eR'⟩ := h4 P' X X R
  obtain ⟨M, mM⟩ := l7_25 h1 h2 h3 h4 h5 h6 h7 h8 (cs eR')
  have bAXM : G.Bet A X M := l7_22 h1 h2 h3 h4 h5 h6 h7 h8 hb hR' ePX (cs eR') mA mM
  have hXR : X ≠ R := by
    intro h
    rw [← h] at hp2
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hp2 hX with h' | h'
    · exact hAB h'
    · exact hBR (h'.symm.trans h)
  have hXM : X ≠ M := by
    intro h
    rw [← h] at mM
    have hXR' : X ≠ R' := by
      intro h'; rw [← h'] at eR'; exact hXR (eq_of_cong_null h1 h2 h3 eR')
    have c1 : G.Col X R Pp := Or.inr (Or.inr hb)
    have c2 : G.Col X R' R := Or.inr (Or.inr mM.1)
    have c3 : G.Col X R' P' := Or.inr (Or.inr hR')
    have c4 : G.Col X R P' := col_trans h1 h2 h3 h4 h5 h6 h7 h8 hXR' c2 c3
    exact hnc (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXR (Or.inr (Or.inl (bet_trivial h3 h4 R X))) c1 c4)
  have cAXB : G.Col A X B := col_rot (col_swap h3 h4 h6 h7 hX)
  have cAXM : G.Col A X M := Or.inl bAXM
  have hAX : A ≠ X := Ne.symm hXA
  have hMB : M = B := by
    have k1 : G.Per B M R :=
      per_col h1 h2 h3 h4 h5 h6 h7 ⟨R', mM, cs eR'⟩ hXM
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAX cAXM (Or.inl (bet_trivial h3 h4 A X)) cAXB)
    have k2 : G.Per M B R :=
      per_col h1 h2 h3 h4 h5 h6 h7 hp2 hAB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAX cAXB (Or.inr (Or.inl (bet_trivial h3 h4 X A))) cAXM)
    exact per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 k1) (per_symm h1 h2 h3 h4 h5 h6 h7 k2)
  rw [hMB] at mM
  have k : G.Cong R P' R' Pp :=
    h5 Pp X R P' P' X R' Pp hPX hb hR' (cc ePX) (cs eR') (h1 Pp P') (cs ePX)
  have s : G.Cong P' Pp R' R :=
    seg_add h1 h2 h3 h4 h5 (bs mA.1) (bs mM.1) (ct (cc (cs mA.2)) (ct e (cs (cc (cs mM.2))))) e
  exact crc (ifsc h1 h2 h3 h4 h5 h6 h7 (bs mA.1) (bs mM.1) s e (crc (cc k)) (h1 Pp R))

/-- Midpoint construction, case AP ≤ BQ: right angles at B (to Q) and at A (to P, on the other
side), cut BQ down to BR ≡ AP; the segment PR crosses AB at the midpoint.  Footprint: A1–A8. -/
theorem midpoint_aux (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B Pp Q T : P} (hAB : A ≠ B) (hQ : G.Per A B Q) (hQB : Q ≠ B)
    (hP : G.Per B A Pp) (hPA : Pp ≠ A) (hT : G.Col A B T) (hb : G.Bet Q T Pp)
    (hle : G.Le A Pp B Q) : ∃ X, G.Midpoint X A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨R, hR, eR⟩ := hle
  obtain ⟨X, hX1, hX2⟩ := h7 B Pp Q R T hR (bs hb)
  have cX : G.Col A B X := by
    by_cases hTB : T = B
    · rw [hTB] at hX2
      rw [← h6 B X hX2]
      exact Or.inl (bet_trivial h3 h4 A B)
    · exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hTB (col_rot (col_rot (col_swap h3 h4 h6 h7 hT)))
        (Or.inl (bet_trivial h3 h4 T B)) (Or.inr (Or.inl (bs hX2)))
  have hPerR : G.Per A B R :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 hQ) hQB (Or.inr (Or.inl (bs hR))))
  have hPR : Pp ≠ R := by
    intro h
    rw [← h] at hPerR
    exact hAB (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 hP) (per_symm h1 h2 h3 h4 h5 h6 h7 hPerR))
  have k : G.Cong A R Pp B := per_cong h1 h2 h3 h4 h5 h6 h7 h8 hAB (Ne.symm hPA) hP hPerR eR cX (bs hX1)
  have hnc : ¬ G.Col A Pp B := by
    intro h
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hP (col_rot (col_rot h)) with h' | h'
    · exact hAB h'.symm
    · exact hPA h'
  exact ⟨X, l7_21 h1 h2 h3 h4 h5 h6 h7 h8 hnc hPR eR (cong_right_comm h1 h2 (cong_symm h1 h2 k))
    (col_rot (col_swap h3 h4 h6 h7 cX)) (Or.inl (bs hX1))⟩

/-- **Satz 8.22: every segment has a midpoint.** Raise perpendiculars at B and at A on opposite
sides of AB (8.21), compare them (5.10), and apply `midpoint_aux`.  Footprint: A1–A8 — no
continuity, no parallel axiom. -/
theorem midpoint_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (A B : P) : ∃ X, G.Midpoint X A B := by
  by_cases hAB : A = B
  · rw [hAB]; exact ⟨B, bet_trivial h3 h4 B B, cong_refl h1 h2 B B⟩
  obtain ⟨C, hC⟩ := not_col_exists h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB)
  obtain ⟨Q, T0, hQ, hQB, -, -⟩ := perp_raise h1 h2 h3 h4 h5 h6 h7 h8 hC
  have hnc : ¬ G.Col A B Q := by
    intro h
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hQ h with h' | h'
    · exact hAB h'
    · exact hQB h'
  obtain ⟨Pp, T, hP, hPA, hT, hb⟩ := perp_raise h1 h2 h3 h4 h5 h6 h7 h8 hnc
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 A Pp B Q with h | h
  · exact midpoint_aux h1 h2 h3 h4 h5 h6 h7 h8 hAB hQ hQB hP hPA hT hb h
  · obtain ⟨X, hX⟩ := midpoint_aux h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) hP hPA hQ hQB
      (col_swap h3 h4 h6 h7 hT) (bet_symm h3 h4 h6 h7 hb) h
    exact ⟨X, midpoint_symm h1 h2 h3 h4 h6 h7 hX⟩

/-! ### SST chapter 9: the two sides of a line -/

/-- `TS U V A C`: A and C lie on opposite sides of the line UV — neither is on it, and some
point of the line lies between them. (Bolyai's "ad diversas partes".) -/
abbrev TS (G : Tarski P) (U V A C : P) : Prop :=
  ¬ G.Col U V A ∧ ¬ G.Col U V C ∧ ∃ T, G.Col U V T ∧ G.Bet A T C

/-- Satz 9.2: "opposite sides" is symmetric.  Footprint: A3, A4, A6, A7. -/
theorem ts_symm (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {U V A C : P}
    (h : G.TS U V A C) : G.TS U V C A := by
  obtain ⟨nA, nC, T, hT, hb⟩ := h
  exact ⟨nC, nA, T, hT, bet_symm h3 h4 h6 h7 hb⟩

/-- Point reflection maps rays to rays.  Footprint: A1–A8. -/
theorem out_reflect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {M X Y Z X' Y' Z' : P} (h : G.Out X Y Z) (hX : G.Midpoint M X X')
    (hY : G.Midpoint M Y Y') (hZ : G.Midpoint M Z Z') : G.Out X' Y' Z' := by
  obtain ⟨hYX, hZX, hb⟩ := h
  have hY' : Y' ≠ X' := by
    intro e
    have k := l7_13 h1 h2 h3 h4 h5 h6 h7 hX hY
    rw [e] at k
    exact hYX (h3 X Y X' k).symm
  have hZ' : Z' ≠ X' := by
    intro e
    have k := l7_13 h1 h2 h3 h4 h5 h6 h7 hX hZ
    rw [e] at k
    exact hZX (h3 X Z X' k).symm
  refine ⟨hY', hZ', ?_⟩
  rcases hb with hb | hb
  · exact Or.inl (l7_15 h1 h2 h3 h4 h5 h6 h7 h8 hX hY hZ hb)
  · exact Or.inr (l7_15 h1 h2 h3 h4 h5 h6 h7 h8 hX hZ hY hb)

/-- Satz 7.21, second half: the crossing point of the diagonals also bisects BD.
Footprint: A1–A8. -/
theorem l7_21b (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D Pp : P} (hnc : ¬ G.Col A B C) (hBD : B ≠ D)
    (e1 : G.Cong A B C D) (e2 : G.Cong B C D A) (c1 : G.Col A Pp C) (c2 : G.Col B Pp D) :
    G.Midpoint Pp B D := by
  have m1 : G.Midpoint Pp A C := l7_21 h1 h2 h3 h4 h5 h6 h7 h8 hnc hBD e1 e2 c1 c2
  have hAC : A ≠ C := by
    intro h; rw [h] at hnc; exact hnc (Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have hPC : Pp ≠ C := by
    intro h; rw [h] at m1; exact hAC (h3 A C C m1.2)
  have hnc' : ¬ G.Col B C D := by
    intro h
    have cPCB : G.Col Pp C B :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 hBD (col_swap h3 h4 h6 h7 (col_rot (col_rot c2))) (col_rot (col_swap h3 h4 h6 h7 h))
        (Or.inr (Or.inl (bet_trivial h3 h4 D B)))
    exact hnc (col3 h1 h2 h3 h4 h5 h6 h7 h8 hPC (Or.inr (Or.inr m1.1)) cPCB (Or.inl (bet_trivial h3 h4 Pp C)))
  have hCA : C ≠ A := Ne.symm hAC
  exact l7_21 h1 h2 h3 h4 h5 h6 h7 h8 hnc' hCA e2 (cong_symm h1 h2 e1) c2
    (col_rot (col_rot (col_swap h3 h4 h6 h7 c1)))

/-- Satz 8.24: right angles at A (to P) and at B (to Q) on opposite sides of AB, R on BQ with
BR ≡ AP; then one point is the midpoint of both AB and PR.  Footprint: A1–A8. -/
theorem l8_24 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B Pp Q R T : P} (hAB : A ≠ B) (hQ : G.Per A B Q) (hQB : Q ≠ B)
    (hP : G.Per B A Pp) (hPA : Pp ≠ A) (hT : G.Col A B T) (hb : G.Bet Q T Pp)
    (hR : G.Bet B R Q) (eR : G.Cong A Pp B R) :
    ∃ X, G.Midpoint X A B ∧ G.Midpoint X Pp R := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨X, hX1, hX2⟩ := h7 B Pp Q R T hR (bs hb)
  have cX : G.Col A B X := by
    by_cases hTB : T = B
    · rw [hTB] at hX2
      rw [← h6 B X hX2]
      exact Or.inl (bet_trivial h3 h4 A B)
    · exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hTB (col_rot (col_rot (col_swap h3 h4 h6 h7 hT)))
        (Or.inl (bet_trivial h3 h4 T B)) (Or.inr (Or.inl (bs hX2)))
  have hPerR : G.Per A B R :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 hQ) hQB (Or.inr (Or.inl (bs hR))))
  have hPR : Pp ≠ R := by
    intro h
    rw [← h] at hPerR
    exact hAB (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 hP) (per_symm h1 h2 h3 h4 h5 h6 h7 hPerR))
  have k : G.Cong A R Pp B := per_cong h1 h2 h3 h4 h5 h6 h7 h8 hAB (Ne.symm hPA) hP hPerR eR cX (bs hX1)
  have hnc : ¬ G.Col A Pp B := by
    intro h
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hP (col_rot (col_rot h)) with h' | h'
    · exact hAB h'.symm
    · exact hPA h'
  have e2 : G.Cong Pp B R A := cong_right_comm h1 h2 (cong_symm h1 h2 k)
  have c1 : G.Col A X B := col_rot (col_swap h3 h4 h6 h7 cX)
  have c2 : G.Col Pp X R := Or.inl (bs hX1)
  exact ⟨X, l7_21 h1 h2 h3 h4 h5 h6 h7 h8 hnc hPR eR e2 c1 c2, l7_21b h1 h2 h3 h4 h5 h6 h7 h8 hnc hPR eR e2 c1 c2⟩

/-- A point between two points of the line UV is on the line.  Footprint: A1–A8. -/
theorem col_of_bet_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {U V M R X : P} (hUV : U ≠ V) (hM : G.Col U V M)
    (hR : G.Col U V R) (hb : G.Bet M X R) : G.Col U V X := by
  by_cases hMR : M = R
  · rw [hMR] at hb
    rw [← h6 R X hb]
    exact hR
  · exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hMR (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR (Or.inr (Or.inl (bet_trivial h3 h4 V U))))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR (Or.inl (bet_trivial h3 h4 U V)))
      (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 hb)))

/-- The mirror image of a point R of the line UV in a point M of the line is on the line.
Footprint: A1–A8. -/
theorem col_of_reflect_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {U V M R R' : P} (hUV : U ≠ V) (hM : G.Col U V M)
    (hR : G.Col U V R) (hm : G.Midpoint M R R') : G.Col U V R' := by
  by_cases hMR : M = R
  · rw [← hMR] at hm
    rw [← eq_of_cong_null h1 h2 h3 hm.2]
    exact hM
  · exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hMR (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR (Or.inr (Or.inl (bet_trivial h3 h4 V U))))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR (Or.inl (bet_trivial h3 h4 U V)))
      (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 hm.1)))

/-- Satz 9.3: if A, C are on opposite sides of UV and the midpoint M of AC is on the line,
then every point B of a ray from a point R of the line through A is opposite to C too.
Proof: if B is between R and A, inner Pasch; otherwise reflect B and R in M and use inner
Pasch in the image.  Footprint: A1–A8. -/
theorem l9_3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B C M R : P} (hts : G.TS U V A C) (hM : G.Col U V M)
    (mM : G.Midpoint M A C) (hR : G.Col U V R) (hout : G.Out R A B) : G.TS U V B C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨nA, nC, -, -, -⟩ := hts
  have hUV : U ≠ V := by
    intro h; rw [h] at nA; exact nA (Or.inl (bet_trivial_left h3 h4 h6 h7 V A))
  have cUU : G.Col U V U := Or.inr (Or.inl (bet_trivial h3 h4 V U))
  have cVV : G.Col U V V := Or.inl (bet_trivial h3 h4 U V)
  have nB : ¬ G.Col U V B := by
    intro h
    have hRB : R ≠ B := Ne.symm hout.2.1
    exact nA (col3 h1 h2 h3 h4 h5 h6 h7 h8 hRB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hR h cUU) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hR h cVV)
      (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 hout))))
  rcases hout.2.2 with hb | hb
  · obtain ⟨B', hB'⟩ := reflect_exists h1 h2 h4 M B
    obtain ⟨R', hR'⟩ := reflect_exists h1 h2 h4 M R
    have k : G.Bet R' C B' := l7_15 h1 h2 h3 h4 h5 h6 h7 h8 hR' mM hB' hb
    obtain ⟨X, hX1, hX2⟩ := h7 B R' B' M C hB'.1 k
    exact ⟨nB, nC, X, col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hM (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR hR') hX1,
      bs hX2⟩
  · obtain ⟨X, hX1, hX2⟩ := h7 R C A B M hb (bs mM.1)
    exact ⟨nB, nC, X, col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hM hR hX2, hX1⟩

/-- A line through two distinct points: a point off it forces U ≠ V.  Footprint: A3, A4, A6, A7. -/
theorem ne_of_not_col (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {U V A : P}
    (h : ¬ G.Col U V A) : U ≠ V := by
  intro e; rw [e] at h; exact h (Or.inl (bet_trivial_left h3 h4 h6 h7 V A))

/-- A ray from a point of the line through a point off the line stays off the line.
Footprint: A1–A8. -/
theorem not_col_of_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {U V A B R : P} (nA : ¬ G.Col U V A)
    (hR : G.Col U V R) (hout : G.Out R A B) : ¬ G.Col U V B := by
  have hUV := ne_of_not_col h3 h4 h6 h7 nA
  intro h
  exact nA (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hout.2.1)
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hR h (Or.inr (Or.inl (bet_trivial h3 h4 V U))))
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hR h (Or.inl (bet_trivial h3 h4 U V)))
    (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 hout))))

/-- If A' is the foot of A on UV, it is also the foot of every point D of the ray A'A.
Footprint: A1–A7. -/
theorem foot_ray (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {U V A A' D : P} (pA : ∀ W, G.Col U V W → G.Per W A' A) (hAA' : A ≠ A')
    (hout : G.Out A' D A) : ∀ W, G.Col U V W → G.Per W A' D := fun W hW =>
  per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pA W hW)) hAA'
    (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 hout))))

/-- Satz 9.4, core: A, C on opposite sides of UV with feet R, S and M the midpoint of RS; if
SC ≤ RA, the mirror image of C in M lies on the perpendicular ray RA.  Footprint: A1–A8. -/
theorem foot_aux (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A C R S M T : P} (hUV : U ≠ V) (nA : ¬ G.Col U V A) (nC : ¬ G.Col U V C) (hT : G.Col U V T)
    (hb : G.Bet A T C) (hR : G.Col U V R) (pR : ∀ W, G.Col U V W → G.Per W R A)
    (hS : G.Col U V S) (pS : ∀ W, G.Col U V W → G.Per W S C)
    (mM : G.Midpoint M R S) (hle : G.Le S C R A) : ∃ Cs, G.Midpoint M C Cs ∧ G.Out R Cs A := by
  have hAR : A ≠ R := by intro e; rw [e] at nA; exact nA hR
  have hCS : C ≠ S := by intro e; rw [e] at nC; exact nC hS
  by_cases hRS : R = S
  · rw [← hRS] at mM pS
    have eMR : M = R := midpoint_self h6 mM
    have hTR : T = R := by
      by_contra hTR
      exact hTR (per_per_bet h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pR T hT)) (per_symm h1 h2 h3 h4 h5 h6 h7 (pS T hT)) hb).symm
    obtain ⟨Cs, hCs⟩ := reflect_exists h1 h2 h4 M C
    refine ⟨Cs, hCs, ?_⟩
    rw [← eMR]
    have hb' : G.Bet A M C := by rw [eMR, ← hTR]; exact hb
    have hCM : C ≠ M := by rw [eMR, hRS]; exact hCS
    have hAM : A ≠ M := by rw [eMR]; exact hAR
    have hCsM : Cs ≠ M := by
      intro e; rw [e] at hCs; exact hCM (h3 C M M hCs.2)
    exact out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hCsM hAM hCM (bet_symm h3 h4 h6 h7 hCs.1) hb'
  · obtain ⟨D, hD, eD⟩ := hle
    obtain ⟨X, mX1, mX2⟩ := l8_24 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hRS) (pR S hS) hAR (pS R hR) hCS
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hS hR hT) hb hD eD
    have eXM : X = M := l7_17 h1 h2 h3 h4 h5 h6 h7 (midpoint_symm h1 h2 h3 h4 h6 h7 mX1) mM
    rw [eXM] at mX2
    have hDR : D ≠ R := by
      intro e; rw [e] at eD; exact hCS (h3 S C R eD).symm
    exact ⟨D, mX2, hDR, hAR, Or.inl hD⟩

/-- **Satz 9.4.1**: with A, C on opposite sides of UV, feet R, S, and M the midpoint of RS, a
point X is on the perpendicular ray RA exactly when its mirror image X' in M is on the ray SC.
Footprint: A1–A8. -/
theorem l9_4_1 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A C R S M T : P} (hUV : U ≠ V) (nA : ¬ G.Col U V A) (nC : ¬ G.Col U V C) (hT : G.Col U V T)
    (hb : G.Bet A T C) (hR : G.Col U V R) (pR : ∀ W, G.Col U V W → G.Per W R A)
    (hS : G.Col U V S) (pS : ∀ W, G.Col U V W → G.Per W S C)
    (mM : G.Midpoint M R S) :
    ∀ X X', G.Midpoint M X X' → (G.Out R X A ↔ G.Out S X' C) := by
  intro X X' hX
  have mM' : G.Midpoint M S R := midpoint_symm h1 h2 h3 h4 h6 h7 mM
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 S C R A with hle | hle
  · obtain ⟨Cs, hCs, hout⟩ := foot_aux h1 h2 h3 h4 h5 h6 h7 h8 hUV nA nC hT hb hR pR hS pS mM hle
    constructor
    · intro h
      exact out_reflect h1 h2 h3 h4 h5 h6 h7 h8 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 h (out_symm hout)) mM hX
        (midpoint_symm h1 h2 h3 h4 h6 h7 hCs)
    · intro h
      exact out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_reflect h1 h2 h3 h4 h5 h6 h7 h8 h mM' (midpoint_symm h1 h2 h3 h4 h6 h7 hX) hCs) hout
  · obtain ⟨As, hAs, hout⟩ :=
      foot_aux h1 h2 h3 h4 h5 h6 h7 h8 hUV nC nA hT (bet_symm h3 h4 h6 h7 hb) hS pS hR pR mM' hle
    constructor
    · intro h
      exact out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_reflect h1 h2 h3 h4 h5 h6 h7 h8 h mM hX hAs) hout
    · intro h
      exact out_reflect h1 h2 h3 h4 h5 h6 h7 h8 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 h (out_symm hout)) mM'
        (midpoint_symm h1 h2 h3 h4 h6 h7 hX) (midpoint_symm h1 h2 h3 h4 h6 h7 hAs)

/-- **Satz 9.4.2**: every point of the perpendicular ray RA is opposite to every point of the
perpendicular ray SC.  Footprint: A1–A8. -/
theorem l9_4_2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A C R S T X Y : P} (hUV : U ≠ V) (nA : ¬ G.Col U V A) (nC : ¬ G.Col U V C) (hT : G.Col U V T)
    (hb : G.Bet A T C) (hR : G.Col U V R) (pR : ∀ W, G.Col U V W → G.Per W R A)
    (hS : G.Col U V S) (pS : ∀ W, G.Col U V W → G.Per W S C)
    (hX : G.Out R X A) (hY : G.Out S Y C) : G.TS U V X Y := by
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 R S
  obtain ⟨X', hX'⟩ := reflect_exists h1 h2 h4 M X
  have k : G.Out S X' C := (l9_4_1 h1 h2 h3 h4 h5 h6 h7 h8 hUV nA nC hT hb hR pR hS pS mM X X' hX').1 hX
  have cM : G.Col U V M := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hR hS mM.1
  have nX : ¬ G.Col U V X := not_col_of_out h1 h2 h3 h4 h5 h6 h7 h8 nA hR (out_symm hX)
  have nX' : ¬ G.Col U V X' := not_col_of_out h1 h2 h3 h4 h5 h6 h7 h8 nC hS (out_symm k)
  have ts : G.TS U V X' X := ⟨nX', nX, M, cM, bet_symm h3 h4 h6 h7 hX'.1⟩
  exact ts_symm h3 h4 h6 h7
    (l9_3 h1 h2 h3 h4 h5 h6 h7 h8 ts cM (midpoint_symm h1 h2 h3 h4 h6 h7 hX') hS (out_trans h1 h2 h3 h4 h5 h6 h7 h8 k (out_symm hY)))

/-- **Satz 9.5**: if A and C are on opposite sides of UV, so are B and C for every B on a ray
from a point R of the line through A. Proof (SST): drop the feet A', C', reflect A in the
midpoint of A'C' to D; then A, D are opposite (9.4.2), so are B, D (9.3), and D is on the
perpendicular ray C'C, so B, C are opposite (9.4.2).  Footprint: A1–A8. -/
theorem l9_5 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B C R : P} (hts : G.TS U V A C) (hR : G.Col U V R)
    (hout : G.Out R A B) : G.TS U V B C := by
  obtain ⟨nA, nC, T, hT, hb⟩ := hts
  have hUV := ne_of_not_col h3 h4 h6 h7 nA
  obtain ⟨A', hA', pA⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nA
  obtain ⟨C', hC', pC⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nC
  have nB := not_col_of_out h1 h2 h3 h4 h5 h6 h7 h8 nA hR hout
  obtain ⟨B', hB', pB⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nB
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A' C'
  obtain ⟨D, hD⟩ := reflect_exists h1 h2 h4 M A
  have hAA' : A ≠ A' := by intro e; rw [e] at nA; exact nA hA'
  have hBB' : B ≠ B' := by intro e; rw [e] at nB; exact nB hB'
  have hCC' : C ≠ C' := by intro e; rw [e] at nC; exact nC hC'
  have k1 : G.Out C' D C :=
    (l9_4_1 h1 h2 h3 h4 h5 h6 h7 h8 hUV nA nC hT hb hA' pA hC' pC mM A D hD).1 (out_refl h3 h4 hAA')
  have ts1 : G.TS U V A D :=
    l9_4_2 h1 h2 h3 h4 h5 h6 h7 h8 hUV nA nC hT hb hA' pA hC' pC (out_refl h3 h4 hAA') k1
  have cM : G.Col U V M := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hA' hC' mM.1
  obtain ⟨-, nD, T2, hT2, hb2⟩ := l9_3 h1 h2 h3 h4 h5 h6 h7 h8 ts1 cM hD hR hout
  exact l9_4_2 h1 h2 h3 h4 h5 h6 h7 h8 hUV nB nD hT2 hb2 hB' pB hC' (foot_ray h1 h2 h3 h4 h5 h6 h7 pC hCC' k1)
    (out_refl h3 h4 hBB') (out_symm k1)

/-- If X and M are distinct points of the line UV and M is between X and B, then B is on the
line too.  Footprint: A1–A8. -/
theorem col_out_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V X M B : P} (hUV : U ≠ V) (hX : G.Col U V X) (hM : G.Col U V M)
    (hXM : X ≠ M) (hb : G.Bet X M B) : G.Col U V B :=
  col3 h1 h2 h3 h4 h5 h6 h7 h8 hXM (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hM (Or.inr (Or.inl (bet_trivial h3 h4 V U))))
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hM (Or.inl (bet_trivial h3 h4 U V))) (Or.inl hb)

/-- No point is on the opposite side of a line from itself.  Footprint: A6. -/
theorem ts_irrefl (h6 : G.A6) {U V B : P} (h : G.TS U V B B) : False := by
  obtain ⟨nB, -, T, hT, hb⟩ := h
  rw [← h6 B T hb] at hT
  exact nB hT

/-- Definition 9.7: A and B are on the same side of the line UV if some C is on the opposite
side from both. -/
abbrev OS (G : Tarski P) (U V A B : P) : Prop := ∃ C, G.TS U V A C ∧ G.TS U V B C

/-- **Satz 9.8.1**: two points opposite to the same point are on the same side.
Footprint: none — it is the definition. -/
theorem l9_8_1 {U V A B C : P} (hA : G.TS U V A C) (hB : G.TS U V B C) : G.OS U V A B :=
  ⟨C, hA, hB⟩

/-- **Satz 9.8.2**: if A and C are on opposite sides and B is on A's side, then B and C are on
opposite sides. Proof: A and B are opposite to some D; inner Pasch in the triangle ABD gives M
on both segments from A and B to the crossing points Y, X; then two rays (9.5) carry A to M
and M to B.  Footprint: A1–A8. -/
theorem l9_8_2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B C : P} (hts : G.TS U V A C) (hos : G.OS U V A B) :
    G.TS U V B C := by
  obtain ⟨D, hAD, hBD⟩ := hos
  obtain ⟨nA, nD, X, hX, hAXD⟩ := hAD
  obtain ⟨nB, -, Y, hY, hBYD⟩ := hBD
  have hUV := ne_of_not_col h3 h4 h6 h7 nA
  obtain ⟨M, hXMB, hYMA⟩ := h7 A B D X Y hAXD hBYD
  have hAY : A ≠ Y := by intro e; rw [e] at nA; exact nA hY
  have hBY : B ≠ Y := by intro e; rw [e] at nB; exact nB hY
  have hBX : B ≠ X := by intro e; rw [e] at nB; exact nB hX
  have hDY : D ≠ Y := by intro e; rw [e] at nD; exact nD hY
  by_cases hMY : M = Y
  · rw [hMY] at hXMB
    have hXY : X = Y := by
      by_contra hXY
      exact nB (col_out_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hY hXY hXMB)
    rw [hXY] at hAXD
    exact l9_5 h1 h2 h3 h4 h5 h6 h7 h8 hts hY (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hAY hBY hDY hAXD hBYD)
  · by_cases hMX : M = X
    · rw [hMX] at hYMA
      have hYX : Y ≠ X := fun e => hMY (hMX.trans e.symm)
      exact absurd (col_out_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hY hX hYX hYMA) nA
    · have t1 : G.TS U V M C := l9_5 h1 h2 h3 h4 h5 h6 h7 h8 hts hY ⟨hAY, hMY, Or.inr hYMA⟩
      exact l9_5 h1 h2 h3 h4 h5 h6 h7 h8 t1 hX ⟨hMX, hBX, Or.inl hXMB⟩

/-- **Satz 9.9**: points on opposite sides are not on the same side.  Footprint: A1–A8. -/
theorem l9_9 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B : P} (hts : G.TS U V A B) : ¬ G.OS U V A B := fun hos =>
  ts_irrefl h6 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 hts hos)

/-- "Same side" is symmetric.  Footprint: none. -/
theorem os_symm {U V A B : P} (h : G.OS U V A B) : G.OS U V B A := by
  obtain ⟨C, hA, hB⟩ := h
  exact ⟨C, hB, hA⟩

/-- Every point off the line is on its own side: its mirror image in a point of the line is
opposite to it.  Footprint: A1–A8. -/
theorem os_refl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A : P} (nA : ¬ G.Col U V A) : G.OS U V A A := by
  have hUV := ne_of_not_col h3 h4 h6 h7 nA
  obtain ⟨C, hC⟩ := reflect_exists h1 h2 h4 U A
  have hU : G.Col U V U := Or.inr (Or.inl (bet_trivial h3 h4 V U))
  have hAU : A ≠ U := by intro e; rw [e] at nA; exact nA hU
  have hCU : C ≠ U := by intro e; rw [e] at hC; exact hAU (h3 A U U hC.2)
  have nC : ¬ G.Col U V C := fun h =>
    nA (col_out_line h1 h2 h3 h4 h5 h6 h7 h8 hUV h hU hCU (bet_symm h3 h4 h6 h7 hC.1))
  exact ⟨C, ⟨nA, nC, U, hU, hC.1⟩, ⟨nA, nC, U, hU, hC.1⟩⟩

/-- "Same side" is transitive.  Footprint: A1–A8. -/
theorem os_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B C : P} (hAB : G.OS U V A B) (hBC : G.OS U V B C) :
    G.OS U V A C := by
  obtain ⟨D, hAD, hBD⟩ := hAB
  exact ⟨D, hAD, l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 hBD hBC⟩

/-! ### Chapter 10: reflection in a line -/

/-- Definition 10.1 (in a form that needs no `Perp`): A' is the mirror image of A in the line
UV if the midpoint X of AA' is on the line and every point of the line is equidistant from A
and A' — that is, the angle W X A is right for every W on the line. -/
abbrev ReflectL (G : Tarski P) (U V A A' : P) : Prop :=
  ∃ X, G.Col U V X ∧ G.Midpoint X A A' ∧ ∀ W, G.Col U V W → G.Cong W A W A'

/-- **Satz 10.2 (existence)**: every point has a mirror image in a line — itself if it is on
the line, otherwise its reflection in the foot of the perpendicular.  Footprint: A1–A8. -/
theorem reflectL_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (U V A : P) : ∃ A', G.ReflectL U V A A' := by
  by_cases hc : G.Col U V A
  · exact ⟨A, A, hc, ⟨bet_trivial h3 h4 A A, cong_refl h1 h2 A A⟩,
      fun W _ => cong_refl h1 h2 W A⟩
  · obtain ⟨X, hX, pX⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hc
    obtain ⟨A', hA'⟩ := reflect_exists h1 h2 h4 X A
    refine ⟨A', X, hX, hA', fun W hW => ?_⟩
    obtain ⟨C', hC', e⟩ := pX W hW
    rw [reflect_unique h1 h2 h3 h5 hC' hA'] at e
    exact e

/-- **Satz 10.2 (uniqueness)**: the mirror image in a line is unique — two feet X1, X2 would
give a triangle A X1 X2 with two right angles (8.7).  Footprint: A1–A7. -/
theorem reflectL_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {U V A A1 A2 : P} (k1 : G.ReflectL U V A A1)
    (k2 : G.ReflectL U V A A2) : A1 = A2 := by
  obtain ⟨X1, hX1, m1, e1⟩ := k1
  obtain ⟨X2, hX2, m2, e2⟩ := k2
  have p1 : G.Per A X1 X2 := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨A1, m1, e1 X2 hX2⟩
  have p2 : G.Per A X2 X1 := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨A2, m2, e2 X1 hX1⟩
  rw [per_per_eq h1 h2 h3 h4 h5 h6 h7 p1 p2] at m1
  exact reflect_unique h1 h2 h3 h5 m1 m2

/-- **Satz 10.4**: reflection in a line is an involution — A is the mirror image of its mirror
image.  Footprint: A1–A4, A6, A7. -/
theorem reflectL_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7)
    {U V A A' : P} (h : G.ReflectL U V A A') : G.ReflectL U V A' A := by
  obtain ⟨X, hX, m, e⟩ := h
  exact ⟨X, hX, midpoint_symm h1 h2 h3 h4 h6 h7 m, fun W hW => cong_symm h1 h2 (e W hW)⟩

/-- Points of the line are fixed by the reflection.  Footprint: A1, A2, A3. -/
theorem reflectL_of_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) {U V A A' : P}
    (hA : G.Col U V A) (h : G.ReflectL U V A A') : A' = A := by
  obtain ⟨X, -, -, e⟩ := h
  exact (eq_of_cong_null h1 h2 h3 (e A hA)).symm

/-- **Satz 10.8**: only points of the line are fixed by the reflection.  Footprint: A6. -/
theorem col_of_reflectL (h6 : G.A6) {U V A : P} (h : G.ReflectL U V A A) : G.Col U V A := by
  obtain ⟨X, hX, m, -⟩ := h
  rw [← midpoint_self h6 m]
  exact hX

/-- **Satz 10.10**: reflection in a line is an isometry. Proof (SST): let X, Y be the feet of A
and B and Z the midpoint of XY. If X = Y the reflection acts on A and B as the point reflection
in X (7.13). Otherwise reflect A, A' in Z to R, R'; then Y is the midpoint of RR', so R, R' and
B, B' are mirror pairs in Y (7.13 again), and the five-segment axiom on the lines R Z A and
R' Z A' carries RB ≡ R'B' and ZB ≡ ZB' over to AB ≡ A'B'.  Footprint: A1–A8. -/
theorem l10_10 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A A' B B' : P} (hUV : U ≠ V) (hA : G.ReflectL U V A A')
    (hB : G.ReflectL U V B B') : G.Cong A B A' B' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have cc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X W Z := fun h => cong_comm h1 h2 h
  have clc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Y X Z W := fun h => cong_left_comm h1 h2 h
  have crc : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong X Y W Z := fun h => cong_right_comm h1 h2 h
  have ct : ∀ {X Y Z W U V : P}, G.Cong X Y Z W → G.Cong Z W U V → G.Cong X Y U V :=
    fun h h' => cong_trans h1 h2 h h'
  obtain ⟨X, hX, mX, eX⟩ := hA
  obtain ⟨Y, hY, mY, eY⟩ := hB
  by_cases hXY : X = Y
  · rw [hXY] at mX
    exact l7_13 h1 h2 h3 h4 h5 h6 h7 mX mY
  · obtain ⟨Z, mZ⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 X Y
    have cZ : G.Col U V Z := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hY mZ.1
    obtain ⟨R, mR⟩ := reflect_exists h1 h2 h4 Z A
    obtain ⟨R', mR'⟩ := reflect_exists h1 h2 h4 Z A'
    have c1 : G.Cong A X R Y := l7_13 h1 h2 h3 h4 h5 h6 h7 mR mZ
    have c2 : G.Cong A A' R R' := l7_13 h1 h2 h3 h4 h5 h6 h7 mR mR'
    have c3 : G.Cong X A' Y R' := l7_13 h1 h2 h3 h4 h5 h6 h7 mZ mR'
    have mYR : G.Midpoint Y R R' :=
      ⟨bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 mX.1 ⟨c1, c2, c3⟩, ct (ct (cs c1) mX.2) c3⟩
    have e1 : G.Cong Z B Z B' := eY Z cZ
    have e2 : G.Cong Z A Z A' := eX Z cZ
    have e3 : G.Cong Z R Z R' := ct (crc (cs mR.2)) (ct e2 (clc mR'.2))
    have e4 : G.Cong R B R' B' := l7_13 h1 h2 h3 h4 h5 h6 h7 mYR mY
    have hRZ : R ≠ Z := by
      intro e
      rw [e] at mR
      have hAZ : A = Z := h3 A Z Z mR.2
      have cA : G.Col U V A := by rw [hAZ]; exact cZ
      have hAA' : A = A' := eq_of_cong_null h1 h2 h3 (eX A cA)
      rw [← hAA'] at mX
      have hXZ : X = Z := (midpoint_self h6 mX).trans hAZ
      apply hXY
      rw [hXZ] at mZ ⊢
      exact eq_of_cong_null h1 h2 h3 mZ.2
    exact h5 R Z A B R' Z A' B' hRZ (bs mR.1) (bs mR'.1) (cc e3) e2 e4 e1

/-- Reflection in a line preserves betweenness.  Footprint: A1–A8. -/
theorem reflectL_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A A' B B' C C' : P} (hUV : U ≠ V) (hA : G.ReflectL U V A A')
    (hB : G.ReflectL U V B B') (hC : G.ReflectL U V C C') (hb : G.Bet A B C) :
    G.Bet A' B' C' :=
  bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hb ⟨l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hA hB, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hA hC, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hB hC⟩

/-- Reflection in a line preserves right angles.  Footprint: A1–A8. -/
theorem reflectL_per (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A A' B B' C C' : P} (hUV : U ≠ V) (hA : G.ReflectL U V A A')
    (hB : G.ReflectL U V B B') (hC : G.ReflectL U V C C') (hp : G.Per A B C) :
    G.Per A' B' C' :=
  per_cong3 h1 h2 h3 h4 h5 hp ⟨l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hA hB, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hA hC, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hB hC⟩

/-- **Satz 10.15** (at a point of the line): for C off the line AB there is a perpendicular
AQ to AB with Q on C's side — raise the perpendicular on the far side (8.21) and reflect it in
A.  Footprint: A1–A8. -/
theorem l10_15 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (nC : ¬ G.Col A B C) :
    ∃ Q, G.Per B A Q ∧ G.OS A B C Q := by
  have hAB := ne_of_not_col h3 h4 h6 h7 nC
  obtain ⟨Q, T, pQ, hQA, hT, hb⟩ := perp_raise h1 h2 h3 h4 h5 h6 h7 h8 nC
  have nQ : ¬ G.Col A B Q := by
    intro h
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pQ (col_swap h3 h4 h6 h7 h) with e | e
    · exact hAB e.symm
    · exact hQA e
  have cA : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  obtain ⟨Q2, mQ⟩ := reflect_exists h1 h2 h4 A Q
  have nQ2 : ¬ G.Col A B Q2 := fun h =>
    nQ (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hAB cA h (midpoint_symm h1 h2 h3 h4 h6 h7 mQ))
  exact ⟨Q2, per_reflect h1 h2 h3 h4 h5 h6 h7 pQ mQ, Q, ⟨nC, nQ, T, hT, hb⟩,
    ⟨nQ2, nQ, A, cA, bet_symm h3 h4 h6 h7 mQ.1⟩⟩

/-! ### The upper-dimension axiom enters -/

/-- **Two perpendiculars at one point coincide** (SST, from 10.12 on; GeoCoq `per_per_col`):
if AXC and BXC are right angles with X ≠ C, then A, B, X are collinear. Proof: A, B and X are
all equidistant from C and its mirror image in X, so A9 puts them on one line.
Footprint: A1, A2, A3, A5, A6, A9 — the first theorem of the synthetic route that needs A9. -/
theorem per_per_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h5 : G.A5) (h6 : G.A6) (h9 : G.A9)
    {A B C X : P} (hA : G.Per A X C) (hB : G.Per B X C) (hXC : X ≠ C) : G.Col A B X := by
  obtain ⟨C', mC, eA⟩ := hA
  obtain ⟨C'', mC', eB⟩ := hB
  rw [reflect_unique h1 h2 h3 h5 mC' mC] at eB
  have hCC : C ≠ C' := by
    intro e
    rw [← e] at mC
    exact hXC (midpoint_self h6 mC)
  exact h9 A B X C C' hCC eA eB (cong_left_comm h1 h2 mC.2)

/-- **Plane separation** (SST ch. 9 in the plane): two points off a line are on opposite sides
or on the same side. Proof: reflect A in the midpoint M of the feet A', B'; its image A* lies on
the perpendicular at B', and so does B (`per_per_col`, A9). Then either B' is between A* and
B — so A and B are both opposite A*, the same side — or B is on the ray B'A*, and 9.5 makes B
opposite A.  Footprint: A1–A9. -/
theorem ts_or_os (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {U V A B : P} (nA : ¬ G.Col U V A)
    (nB : ¬ G.Col U V B) : G.TS U V A B ∨ G.OS U V A B := by
  have hUV := ne_of_not_col h3 h4 h6 h7 nA
  obtain ⟨A', hA', pA⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nA
  obtain ⟨B', hB', pB⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nB
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A' B'
  have cM : G.Col U V M := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hUV hA' hB' mM.1
  obtain ⟨As, mA⟩ := reflect_exists h1 h2 h4 M A
  have nAs : ¬ G.Col U V As := fun h =>
    nA (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hUV cM h (midpoint_symm h1 h2 h3 h4 h6 h7 mA))
  have tA : G.TS U V A As := ⟨nA, nAs, M, cM, mA.1⟩
  obtain ⟨W, hW, hWB⟩ : ∃ W, G.Col U V W ∧ W ≠ B' := by
    by_cases hU : U = B'
    · exact ⟨V, Or.inl (bet_trivial h3 h4 U V), fun e => hUV (hU.trans e.symm)⟩
    · exact ⟨U, Or.inr (Or.inl (bet_trivial h3 h4 V U)), hU⟩
  obtain ⟨W0, mW⟩ := reflect_exists h1 h2 h4 M W
  have cW0 : G.Col U V W0 := col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hUV cM hW mW
  have mW' := midpoint_symm h1 h2 h3 h4 h6 h7 mW
  have pAs : G.Per W B' As := per_cong3 h1 h2 h3 h4 h5 (pA W0 cW0)
    ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 mW' mM, l7_13 h1 h2 h3 h4 h5 h6 h7 mW' mA, l7_13 h1 h2 h3 h4 h5 h6 h7 mM mA⟩
  have cl : G.Col As B B' :=
    per_per_col h1 h2 h3 h5 h6 h9 (per_symm h1 h2 h3 h4 h5 h6 h7 pAs) (per_symm h1 h2 h3 h4 h5 h6 h7 (pB W hW)) hWB.symm
  have hAsB' : As ≠ B' := by intro e; rw [e] at nAs; exact nAs hB'
  have hBB' : B ≠ B' := by intro e; rw [e] at nB; exact nB hB'
  rcases bet_or_out h3 h4 h6 h7 hAsB' hBB' (col_swap h3 h4 h6 h7 (col_rot (col_rot cl)))
    with hb | ho
  · exact Or.inr (l9_8_1 tA (ts_symm h3 h4 h6 h7 ⟨nAs, nB, B', hB', hb⟩))
  · exact Or.inl (ts_symm h3 h4 h6 h7 (l9_5 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 tA) hB' ho))

/-! ### Chapter 11: angles -/

/-- Two segments on corresponding rays: if X, Y are on one ray from B and X', Y' on one ray
from E, with BX ≡ EX' and BY ≡ EY', then XY ≡ X'Y'.  Footprint: A1–A8. -/
theorem out_seg_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {B X Y E X' Y' : P} (hout : G.Out B X Y) (hout' : G.Out E X' Y')
    (eX : G.Cong B X E X') (eY : G.Cong B Y E Y') : G.Cong X Y X' Y' := by
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 B X B Y with hle | hle
  · have hb := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 hout hle
    have hb' := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 hout' (le_cong h1 h2 h3 h4 h5 h6 h7 h8 hle eX eY)
    exact cong_comm h1 h2 (cong_inner h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 hb) (bet_symm h3 h4 h6 h7 hb')
      (cong_comm h1 h2 eY) (cong_comm h1 h2 eX))
  · have hb := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 (out_symm hout) hle
    have hb' := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 (out_symm hout') (le_cong h1 h2 h3 h4 h5 h6 h7 h8 hle eY eX)
    exact cong_inner h1 h2 h3 h4 h5 h6 h7 (bet_symm h3 h4 h6 h7 hb) (bet_symm h3 h4 h6 h7 hb')
      (cong_comm h1 h2 eX) (cong_comm h1 h2 eY)

/-- Definition 11.2, in the equivalent form of Satz 11.4: ABC and DEF are equal angles if the
four arms are proper and *any* points A', C' on the arms of B and D', F' on the arms of E, cut
off at equal distances (BA' ≡ ED', BC' ≡ EF'), are equally far apart. SST's own definition asks
for one such configuration; `l11_3_bis` below shows one is enough, so the two agree. -/
abbrev CongA (G : Tarski P) (A B C D E F : P) : Prop :=
  A ≠ B ∧ C ≠ B ∧ D ≠ E ∧ F ≠ E ∧
  ∀ A' C' D' F', G.Out B A' A → G.Out B C' C → G.Out E D' D → G.Out E F' F →
    G.Cong B A' E D' → G.Cong B C' E F' → G.Cong A' C' D' F'

/-- **Satz 11.3–11.4**: one congruent configuration on the arms suffices for equal angles.
Proof: move one point at a time along its arm with the five-segment theorem 4.16.
Footprint: A1–A8. -/
theorem l11_3_bis (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F A0 C0 D0 F0 : P} (hA : G.Out B A0 A) (hC : G.Out B C0 C)
    (hD : G.Out E D0 D) (hF : G.Out E F0 F) (e1 : G.Cong B A0 E D0) (e2 : G.Cong B C0 E F0)
    (e3 : G.Cong A0 C0 D0 F0) : G.CongA A B C D E F := by
  refine ⟨hA.2.1, hC.2.1, hD.2.1, hF.2.1, fun A' C' D' F' oA oC oD oF eA eC => ?_⟩
  have rA : G.Out B A0 A' := out_trans h1 h2 h3 h4 h5 h6 h7 h8 hA (out_symm oA)
  have rD : G.Out E D0 D' := out_trans h1 h2 h3 h4 h5 h6 h7 h8 hD (out_symm oD)
  have rC : G.Out B C0 C' := out_trans h1 h2 h3 h4 h5 h6 h7 h8 hC (out_symm oC)
  have rF : G.Out E F0 F' := out_trans h1 h2 h3 h4 h5 h6 h7 h8 hF (out_symm oF)
  have k1 : G.Cong A' C0 D' F0 :=
    l4_16 h1 h2 h3 h4 h5 h6 h7 h8 (col_of_out h3 h4 h6 h7 rA) ⟨e1, eA, out_seg_cong h1 h2 h3 h4 h5 h6 h7 h8 rA rD e1 eA⟩ e2 e3
      (Ne.symm hA.1)
  exact cong_comm h1 h2 (l4_16 h1 h2 h3 h4 h5 h6 h7 h8 (col_of_out h3 h4 h6 h7 rC)
    ⟨e2, eC, out_seg_cong h1 h2 h3 h4 h5 h6 h7 h8 rC rF e2 eC⟩ eA (cong_comm h1 h2 k1) (Ne.symm hC.1))

/-- **Satz 11.6**: every proper angle equals itself.  Footprint: A1–A8. -/
theorem conga_refl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (hA : A ≠ B) (hC : C ≠ B) : G.CongA A B C A B C :=
  l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hA) (out_refl h3 h4 hC) (out_refl h3 h4 hA) (out_refl h3 h4 hC)
    (cong_refl h1 h2 B A) (cong_refl h1 h2 B C) (cong_refl h1 h2 A C)

/-- **Satz 11.7**: angle equality is symmetric.  Footprint: A1, A2. -/
theorem conga_symm (h1 : G.A1) (h2 : G.A2) {A B C D E F : P} (h : G.CongA A B C D E F) :
    G.CongA D E F A B C := by
  obtain ⟨hA, hC, hD, hF, k⟩ := h
  exact ⟨hD, hF, hA, hC, fun D' F' A' C' oD oF oA oC eD eF =>
    cong_symm h1 h2 (k A' C' D' F' oA oC oD oF (cong_symm h1 h2 eD) (cong_symm h1 h2 eF))⟩

/-- The angle ABC is the angle CBA.  Footprint: A1, A2. -/
theorem conga_comm (h1 : G.A1) (h2 : G.A2) {A B C D E F : P} (h : G.CongA A B C D E F) :
    G.CongA C B A F E D := by
  obtain ⟨hA, hC, hD, hF, k⟩ := h
  exact ⟨hC, hA, hF, hD, fun C' A' F' D' oC oA oF oD eC eA =>
    cong_comm h1 h2 (k A' C' D' F' oA oC oD oF eA eC)⟩

/-- **Satz 11.8**: angle equality is transitive — carry the cut-off points to the middle angle
(6.11).  Footprint: A1–A8. -/
theorem conga_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F G' H I : P} (h : G.CongA A B C D E F)
    (h' : G.CongA D E F G' H I) : G.CongA A B C G' H I := by
  obtain ⟨hA, hC, hD, hF, k⟩ := h
  obtain ⟨-, -, hG, hI, k'⟩ := h'
  refine ⟨hA, hC, hG, hI, fun A' C' G'' I' oA oC oG oI eA eC => ?_⟩
  obtain ⟨D', oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hD (Ne.symm oA.1)
  obtain ⟨F', oF, eF⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF (Ne.symm oC.1)
  exact cong_trans h1 h2
    (k A' C' D' F' oA oC oD oF (cong_symm h1 h2 eD) (cong_symm h1 h2 eF))
    (k' D' F' G'' I' oD oF oG oI (cong_trans h1 h2 eD eA) (cong_trans h1 h2 eF eC))

/-- **Satz 11.10**: an angle depends only on its arms, not on the points chosen on them.
Footprint: A1–A8. -/
theorem conga_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F A' C' D' F' : P} (h : G.CongA A B C D E F)
    (oA : G.Out B A' A) (oC : G.Out B C' C) (oD : G.Out E D' D) (oF : G.Out E F' F) :
    G.CongA A' B C' D' E F' := by
  obtain ⟨-, -, -, -, k⟩ := h
  exact ⟨oA.1, oC.1, oD.1, oF.1, fun X Y Z W oX oY oZ oW =>
    k X Y Z W (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX oA) (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oY oC) (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oZ oD) (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oW oF)⟩

/-- Swinging a segment about B: if BC ≡ BC1, every point A1 has a partner A2 with BA1 ≡ BA2 and
A1C1 ≡ A2C — use the reflection in the line through B and the midpoint of CC1 (or the point
reflection in B if that midpoint is B).  Footprint: A1–A8. -/
theorem swing (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {B C C1 : P} (hBC : G.Cong B C B C1) (A1 : P) :
    ∃ A2, G.Cong B A1 B A2 ∧ G.Cong A1 C1 A2 C := by
  obtain ⟨Y, mY⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 C C1
  by_cases hBY : B = Y
  · rw [← hBY] at mY
    obtain ⟨A2, mA⟩ := reflect_exists h1 h2 h4 B A1
    exact ⟨A2, cong_left_comm h1 h2 mA.2,
      l7_13 h1 h2 h3 h4 h5 h6 h7 mA (midpoint_symm h1 h2 h3 h4 h6 h7 mY)⟩
  · have eY : G.Cong Y C1 Y C :=
      cong_symm h1 h2 (cong_left_comm h1 h2 mY.2)
    have rC : G.ReflectL B Y C1 C :=
      ⟨Y, Or.inl (bet_trivial h3 h4 B Y), midpoint_symm h1 h2 h3 h4 h6 h7 mY,
        fun W hW => l4_17 h1 h2 h3 h4 h5 h6 h7 hW hBY (cong_symm h1 h2 hBC) eY⟩
    have rB : G.ReflectL B Y B B :=
      ⟨B, Or.inr (Or.inl (bet_trivial h3 h4 Y B)), ⟨bet_trivial h3 h4 B B, cong_refl h1 h2 B B⟩,
        fun W _ => cong_refl h1 h2 W B⟩
    obtain ⟨A2, rA⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 B Y A1
    exact ⟨A2, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBY rB rA, l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBY rA rC⟩

/-- Two right angles at B sharing the leg BC, with equal other legs BA ≡ BA2, give AC ≡ A2C.
Proof (after IsaGeoCoq): let C0 be the mirror image of C in B; A and A2 are equidistant from C
and C0, hence so is the midpoint Z of AA2 (4.17); the reflection in the line BZ swaps A, A2 and
also C, C0, so AC ≡ A2C0 ≡ A2C (10.10).  Footprint: A1–A8. -/
theorem per_per_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A A2 B C : P} (hA : G.Per A B C) (hA2 : G.Per A2 B C)
    (e : G.Cong B A B A2) : G.Cong A C A2 C := by
  obtain ⟨C0, mC, eA⟩ := hA
  obtain ⟨C0', mC', eA2⟩ := hA2
  rw [reflect_unique h1 h2 h3 h5 mC' mC] at eA2
  by_cases hAA : A = A2
  · rw [hAA]; exact cong_refl h1 h2 A2 C
  obtain ⟨Z, mZ⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A A2
  have hk : G.Cong A C A2 C0 := by
    by_cases hBZ : B = Z
    · rw [← hBZ] at mZ
      exact l7_13 h1 h2 h3 h4 h5 h6 h7 mZ mC
    · have eZ : G.Cong Z C Z C0 :=
        l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 mZ.1))) hAA eA eA2
      have eB : G.Cong B C B C0 := cong_left_comm h1 h2 mC.2
      have rC : G.ReflectL B Z C C0 :=
        ⟨B, Or.inr (Or.inl (bet_trivial h3 h4 Z B)), mC, fun W hW => l4_17 h1 h2 h3 h4 h5 h6 h7 hW hBZ eB eZ⟩
      have rA : G.ReflectL B Z A A2 :=
        ⟨Z, Or.inl (bet_trivial h3 h4 B Z), mZ,
          fun W hW => l4_17 h1 h2 h3 h4 h5 h6 h7 hW hBZ e (cong_left_comm h1 h2 mZ.2)⟩
      exact l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBZ rA rC
  exact cong_trans h1 h2 hk (cong_symm h1 h2 eA2)

/-- **Satz 10.12**: right triangles with equal legs have equal hypotenuses. Proof: move B' to B
by the point reflection in the midpoint of BB' (7.13, 8.10), swing C1 onto C about B, and
finish with `per_per_cong`.  Footprint: A1–A8 — no upper dimension needed. -/
theorem l10_12 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' B' C' : P} (hp : G.Per A B C) (hp' : G.Per A' B' C')
    (e1 : G.Cong A B A' B') (e2 : G.Cong B C B' C') : G.Cong A C A' C' := by
  obtain ⟨X, mX⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 B B'
  have mX' := midpoint_symm h1 h2 h3 h4 h6 h7 mX
  obtain ⟨A1, mA⟩ := reflect_exists h1 h2 h4 X A'
  obtain ⟨C1, mC⟩ := reflect_exists h1 h2 h4 X C'
  have c1 : G.Cong A' B' A1 B := l7_13 h1 h2 h3 h4 h5 h6 h7 mA mX'
  have c2 : G.Cong A' C' A1 C1 := l7_13 h1 h2 h3 h4 h5 h6 h7 mA mC
  have c3 : G.Cong B' C' B C1 := l7_13 h1 h2 h3 h4 h5 h6 h7 mX' mC
  have p1 : G.Per A1 B C1 := per_cong3 h1 h2 h3 h4 h5 hp' ⟨c1, c2, c3⟩
  have eBC : G.Cong B C B C1 := cong_trans h1 h2 e2 c3
  have eBA : G.Cong B A B A1 := cong_comm h1 h2 (cong_trans h1 h2 e1 c1)
  obtain ⟨A2, k1, k2⟩ := swing h1 h2 h3 h4 h5 h6 h7 h8 eBC A1
  have p2 : G.Per A2 B C :=
    per_cong3 h1 h2 h3 h4 h5 p1 ⟨cong_comm h1 h2 k1, k2, cong_symm h1 h2 eBC⟩
  exact cong_trans h1 h2 (per_per_cong h1 h2 h3 h4 h5 h6 h7 h8 hp p2 (cong_trans h1 h2 eBA k1))
    (cong_trans h1 h2 (cong_symm h1 h2 k2) (cong_symm h1 h2 c2))

/-- **Satz 11.16**: all right angles are equal — Euclid's fourth postulate, here a theorem of
A1–A8.  Footprint: A1–A8. -/
theorem l11_16 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (hA : A ≠ B) (hC : C ≠ B) (hD : D ≠ E) (hF : F ≠ E)
    (p1 : G.Per A B C) (p2 : G.Per D E F) : G.CongA A B C D E F := by
  obtain ⟨D0, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hD (Ne.symm hA)
  obtain ⟨F0, oF, eF⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF (Ne.symm hC)
  have p3 : G.Per D0 E F0 :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 p2 hD (col_of_out h3 h4 h6 h7 (out_symm oD))))
      hF (col_of_out h3 h4 h6 h7 (out_symm oF)))
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hA) (out_refl h3 h4 hC) oD oF (cong_symm h1 h2 eD)
    (cong_symm h1 h2 eF)
    (l10_12 h1 h2 h3 h4 h5 h6 h7 h8 p1 p3 (cong_comm h1 h2 (cong_symm h1 h2 eD)) (cong_symm h1 h2 eF))

/-- "Opposite sides" depends only on the line: two distinct points X, Y of the line UV name the
same line.  Footprint: A1–A8. -/
theorem ts_sub (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V X Y A B : P} (hUV : U ≠ V) (hX : G.Col U V X) (hY : G.Col U V Y)
    (hXY : X ≠ Y) (h : G.TS X Y A B) : G.TS U V A B := by
  obtain ⟨nA, nB, T, hT, hb⟩ := h
  have up : ∀ Z, G.Col U V Z → G.Col X Y Z := fun Z hZ => col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hY hZ
  have cU := up U (Or.inr (Or.inl (bet_trivial h3 h4 V U)))
  have cV := up V (Or.inl (bet_trivial h3 h4 U V))
  exact ⟨fun h => nA (up A h), fun h => nB (up B h), T, col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY cU cV hT, hb⟩

/-- "Same side" depends only on the line.  Footprint: A1–A8. -/
theorem os_sub (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V X Y A B : P} (hUV : U ≠ V) (hX : G.Col U V X) (hY : G.Col U V Y)
    (hXY : X ≠ Y) (h : G.OS X Y A B) : G.OS U V A B := by
  obtain ⟨C, t1, t2⟩ := h
  exact ⟨C, ts_sub h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hY hXY t1, ts_sub h1 h2 h3 h4 h5 h6 h7 h8 hUV hX hY hXY t2⟩

/-- Moving a point along a ray from the line keeps it on the same side (9.5).
Footprint: A1–A8. -/
theorem os_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A B B' R : P} (h : G.OS U V A B) (hR : G.Col U V R)
    (hout : G.Out R B B') : G.OS U V A B' := by
  obtain ⟨C, t1, t2⟩ := h
  exact ⟨C, t1, l9_5 h1 h2 h3 h4 h5 h6 h7 h8 t2 hR hout⟩

/-- **Satz 11.15 (existence)**: an angle ABC (C off the line BA) can be copied onto the ray ED,
on the side of any given point Pp off the line ED. Proof: drop the perpendicular CX to BA;
put D0 on ED with ED0 ≡ BA and X' on ED with BAX ≅ ED0X' (4.14); raise the perpendicular at
X' on Pp's side (10.15) and cut off X'F ≡ XC. The right triangles BXC, EX'F and AXC, D0X'F
have equal legs, so BC ≡ EF and AC ≡ D0F (10.12), and one configuration gives the equal
angle (11.3).  Footprint: A1–A8. -/
theorem l11_15 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E Pp : P} (nC : ¬ G.Col B A C) (hDE : D ≠ E)
    (nP : ¬ G.Col E D Pp) : ∃ F, G.CongA A B C D E F ∧ G.OS E D F Pp := by
  have hBA := ne_of_not_col h3 h4 h6 h7 nC
  have hED := ne_of_not_col h3 h4 h6 h7 nP
  have cBA_B : G.Col B A B := Or.inr (Or.inl (bet_trivial h3 h4 A B))
  have cBA_A : G.Col B A A := Or.inl (bet_trivial h3 h4 B A)
  have cED_E : G.Col E D E := Or.inr (Or.inl (bet_trivial h3 h4 D E))
  have cED_D : G.Col E D D := Or.inl (bet_trivial h3 h4 E D)
  have hCB : C ≠ B := by intro e; rw [e] at nC; exact nC cBA_B
  obtain ⟨X, hX, pX⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nC
  have hXC : X ≠ C := by intro e; rw [e] at hX; exact nC hX
  obtain ⟨D0, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hDE hBA
  obtain ⟨X', hc⟩ := l4_14 h1 h2 h3 h4 h5 h6 h7 h8 hX (cong_symm h1 h2 eD)
  have cX' : G.Col E D X' :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oD.1) (Or.inr (Or.inl (bet_trivial h3 h4 D0 E)))
      (col_of_out h3 h4 h6 h7 oD) (col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hX hc)
  have cD0 : G.Col E D D0 := col_of_out h3 h4 h6 h7 (out_symm oD)
  obtain ⟨W, cW, hWX⟩ : ∃ W, G.Col E D W ∧ W ≠ X' := by
    by_cases h : X' = E
    · exact ⟨D, cED_D, by rw [h]; exact hDE⟩
    · exact ⟨E, cED_E, Ne.symm h⟩
  have sup : ∀ Z, G.Col E D Z → G.Col X' W Z := fun Z hZ => col3 h1 h2 h3 h4 h5 h6 h7 h8 hED cX' cW hZ
  have nP' : ¬ G.Col X' W Pp := fun h =>
    nP (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hWX) (sup E cED_E) (sup D cED_D) h)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nP'
  have nQ : ¬ G.Col X' W Q := by
    obtain ⟨T, -, t2⟩ := oQ
    exact t2.1
  have hQX : Q ≠ X' := by
    intro e; rw [e] at nQ; exact nQ (Or.inr (Or.inl (bet_trivial h3 h4 W X')))
  obtain ⟨F, oF, eF⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hQX hXC
  have pL : ∀ U, G.Col E D U → G.Per U X' F := fun U hU =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pQ hWX (sup U hU))) hQX
      (col_of_out h3 h4 h6 h7 (out_symm oF)))
  have os2 : G.OS E D Pp F :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_sub h1 h2 h3 h4 h5 h6 h7 h8 hED cX' cW (Ne.symm hWX) oQ) cX' (out_symm oF)
  have hFE : F ≠ E := by
    intro e
    obtain ⟨T, -, t2⟩ := os2
    rw [e] at t2
    exact t2.1 cED_E
  obtain ⟨-, eBX, eAX⟩ := hc
  have eF' : G.Cong X C X' F := cong_symm h1 h2 eF
  exact ⟨F, l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hBA)) (out_refl h3 h4 hCB) oD
    (out_refl h3 h4 hFE) (cong_symm h1 h2 eD) (l10_12 h1 h2 h3 h4 h5 h6 h7 h8 (pX B cBA_B) (pL E cED_E) eBX eF')
    (l10_12 h1 h2 h3 h4 h5 h6 h7 h8 (pX A cBA_A) (pL D0 cD0) eAX eF'), os_symm os2⟩

/-! ### Bolyai §1: the parallel ray -/

/-- X lies on the ray (half-line) from O through A, the endpoint included. -/
abbrev OnRay (G : Tarski P) (O A X : P) : Prop := X = O ∨ G.Out O X A

/-- Definition 11.23 (SST): the ray BPp lies in the angle ABC — it crosses the segment AC
(possibly at B itself, for a straight angle). -/
abbrev InAngle (G : Tarski P) (Pp A B C : P) : Prop :=
  A ≠ B ∧ C ≠ B ∧ Pp ≠ B ∧ ∃ X, G.Bet A X C ∧ (X = B ∨ G.Out B X Pp)

/-- **Bolyai, Appendix §1**: the ray BN is *parallel* to the ray AM (B off the line AM) if it
does not meet AM, but every ray BPp turning into the angle ABN — other than BN itself — does. -/
abbrev BolyaiPar (G : Tarski P) (B N A M : P) : Prop :=
  ¬ G.Col A M B ∧ N ≠ B ∧ (¬ ∃ X, G.OnRay B N X ∧ G.OnRay A M X) ∧
  ∀ Pp, G.InAngle Pp A B N → ¬ G.Out B Pp N → ∃ X, G.OnRay B Pp X ∧ G.OnRay A M X

/-- A ray from B, off the line AB, that meets the ray AM runs on M's side of AB.
Footprint: A1–A8. -/
theorem meet_side (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M Pp : P} (nB : ¬ G.Col A M B) (nP : ¬ G.Col A B Pp)
    (hX : ∃ X, G.OnRay B Pp X ∧ G.OnRay A M X) : G.OS A B Pp M := by
  obtain ⟨X, rB, rA⟩ := hX
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun h => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot h)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  rcases rB with eXB | oX
  · rw [eXB] at rA
    rcases rA with e | o
    · exact (hAB e.symm).elim
    · exact (nM (col_of_out h3 h4 h6 h7 o)).elim
  · rcases rA with eXA | oA
    · rw [eXA] at oX
      exact (nP (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oX))).elim
    · exact os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nP) cAB_B (out_symm oX))
        (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oA)))

/-- **§1, the picture made precise**: if BN is parallel to AM, the angle ABN is a proper angle
and N lies on M's side of the line AB. Proof: if N were on the line AB, either the ray BN would
contain A (and meet AM), or ABN would be a straight angle, and the ray opposite to BM would
have to meet AM on the wrong side. Otherwise the ray to the midpoint of AN meets AM, so it runs
on M's side, and so does N.  Footprint: A1–A8 — no continuity, no parallel axiom. -/
theorem bolyai_par_os (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M N : P} (h : G.BolyaiPar B N A M) :
    ¬ G.Col A B N ∧ G.OS A B N M := by
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hMB : M ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inl (bet_trivial h3 h4 A B))
  have nM : ¬ G.Col A B M := fun h => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot h)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  by_cases cN : G.Col A B N
  · exfalso
    rcases bet_or_out h3 h4 h6 h7 hNB hAB (col_rot (col_rot (col_swap h3 h4 h6 h7 cN)))
      with hb | ho
    · obtain ⟨Q, mQ⟩ := reflect_exists h1 h2 h4 B M
      have hQB : Q ≠ B := by
        intro e; rw [e] at mQ; exact hMB (h3 M B B mQ.2)
      have nQ : ¬ G.Col A B Q := fun hq =>
        nM (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hAB cAB_B hq (midpoint_symm h1 h2 h3 h4 h6 h7 mQ))
      have hin : G.InAngle Q A B N := ⟨hAB, hNB, hQB, B, bet_symm h3 h4 h6 h7 hb, Or.inl rfl⟩
      have hnout : ¬ G.Out B Q N := fun o =>
        nQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNB) (col_rot cN) (Or.inr (Or.inl (bet_trivial h3 h4 N B)))
          (col_of_out h3 h4 h6 h7 (out_symm o)))
      exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nQ, nM, B, cAB_B, bet_symm h3 h4 h6 h7 mQ.1⟩
        (meet_side h1 h2 h3 h4 h5 h6 h7 h8 nB nQ (meets Q hin hnout))
    · exact nomeet ⟨A, Or.inr (out_symm ho), Or.inl rfl⟩
  · refine ⟨cN, ?_⟩
    obtain ⟨Pm, mP⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A N
    have hNA : N ≠ A := by intro e; rw [e] at cN; exact cN cAB_A
    have hPA : Pm ≠ A := by
      intro e; rw [e] at mP; exact hNA (eq_of_cong_null h1 h2 h3 mP.2).symm
    have hPN : Pm ≠ N := by
      intro e; rw [e] at mP; exact hNA (h3 A N N mP.2).symm
    have cAPN : G.Col A Pm N := Or.inl mP.1
    have nP : ¬ G.Col A B Pm := fun hp =>
      cN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hPA) (Or.inr (Or.inl (bet_trivial h3 h4 Pm A)))
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cAB_A hp cAB_B) cAPN)
    have hPB : Pm ≠ B := by intro e; rw [e] at nP; exact nP cAB_B
    have hin : G.InAngle Pm A B N := ⟨hAB, hNB, hPB, Pm, mP.1, Or.inr (out_refl h3 h4 hPB)⟩
    have hnout : ¬ G.Out B Pm N := fun o =>
      cN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hPN (col_rot cAPN) (col_rot (col_of_out h3 h4 h6 h7 o))
        (Or.inl (bet_trivial h3 h4 Pm N)))
    exact os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nP) cAB_A ⟨hPA, hNA, Or.inl mP.1⟩))
      (meet_side h1 h2 h3 h4 h5 h6 h7 h8 nB nP (meets Pm hin hnout))

/-- The angle ABC and the angle CBA have the same interior.  Footprint: A3, A4, A6, A7. -/
theorem inangle_symm (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {Pp A B C : P}
    (h : G.InAngle Pp A B C) : G.InAngle Pp C B A := by
  obtain ⟨hAB, hCB, hPB, X, hX, hx⟩ := h
  exact ⟨hCB, hAB, hPB, X, bet_symm h3 h4 h6 h7 hX, hx⟩

/-- **The interior of an angle depends only on its arms** (SST 11.24–11.25, crossbar transfer):
if the ray BPp crosses the segment AC and A' is on the ray BA, it crosses A'C. Proof: A and C
are on opposite sides of the line BX (X the crossing), A' is on A's side, so A'C crosses BX at
some T; T is on C's side of BA, as X is, so T is on the ray BX, not the opposite ray.
Footprint: A1–A8. -/
theorem inangle_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {Pp A A' B C : P} (nC : ¬ G.Col B A C) (h : G.InAngle Pp A B C)
    (hout : G.Out B A A') : G.InAngle Pp A' B C := by
  obtain ⟨-, hCB, hPB, X, hX, hXB | oX⟩ := h
  · exfalso; rw [hXB] at hX; exact nC (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 hX)))
  have hA'B : A' ≠ B := hout.2.1
  refine ⟨hA'B, hCB, hPB, ?_⟩
  have cBA_B : G.Col B A B := Or.inr (Or.inl (bet_trivial h3 h4 A B))
  have cBA_A : G.Col B A A := Or.inl (bet_trivial h3 h4 B A)
  have cBAA' : G.Col B A A' := col_of_out h3 h4 h6 h7 hout
  have hCA : C ≠ A := by intro e; rw [e] at nC; exact nC cBA_A
  have hCA' : C ≠ A' := by intro e; rw [e] at nC; exact nC cBAA'
  by_cases hXA : X = A
  · rw [hXA] at oX
    exact ⟨A', bet_trivial_left h3 h4 h6 h7 A' C, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm hout) oX)⟩
  by_cases hXC : X = C
  · rw [hXC] at oX
    exact ⟨C, bet_trivial h3 h4 A' C, Or.inr oX⟩
  have hXB : X ≠ B := oX.1
  have osX : G.OS B A C X := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nC) cBA_A ⟨hCA, hXA, Or.inr hX⟩
  have nX : ¬ G.Col B A X := by obtain ⟨D, -, t2⟩ := osX; exact t2.1
  have nXA : ¬ G.Col B X A := fun h => nX (col_swap h3 h4 h6 h7 (col_rot (col_rot h)))
  have nXC : ¬ G.Col B X C := fun h =>
    nC (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXC (col_rot (Or.inl hX)) (col_rot h)
      (Or.inl (bet_trivial h3 h4 X C))))
  have cBX_B : G.Col B X B := Or.inr (Or.inl (bet_trivial h3 h4 X B))
  have ts1 : G.TS B X A C := ⟨nXA, nXC, X, Or.inl (bet_trivial h3 h4 B X), hX⟩
  have os2 : G.OS B X A A' := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nXA) cBX_B hout
  have nA' : ¬ G.Col B X A' := by obtain ⟨D, -, t2⟩ := os2; exact t2.1
  obtain ⟨-, -, T, hT, hbT⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 ts1 os2
  have hTB : T ≠ B := by
    intro e; rw [e] at hbT
    exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hA'B) (Or.inr (Or.inl (bet_trivial h3 h4 A' B)))
      (col_of_out h3 h4 h6 h7 (out_symm hout)) (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 hbT))))
  have hTA' : T ≠ A' := by intro e; rw [e] at hT; exact nA' hT
  have osT : G.OS B A C T := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nC) cBAA' ⟨hCA', hTA', Or.inr hbT⟩
  have nT : ¬ G.Col B A T := by obtain ⟨D, -, t2⟩ := osT; exact t2.1
  rcases bet_or_out h3 h4 h6 h7 hTB hXB (col_rot (col_rot hT)) with hb | ho
  · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nT, nX, B, cBA_B, hb⟩ (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osT) osX)).elim
  · exact ⟨T, hbT, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ho oX)⟩

/-- The same for the other arm.  Footprint: A1–A8. -/
theorem inangle_out_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {Pp A B C C' : P} (nC : ¬ G.Col B A C)
    (h : G.InAngle Pp A B C) (hout : G.Out B C C') : G.InAngle Pp A B C' :=
  inangle_symm h3 h4 h6 h7 (inangle_out h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nC (col_rot (col_swap h3 h4 h6 h7 k)))
    (inangle_symm h3 h4 h6 h7 h) hout)

/-- **§1: parallelism is a property of the ray BN**, not of the point N chosen on it.
Footprint: A1–A8. -/
theorem bolyai_par_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M N N' : P} (h : G.BolyaiPar B N A M) (hout : G.Out B N N') :
    G.BolyaiPar B N' A M := by
  have nN := (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h).1
  obtain ⟨nB, -, nomeet, meets⟩ := h
  have nN' : ¬ G.Col B A N' :=
    not_col_of_out h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nN (col_swap h3 h4 h6 h7 k))
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hout
  refine ⟨nB, hout.2.1, ?_, ?_⟩
  · rintro ⟨X, rB, rA⟩
    apply nomeet
    refine ⟨X, ?_, rA⟩
    rcases rB with e | o
    · exact Or.inl e
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o (out_symm hout))
  · intro Pp hin hno
    exact meets Pp (inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nN' hin (out_symm hout))
      (fun o => hno (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o hout))

/-- **Outer Pasch** (SST 9.6, for a proper triangle ABC): if C is between A and Pp and Q is
between B and C, the line PpQ, continued beyond Q, crosses the segment AB. Proof: B and C are
on opposite sides of the line PpQ and A is on C's side, so AB crosses it at some X; then X and
Pp are on opposite sides of the line BC, and the crossing of XPp with BC can only be Q.
Tarski's A7 is the inner form; this outer form costs the side theory of chapter 9.
Footprint: A1–A8. -/
theorem outer_pasch (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C Pp Q : P} (nC : ¬ G.Col A B C) (hb1 : G.Bet A C Pp)
    (hb2 : G.Bet B Q C) : ∃ X, G.Bet A X B ∧ G.Bet Pp Q X := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  by_cases hQB : Q = B
  · rw [hQB]; exact ⟨B, bet_trivial h3 h4 A B, bet_trivial h3 h4 Pp B⟩
  by_cases hQC : Q = C
  · rw [hQC]; exact ⟨A, bet_trivial_left h3 h4 h6 h7 A B, bs hb1⟩
  by_cases hPC : Pp = C
  · rw [hPC]; exact ⟨B, bet_trivial h3 h4 A B, bs hb2⟩
  have hAB : A ≠ B := by
    intro e; rw [e] at nC; exact nC (Or.inr (Or.inr (bet_trivial h3 h4 C B)))
  have hAC : A ≠ C := by
    intro e; rw [e] at nC; exact nC (Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have hBC : B ≠ C := by
    intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial h3 h4 A C))
  have hAP : A ≠ Pp := by
    intro e; rw [← e] at hb1; exact hAC (h6 A C hb1)
  have nACB : ¬ G.Col A C B := fun k => nC (col_rot (col_swap h3 h4 h6 h7 k))
  have meetC : ∀ Z, G.Col A C Z → G.Col B C Z → Z = C := fun Z k1 k2 =>
    l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAC hBC nACB k1 (Or.inl (bet_trivial h3 h4 A C)) k2 (Or.inl (bet_trivial h3 h4 B C))
  have cAC_P : G.Col A C Pp := Or.inl hb1
  have cBC_Q : G.Col B C Q := Or.inr (Or.inl (bs hb2))
  have hPQ : Pp ≠ Q := by
    intro e; rw [e] at cAC_P; exact hQC (meetC Q cAC_P cBC_Q)
  have nPQC : ¬ G.Col Pp Q C := fun k =>
    hQC (meetC Q (col3 h1 h2 h3 h4 h5 h6 h7 h8 hPC (col_swap h3 h4 h6 h7 (col_rot cAC_P))
      (Or.inl (bet_trivial h3 h4 Pp C)) (col_rot (col_swap h3 h4 h6 h7 k))) cBC_Q)
  have nPQB : ¬ G.Col Pp Q B := fun k =>
    hPC (meetC Pp cAC_P (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 hQB (col_rot k) (Or.inl (bet_trivial h3 h4 Q B))
      (Or.inr (Or.inr (bs hb2))))))
  have cPQ_P : G.Col Pp Q Pp := Or.inr (Or.inl (bet_trivial h3 h4 Q Pp))
  have cPQ_Q : G.Col Pp Q Q := Or.inl (bet_trivial h3 h4 Pp Q)
  have ts1 : G.TS Pp Q B C := ⟨nPQB, nPQC, Q, cPQ_Q, hb2⟩
  have os1 : G.OS Pp Q C A :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nPQC) cPQ_P ⟨Ne.symm hPC, hAP, Or.inl (bs hb1)⟩
  obtain ⟨-, -, X, hX, hAXB⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 ts1) os1
  have nBCA : ¬ G.Col B C A := fun k => nC (col_rot (col_rot k))
  have nBCP : ¬ G.Col B C Pp := fun k => hPC (meetC Pp cAC_P k)
  have ts2 : G.TS B C A Pp := ⟨nBCA, nBCP, C, Or.inl (bet_trivial h3 h4 B C), hb1⟩
  have hXB : X ≠ B := by intro e; rw [e] at hX; exact nPQB hX
  have os2 : G.OS B C A X :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBCA) (Or.inr (Or.inl (bet_trivial h3 h4 C B)))
      ⟨hAB, hXB, Or.inr (bs hAXB)⟩
  obtain ⟨-, -, T, hT, hXTP⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 ts2 os2
  have hTQ : T = Q :=
    l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hPQ hBC nPQB (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hPQ hX cPQ_P hXTP) cPQ_Q hT cBC_Q
  rw [hTQ] at hXTP
  exact ⟨X, hAXB, bs hXTP⟩

/-- **Bolyai §2, first case**: if bn ∥ am and c lies on bn (between b and n), then cn ∥ am.
Bolyai: "si c in bn~ sit; bd~ secat am~ (propter bn|||am), adeoque et cd~ secat am~". Proof:
a ray cPp inside the angle acn crosses an at E; the ray bE is inside abn, so it meets am at Y.
If Y were between b and E, outer Pasch would make am meet bn. So E is between b and Y; the
segments Eb and ca cross at Z (inner Pasch, A7), and outer Pasch in the triangle aYZ carries
the ray cE across aY.  Footprint: A1–A8 — Bolyai's second case (c behind b) needs §1's
existence claim, hence continuity, and is not covered here. -/
theorem bolyai_2a (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C M N : P} (h : G.BolyaiPar B N A M) (hb : G.Bet B C N)
    (hCB : C ≠ B) (hCN : C ≠ N) : G.BolyaiPar C N A M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨nN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have oBCN : G.Out B C N := ⟨hCB, hNB, Or.inl hb⟩
  have osCM : G.OS A B C M := os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osNM) cAB_B (out_symm oBCN))
  have nC : ¬ G.Col A B C := by obtain ⟨D, t1, -⟩ := osCM; exact t1.1
  have hCA : C ≠ A := by intro e; rw [e] at nC; exact nC cAB_A
  refine ⟨?_, Ne.symm hCN, ?_, ?_⟩
  · -- c is off the line am
    intro k
    rcases bet_or_out h3 h4 h6 h7 hCA (Ne.symm hAM) (col_rot (col_rot k)) with hb' | ho
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nC, nM, A, cAB_A, hb'⟩ osCM
    · exact nomeet ⟨C, Or.inr oBCN, Or.inr ho⟩
  · -- the ray cn lies inside the ray bn, so it does not meet am
    rintro ⟨X, rC, rA⟩
    apply nomeet
    refine ⟨X, ?_, rA⟩
    rcases rC with e | o
    · rw [e]; exact Or.inr oBCN
    · have hXCB : G.Bet X C B := bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm o) (bs hb)
      have hXB : X ≠ B := by
        intro e; rw [e] at hXCB; exact hCB (h6 B C hXCB).symm
      exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXB, hCB, Or.inr (bs hXCB)⟩ oBCN)
  · -- every ray cPp inside acn meets am
    intro Pp hin hno
    obtain ⟨-, -, -, E, hAEN, hE⟩ := hin
    have hNC : N ≠ C := Ne.symm hCN
    have noBEN : ∀ {E0 : P}, G.Bet A E0 N → E0 ≠ N → ¬ G.Col B E0 N := fun {E0} hAE hEN k =>
      nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hEN (Or.inr (Or.inr hAE)) (col_rot k) (Or.inl (bet_trivial h3 h4 E0 N)))
    rcases hE with eC | oE
    · rw [eC] at hAEN
      exact (nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hNC (Or.inl (bs hAEN)) (Or.inl (bs hb))
        (Or.inr (Or.inl (bet_trivial h3 h4 C N))))).elim
    by_cases hEA : E = A
    · rw [hEA] at oE
      exact ⟨A, Or.inr oE, Or.inl rfl⟩
    by_cases hEN : E = N
    · rw [hEN] at oE; exact (hno (out_symm oE)).elim
    have hEB : E ≠ B := by
      intro e; rw [e] at hAEN; exact nN (Or.inl hAEN)
    have hnoE : ¬ G.Out B E N := fun o => noBEN hAEN hEN (col_of_out h3 h4 h6 h7 o)
    obtain ⟨Y, rBY, rAY⟩ :=
      meets E ⟨hAB, hNB, hEB, E, hAEN, Or.inr (out_refl h3 h4 hEB)⟩ hnoE
    rcases rBY with eY | oBY
    · rw [eY] at rAY
      rcases rAY with e | o
      · exact (hAB e.symm).elim
      · exact (nM (col_of_out h3 h4 h6 h7 o)).elim
    rcases rAY with eYA | oAY
    · rw [eYA] at oBY
      exact (nN (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEA)
        (col_rot (col_of_out h3 h4 h6 h7 oBY)) (Or.inl hAEN)
        (Or.inr (Or.inl (bet_trivial h3 h4 E A))))))).elim
    have hYA : Y ≠ A := oAY.1
    have hEC : E ≠ C := oE.1
    rcases oBY.2.2 with hBYE | hBEY
    · -- Y between b and E: then am would meet bn
      exfalso
      obtain ⟨X, hNXB, hAYX⟩ := outer_pasch h1 h2 h3 h4 h5 h6 h7 h8
        (fun k => noBEN hAEN hEN (col_rot k)) (bs hAEN) hBYE
      have hXA : X ≠ A := by
        intro e; rw [e] at hAYX; exact hYA (h6 A Y hAYX).symm
      by_cases hXB : X = B
      · rw [hXB] at hAYX
        exact nM (col_of_out h3 h4 h6 h7
          (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨hYA, Ne.symm hAB, Or.inl hAYX⟩) oAY))
      · exact nomeet ⟨X, Or.inr ⟨hXB, hNB, Or.inl (bs hNXB)⟩,
          Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hYA, Or.inr hAYX⟩ oAY)⟩
    · -- E between b and Y
      by_cases hEY : E = Y
      · rw [← hEY] at oAY
        exact ⟨E, Or.inr oE, Or.inr oAY⟩
      obtain ⟨Z, hEZB, hCZA⟩ := h7 A B N E C hAEN hb
      have hYEZ : G.Bet Y E Z := bet_inner_trans h3 h4 h6 h7 (bs hBEY) hEZB
      have nAYB : ¬ G.Col A Y B := fun k =>
        nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYA) (Or.inr (Or.inl (bet_trivial h3 h4 Y A)))
          (col_of_out h3 h4 h6 h7 oAY) k)
      have nAYZ : ¬ G.Col A Y Z := by
        intro k
        have eZY : Z = Y := l6_21 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYA) (Ne.symm hEB) nAYB k
          (Or.inl (bet_trivial h3 h4 A Y)) (Or.inr (Or.inl hEZB)) (Or.inl hBEY)
        rw [eZY] at hEZB
        exact hEY (bet_antisymm h6 h7 hEZB (bs hBEY))
      obtain ⟨X, hAXY, hCEX⟩ := outer_pasch h1 h2 h3 h4 h5 h6 h7 h8 nAYZ (bs hCZA) hYEZ
      have hXC : X ≠ C := by
        intro e; rw [e] at hCEX; exact hEC (h6 C E hCEX).symm
      refine ⟨X, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨hEC, hXC, Or.inl hCEX⟩) oE), ?_⟩
      by_cases hXA : X = A
      · exact Or.inl hXA
      · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hYA, Or.inl hAXY⟩ oAY)

/-- **Ordering two rays on one side of a line** (SST 11.x, in the plane): if N and N' are on
the same side of the line BA, then BN and BN' are the same ray, or one lies inside the angle
between BA and the other. Proof by plane separation with respect to the line BN: if A and N'
are on opposite sides, AN' crosses BN on the ray BN; if on the same side, reflect A in B to A',
and N'A' crosses the ray BN at T, which puts A and N on opposite sides of BN'.
Footprint: A1–A9. -/
theorem os_inangle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B N N' : P} (nN : ¬ G.Col B A N)
    (nN' : ¬ G.Col B A N') (os : G.OS B A N N') :
    G.Out B N N' ∨ G.InAngle N A B N' ∨ G.InAngle N' A B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hBA : B ≠ A := ne_of_not_col h3 h4 h6 h7 nN
  have hAB : A ≠ B := Ne.symm hBA
  have cBA_B : G.Col B A B := Or.inr (Or.inl (bet_trivial h3 h4 A B))
  have cBA_A : G.Col B A A := Or.inl (bet_trivial h3 h4 B A)
  have hNB : N ≠ B := by intro e; rw [e] at nN; exact nN cBA_B
  have hN'B : N' ≠ B := by intro e; rw [e] at nN'; exact nN' cBA_B
  have hNA : N ≠ A := by intro e; rw [e] at nN; exact nN cBA_A
  have hN'A : N' ≠ A := by intro e; rw [e] at nN'; exact nN' cBA_A
  have nA_BN : ¬ G.Col B N A := fun k => nN (col_rot (col_swap h3 h4 h6 h7 k))
  have nA_BN' : ¬ G.Col B N' A := fun k => nN' (col_rot (col_swap h3 h4 h6 h7 k))
  -- a point of the line BX (X off BA), on X's side of BA, is on the ray BX
  have onray : ∀ {X T : P}, ¬ G.Col B A X → X ≠ B → G.Col B X T → T ≠ B →
      G.OS B A X T → G.Out B T X := fun {X T} nX hXB hT hTB osT => by
    have nT : ¬ G.Col B A T := by obtain ⟨D, -, t2⟩ := osT; exact t2.1
    rcases bet_or_out h3 h4 h6 h7 hTB hXB (col_rot (col_rot hT)) with hb | ho
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nT, nX, B, cBA_B, hb⟩ (os_symm osT)).elim
    · exact ho
  by_cases cN' : G.Col B N N'
  · left
    rcases bet_or_out h3 h4 h6 h7 hNB hN'B (col_swap h3 h4 h6 h7 cN') with hb | ho
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nN, nN', B, cBA_B, hb⟩ os).elim
    · exact ho
  right
  rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nA_BN cN' with ts | os2
  · -- AN' crosses the ray BN
    left
    obtain ⟨-, -, T, hT, hAT⟩ := ts
    have hTB : T ≠ B := by
      intro e; rw [e] at hAT; exact nN' (Or.inr (Or.inr (bs hAT)))
    have hTA : T ≠ A := by intro e; rw [e] at hT; exact nA_BN hT
    have osT : G.OS B A N T :=
      os_trans h1 h2 h3 h4 h5 h6 h7 h8 os (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nN') cBA_A ⟨hN'A, hTA, Or.inr hAT⟩)
    exact ⟨hAB, hN'B, hNB, T, hAT, Or.inr (onray nN hNB hT hTB osT)⟩
  · -- A and N' on the same side of BN: then A and N are on opposite sides of BN'
    right
    obtain ⟨A', mA⟩ := reflect_exists h1 h2 h4 B A
    have hA'B : A' ≠ B := by
      intro e; rw [e] at mA; exact hAB (h3 A B B mA.2)
    have cBAA' : G.Col B A A' := Or.inr (Or.inr (bs mA.1))
    have hN'A' : N' ≠ A' := by intro e; rw [e] at nN'; exact nN' cBAA'
    have nA'_BN : ¬ G.Col B N A' := fun k =>
      nA_BN (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNB) (Or.inr (Or.inl (bet_trivial h3 h4 N B))) k
        (midpoint_symm h1 h2 h3 h4 h6 h7 mA))
    have nA'_BN' : ¬ G.Col B N' A' := fun k =>
      nA_BN' (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hN'B) (Or.inr (Or.inl (bet_trivial h3 h4 N' B))) k
        (midpoint_symm h1 h2 h3 h4 h6 h7 mA))
    have ts3 : G.TS B N A A' :=
      ⟨nA_BN, nA'_BN, B, Or.inr (Or.inl (bet_trivial h3 h4 N B)), mA.1⟩
    obtain ⟨-, -, T, hT, hNT⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 ts3 os2
    have hTB : T ≠ B := by
      intro e; rw [e] at hNT
      exact nN' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hA'B) (Or.inr (Or.inl (bet_trivial h3 h4 A' B)))
        (Or.inr (Or.inr mA.1)) (Or.inr (Or.inr hNT)))
    have hTA' : T ≠ A' := by intro e; rw [e] at hT; exact nA'_BN hT
    have hTN' : T ≠ N' := by intro e; rw [e] at hT; exact cN' hT
    have oT : G.Out B T N :=
      onray nN hNB hT hTB
        (os_trans h1 h2 h3 h4 h5 h6 h7 h8 os (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nN') cBAA' ⟨hN'A', hTA', Or.inr (bs hNT)⟩))
    have ts5 : G.TS B N' A A' :=
      ⟨nA_BN', nA'_BN', B, Or.inr (Or.inl (bet_trivial h3 h4 N' B)), mA.1⟩
    have osTA' : G.OS B N' A' T :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nA'_BN') (Or.inl (bet_trivial h3 h4 B N'))
        ⟨fun e => hN'A' e.symm, hTN', Or.inr hNT⟩
    have tsAT : G.TS B N' A T := ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 ts5) osTA')
    have osTN : G.OS B N' T N :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 tsAT.2.1) (Or.inr (Or.inl (bet_trivial h3 h4 N' B))) oT
    obtain ⟨-, -, S, hS, hASN⟩ :=
      ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 tsAT) osTN)
    have hSB : S ≠ B := by
      intro e; rw [e] at hASN; exact nN (Or.inr (Or.inr (bs hASN)))
    have hSA : S ≠ A := by intro e; rw [e] at hS; exact nA_BN' hS
    exact ⟨hAB, hNB, hN'B, S, hASN, Or.inr (onray nN' hN'B hS hSB
      (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm os) (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nN) cBA_A ⟨hNA, hSA, Or.inr hASN⟩)))⟩

/-- **Bolyai §1, uniqueness** ("et quidem unicam"): from a point b there is at most one parallel
ray to am. If bn and bn' were both parallel and different, one would lie inside the other's
angle with ba (`os_inangle`), and so would meet am.  Footprint: A1–A9. -/
theorem bolyai_par_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N N' : P} (h : G.BolyaiPar B N A M)
    (h' : G.BolyaiPar B N' A M) : G.Out B N N' := by
  obtain ⟨nN, os1⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  obtain ⟨nN', os2⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h'
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nN
  have os : G.OS B A N N' :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inl (bet_trivial h3 h4 B A))
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB (os_trans h1 h2 h3 h4 h5 h6 h7 h8 os1 (os_symm os2))
  by_cases o : G.Out B N N'
  · exact o
  exfalso
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nN (col_swap h3 h4 h6 h7 k))
    (fun k => nN' (col_swap h3 h4 h6 h7 k)) os with o' | i | i
  · exact o o'
  · exact h.2.2.1 (h'.2.2.2 N i o)
  · exact h'.2.2.1 (h.2.2.2 N' i (fun k => o (out_symm k)))

/-- From any point D of a parallel ray BR, the ray continues as a parallel ray DR' on the same
line (§2 first case, after moving R beyond D).  Footprint: A1–A8. -/
theorem bolyai_par_through (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A M B R D : P} (h : G.BolyaiPar B R A M)
    (hD : G.OnRay B R D) : ∃ R', G.BolyaiPar D R' A M ∧ G.Col B R D ∧ G.Col B R R' := by
  rcases hD with e | oD
  · rw [e]
    exact ⟨R, h, Or.inr (Or.inl (bet_trivial h3 h4 R B)), Or.inl (bet_trivial h3 h4 B R)⟩
  · have hDB : D ≠ B := oD.1
    obtain ⟨R', mR⟩ := reflect_exists h1 h2 h4 D B
    have hR'D : R' ≠ D := by
      intro e; rw [e] at mR; exact hDB (h3 B D D mR.2).symm
    have hR'B : R' ≠ B := by
      intro e; rw [e] at mR; exact hDB (h6 B D mR.1).symm
    have oRR' : G.Out B R R' := out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oD) ⟨hDB, hR'B, Or.inl mR.1⟩
    exact ⟨R', bolyai_2a h1 h2 h3 h4 h5 h6 h7 h8 (bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 h oRR') mR.1 hDB (Ne.symm hR'D),
      col_of_out h3 h4 h6 h7 (out_symm oD), col_of_out h3 h4 h6 h7 oRR'⟩

/-- **Bolyai §3**: if br and cs are both parallel to am, and c is not on the line br, the rays br
and cs do not meet. Bolyai: a common point d would give two parallels dr, ds from d (§2), which
coincide (§1), so c would be on br.  Footprint: A1–A9. -/
theorem bolyai_3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A M B R C S : P} (hr : G.BolyaiPar B R A M)
    (hs : G.BolyaiPar C S A M) (nC : ¬ G.Col B R C) :
    ¬ ∃ D, G.OnRay B R D ∧ G.OnRay C S D := by
  rintro ⟨D, rB, rC⟩
  obtain ⟨R1, p1, cD1, cR1⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 hr rB
  obtain ⟨S1, p2, cD2, cS1⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 hs rC
  have o : G.Out D R1 S1 := bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 p2
  have hBR : B ≠ R := Ne.symm hr.2.1
  have hCS : C ≠ S := Ne.symm hs.2.1
  have cDS1C : G.Col D S1 C :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 hCS cD2 cS1 (Or.inr (Or.inl (bet_trivial h3 h4 S C)))
  have cDR1C : G.Col D R1 C :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm p2.2.1) (Or.inr (Or.inl (bet_trivial h3 h4 S1 D)))
      (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))) cDS1C
  exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm p1.2.1)
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBR cD1 cR1 (Or.inr (Or.inl (bet_trivial h3 h4 R B))))
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBR cD1 cR1 (Or.inl (bet_trivial h3 h4 B R))) cDR1C)

/-! ### Toward §1's existence claim -/

/-- **A non-meeting line through b**: reflect the line am in the midpoint O of ab; the image is
a line through b, and continuing it through b gives a point Q on m's side of ab such that the
line bQ has no point in common with the line am. (A common point Z and its mirror image in O
would both lie on both lines; the lines are different, so Z = O, which would put O, hence b, on
am.) No continuity, no parallel axiom.  Footprint: A1–A8. -/
theorem alt_ray (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M : P} (nB : ¬ G.Col A M B) :
    ∃ Q, Q ≠ B ∧ G.OS A B M Q ∧ ∀ Z, G.Col A M Z → ¬ G.Col B Q Z := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  obtain ⟨O, mO⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  obtain ⟨Ms, mMs⟩ := reflect_exists h1 h2 h4 O M
  obtain ⟨Q, mQ⟩ := reflect_exists h1 h2 h4 B Ms
  have cO : G.Col A B O := Or.inr (Or.inl (bs mO.1))
  have hOA : O ≠ A := by
    intro e; rw [e] at mO; exact hAB (eq_of_cong_null h1 h2 h3 mO.2)
  have nMs : ¬ G.Col A B Ms := fun k =>
    nM (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hAB cO k (midpoint_symm h1 h2 h3 h4 h6 h7 mMs))
  have nQ : ¬ G.Col A B Q := fun k =>
    nMs (col_of_reflect_line h1 h2 h3 h4 h5 h6 h7 h8 hAB cAB_B k (midpoint_symm h1 h2 h3 h4 h6 h7 mQ))
  have hQB : Q ≠ B := by intro e; rw [e] at nQ; exact nQ cAB_B
  have hBMs : B ≠ Ms := by intro e; rw [← e] at nMs; exact nMs cAB_B
  refine ⟨Q, hQB, ⟨Ms, ⟨nM, nMs, O, cO, mMs.1⟩, ⟨nQ, nMs, B, cAB_B, bs mQ.1⟩⟩, ?_⟩
  intro Z hZ hZ'
  obtain ⟨Zb, mZ⟩ := reflect_exists h1 h2 h4 O Z
  have mO' := midpoint_symm h1 h2 h3 h4 h6 h7 mO
  have mMs' := midpoint_symm h1 h2 h3 h4 h6 h7 mMs
  have cBMsZ : G.Col B Ms Z :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQB) (Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
      (Or.inr (Or.inr mQ.1)) hZ'
  have c1 : G.Col B Ms Zb := col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hZ
    ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 mO mMs, l7_13 h1 h2 h3 h4 h5 h6 h7 mO mZ, l7_13 h1 h2 h3 h4 h5 h6 h7 mMs mZ⟩
  have c2 : G.Col A M Zb := col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 cBMsZ
    ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 mO' mMs', l7_13 h1 h2 h3 h4 h5 h6 h7 mO' mZ, l7_13 h1 h2 h3 h4 h5 h6 h7 mMs' mZ⟩
  have e : Z = Zb := l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAM hBMs nB hZ c2 cBMsZ c1
  rw [← e] at mZ
  have eO : O = Z := midpoint_self h6 mZ
  rw [← eO] at hZ
  exact nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hOA) (Or.inr (Or.inl (bet_trivial h3 h4 O A)))
    (col_rot (col_swap h3 h4 h6 h7 hZ)) (Or.inl mO.1))

/-- **Crossbar in a triangle**: if x is on the ray BZ and y between A and x, the ray By meets
the segment AZ (outer Pasch if x is before Z, inner Pasch A7 if beyond).  Footprint: A1–A8. -/
theorem cross_segment (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B Z x y : P} (nZ : ¬ G.Col A B Z) (hyx : G.Bet A y x)
    (ox : G.Out B x Z) : ∃ W, G.Bet A W Z ∧ G.Out B W y := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hyB : y ≠ B := by
    intro e; rw [e] at hyx
    exact nZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm ox.1) (Or.inr (Or.inr hyx))
      (Or.inr (Or.inl (bet_trivial h3 h4 x B))) (col_of_out h3 h4 h6 h7 ox))
  have noB : ∀ {W : P}, G.Bet Z W A → W ≠ B := fun {W} h e => by
    rw [e] at h; exact nZ (Or.inl (bs h))
  by_cases hxZ : x = Z
  · rw [hxZ] at hyx
    exact ⟨y, hyx, out_refl h3 h4 hyB⟩
  rcases ox.2.2 with hBxZ | hBZx
  · have nZAx : ¬ G.Col Z A x := fun k =>
      nZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hxZ) (col_rot (col_swap h3 h4 h6 h7 k)) (Or.inl (bs hBxZ))
        (Or.inr (Or.inl (bet_trivial h3 h4 x Z))))
    obtain ⟨X, hZXA, hByX⟩ := outer_pasch h1 h2 h3 h4 h5 h6 h7 h8 nZAx (bs hBxZ) hyx
    exact ⟨X, bs hZXA, noB hZXA, hyB, Or.inr hByX⟩
  · obtain ⟨W, hyWB, hZWA⟩ := h7 A B x y Z hyx hBZx
    exact ⟨W, bs hZWA, noB hZWA, hyB, Or.inl (bs hyWB)⟩

/-- **Bolyai's turning, monotone**: if the ray Bx meets the ray AM and y lies between A and x,
the ray By meets AM too — turning less far towards M keeps the ray meeting AM.
Footprint: A1–A8. -/
theorem meets_mono (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M x y : P} (nB : ¬ G.Col A M B)
    (hx : ∃ Z, G.OnRay B x Z ∧ G.OnRay A M Z) (hyx : G.Bet A y x) :
    ∃ Z, G.OnRay B y Z ∧ G.OnRay A M Z := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨Z, rB, rA⟩ := hx
  rcases rB with eZ | oZ
  · exfalso
    rw [eZ] at rA
    rcases rA with e | o
    · exact hAB e.symm
    · exact nB (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o)))
  have ox : G.Out B x Z := out_symm oZ
  rcases rA with eZA | oA
  · rw [eZA] at ox
    by_cases hyA : y = A
    · refine ⟨A, Or.inr ?_, Or.inl rfl⟩
      rw [hyA]; exact out_refl h3 h4 hAB
    have hxA : x ≠ A := by
      intro e; rw [e] at hyx; exact hyA (h6 A y hyx).symm
    have hyB : y ≠ B := by
      intro e; rw [e] at hyx; exact not_bet_of_out h3 h4 h6 h7 ox (bs hyx)
    have cyBA : G.Col y B A :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hxA) (Or.inr (Or.inl (bs hyx)))
        (col_swap h3 h4 h6 h7 (col_rot (col_of_out h3 h4 h6 h7 ox)))
        (Or.inr (Or.inl (bet_trivial h3 h4 x A)))
    rcases bet_or_out h3 h4 h6 h7 hyB hAB cyBA with hb | ho
    · exact (not_bet_of_out h3 h4 h6 h7 ox (bs (bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs hb) hyx))).elim
    · exact ⟨A, Or.inr (out_symm ho), Or.inl rfl⟩
  · have hZA : Z ≠ A := oA.1
    have nZ : ¬ G.Col A B Z := fun k =>
      nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZA) (Or.inr (Or.inl (bet_trivial h3 h4 Z A)))
        (col_of_out h3 h4 h6 h7 oA) (col_rot (col_swap h3 h4 h6 h7 k)))
    obtain ⟨W, hAWZ, oW⟩ := cross_segment h1 h2 h3 h4 h5 h6 h7 h8 nZ hyx ox
    refine ⟨W, Or.inr oW, ?_⟩
    by_cases hWA : W = A
    · exact Or.inl hWA
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWA, hZA, Or.inl hAWZ⟩ oA)

/-- **Bolyai §1, existence** ("Dari talem bn … e quovis puncto b (extra am~)"): from every point b
off the line am there is a ray bn parallel to am. Bolyai turns bc about b "donec … primum non
secat"; here: take the ray bQ of `alt_ray` (it misses am), split the crossbar AQ into the points
whose ray from b meets am and those whose ray does not (`meets_mono` orders them), and let N be
the Dedekind cut (A11). Rays below N meet am; if bN itself met am at Z, a point Z' beyond Z on am
would give a meeting ray beyond N (crossbar, `os_inangle`), against the cut.
Footprint: A1–A9 and A11 — no parallel axiom. -/
theorem bolyai_par_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M : P}
    (nB : ¬ G.Col A M B) : ∃ N, G.BolyaiPar B N A M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O Pp Z : P}, G.OnRay O Pp Z → G.Col O Pp Z := fun {O Pp Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Pp O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  obtain ⟨Q, -, osMQ, disj⟩ := alt_ray h1 h2 h3 h4 h5 h6 h7 h8 nB
  have nQ : ¬ G.Col A B Q := by obtain ⟨D, -, t2⟩ := osMQ; exact t2.1
  -- the two halves of the crossbar AQ
  have order : ∀ x, (G.Bet A x Q ∧ ∃ Z, G.OnRay B x Z ∧ G.OnRay A M Z) →
      ∀ y, (G.Bet A y Q ∧ ¬ ∃ Z, G.OnRay B y Z ∧ G.OnRay A M Z) → G.Bet A x y := by
    intro x hx y hy
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hx.1 hy.1 with h | h
    · exact h
    · exact (hy.2 (meets_mono h1 h2 h3 h4 h5 h6 h7 h8 nB hx.2 h)).elim
  obtain ⟨N, hN⟩ := h11 {x | G.Bet A x Q ∧ ∃ Z, G.OnRay B x Z ∧ G.OnRay A M Z}
    {y | G.Bet A y Q ∧ ¬ ∃ Z, G.OnRay B y Z ∧ G.OnRay A M Z} ⟨A, fun x hx y hy => order x hx y hy⟩
  have hAX : G.Bet A A Q ∧ ∃ Z, G.OnRay B A Z ∧ G.OnRay A M Z :=
    ⟨bet_trivial_left h3 h4 h6 h7 A Q, A, Or.inr (out_refl h3 h4 hAB), Or.inl rfl⟩
  have hQY : G.Bet A Q Q ∧ ¬ ∃ Z, G.OnRay B Q Z ∧ G.OnRay A M Z := ⟨bet_trivial h3 h4 A Q, fun ⟨Z, rB, rA⟩ => disj Z (colray rA) (colray rB)⟩
  have hANQ : G.Bet A N Q := hN A hAX Q hQY
  have hNB : N ≠ B := by intro e; rw [e] at hANQ; exact nQ (Or.inl hANQ)
  -- every point strictly before N on the crossbar has a meeting ray
  have below : ∀ E, G.Bet A E N → E ≠ N → ∃ Z, G.OnRay B E Z ∧ G.OnRay A M Z := by
    intro E hAEN hEN
    by_contra hno
    have hEY : G.Bet A E Q ∧ ¬ ∃ Z, G.OnRay B E Z ∧ G.OnRay A M Z := ⟨bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAEN hANQ, hno⟩
    exact hEN (bet_antisymm h6 h7 (bs hAEN) (bs (hN A hAX E hEY))).symm
  refine ⟨N, nB, hNB, ?_, ?_⟩
  · -- the ray bN does not meet am
    rintro ⟨Z, rB, rA⟩
    have cZ : G.Col A M Z := colray rA
    rcases rB with eZ | oZ
    · rw [eZ] at cZ; exact nB cZ
    -- a point Z' of am beyond Z
    obtain ⟨Z', oZ', hZZ', hAZZ'⟩ : ∃ Z', G.Out A Z' M ∧ Z ≠ Z' ∧ G.Bet A Z Z' := by
      rcases rA with eZA | oA
      · rw [eZA]
        exact ⟨M, out_refl h3 h4 (Ne.symm hAM), hAM, bet_trivial_left h3 h4 h6 h7 A M⟩
      · obtain ⟨Z', mZ⟩ := reflect_exists h1 h2 h4 Z A
        have hZ'Z : Z' ≠ Z := by
          intro e; rw [e] at mZ; exact oA.1 (h3 A Z Z mZ.2).symm
        have hZ'A : Z' ≠ A := by
          intro e; rw [e] at mZ; exact oA.1 (h6 A Z mZ.1).symm
        exact ⟨Z', out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hZ'A, oA.1, Or.inr mZ.1⟩ oA, Ne.symm hZ'Z, mZ.1⟩
    have cZ' : G.Col A M Z' := colray (Or.inr oZ')
    have osZ' : G.OS A B M Z' := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oZ')
    have nZ' : ¬ G.Col A B Z' := by obtain ⟨D, -, t2⟩ := osZ'; exact t2.1
    have swapBA : ∀ {X : P}, ¬ G.Col A B X → ¬ G.Col B A X := fun h k =>
      h (col_swap h3 h4 h6 h7 k)
    have os' : G.OS B A Z' Q :=
      os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inl (bet_trivial h3 h4 B A))
        (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osZ') osMQ)
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 (swapBA nZ') (swapBA nQ) os' with o | ⟨-, -, -, x', hx', hx''⟩ |
      ⟨-, -, -, x, hx, hx'⟩
    · exact disj Z' cZ' (col_of_out h3 h4 h6 h7 (out_symm o))
    · -- Z' inside the angle ABQ: its ray crosses AQ at x', a meeting point
      rcases hx'' with e | ox'
      · rw [e] at hx'; exact nQ (Or.inl hx')
      have hx'X : G.Bet A x' Q ∧ ∃ Z, G.OnRay B x' Z ∧ G.OnRay A M Z := ⟨hx', Z', Or.inr (out_symm ox'), Or.inr oZ'⟩
      have hx'NQ : G.Bet x' N Q := hN x' hx'X Q hQY
      have cBx'Z' : G.Col B x' Z' := col_of_out h3 h4 h6 h7 ox'
      rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hx' hANQ with hb | hb
      · -- x' before N: then the ray bx' meets am between A and Z, so Z' = that point
        by_cases hZA : Z = A
        · rw [hZA] at oZ
          have cx' : G.Col B A x' := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB)
            (Or.inl (bet_trivial h3 h4 B A))
            (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 (out_symm oZ)))) hb
          exact swapBA nZ' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm ox'.1) (Or.inr (Or.inl (bet_trivial h3 h4 x' B)))
            (col_rot (col_swap h3 h4 h6 h7 cx')) cBx'Z')
        · have nZ : ¬ G.Col A B Z := fun k =>
            nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZA) (Or.inr (Or.inl (bet_trivial h3 h4 Z A)))
              (col_rot (col_swap h3 h4 h6 h7 cZ)) (col_rot (col_swap h3 h4 h6 h7 k)))
          obtain ⟨W, hAWZ, oW⟩ := cross_segment h1 h2 h3 h4 h5 h6 h7 h8 nZ hb (out_symm oZ)
          have eW : W = Z' := l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAM (Ne.symm ox'.1) nB
            (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cZ hAWZ) cZ'
            (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oW))) cBx'Z'
          rw [eW] at hAWZ
          exact hZZ' (bet_antisymm h6 h7 (bs hAZZ') (bs hAWZ)).symm
      · -- x' after N: contradicts the cut
        by_cases hx'N : x' = N
        · rw [hx'N] at cBx'Z'
          exact hZZ' (l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hAM (Ne.symm hNB) nB cZ cZ'
            (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oZ))) cBx'Z')
        · exact hx'N (bet_antisymm h6 h7 hx'NQ (bet_trans_right h3 h4 h6 h7 hb hx'))
    · -- Q inside the angle ABZ': the ray bQ would cross the segment AZ' of am
      have cx : G.Col A M x := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cZ' hx
      rcases hx' with e | o
      · rw [e] at cx; exact nB cx
      · exact disj x cx (col_of_out h3 h4 h6 h7 (out_symm o))
  · -- every ray bPp inside abN (other than bN) meets am
    intro Pp hin hno
    obtain ⟨-, -, -, E, hAEN, hE⟩ := hin
    rcases hE with eB | oE
    · rw [eB] at hAEN; exact (nQ (Or.inl (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAEN hANQ))).elim
    have hEN : E ≠ N := by intro e; rw [e] at oE; exact hno (out_symm oE)
    obtain ⟨Z, rB, rA⟩ := below E hAEN hEN
    refine ⟨Z, ?_, rA⟩
    rcases rB with e | o
    · exact Or.inl e
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o oE)

/-- **The whole line of a parallel ray misses the line am**: if bn ∥ am, no point of the line bn
lies on the line am. The ray bn is on m's side of ab, so it could only meet the ray am, which it
doesn't. For the backward ray, compare bn with the non-meeting ray bQ of `alt_ray`: bQ inside
abn would meet am; bn inside abQ puts the backward ray on the far side of bQ, while the line am
lies wholly on a's side of bQ.  Footprint: A1–A9. -/
theorem bolyai_par_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N Z : P} (h : G.BolyaiPar B N A M)
    (hZ : G.Col B N Z) : ¬ G.Col A M Z := by
  intro hZ'
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O Pp Z : P}, G.OnRay O Pp Z → G.Col O Pp Z := fun {O Pp Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Pp O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨nN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  obtain ⟨Q, -, osMQ, disj⟩ := alt_ray h1 h2 h3 h4 h5 h6 h7 h8 nB
  have nQ : ¬ G.Col A B Q := by obtain ⟨D, -, t2⟩ := osMQ; exact t2.1
  have swapBA : ∀ {X : P}, ¬ G.Col A B X → ¬ G.Col B A X := fun h k =>
    h (col_swap h3 h4 h6 h7 k)
  have os : G.OS B A N Q :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inl (bet_trivial h3 h4 B A))
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osNM osMQ)
  -- if the lines bn and bQ coincided, Z would be on bQ
  have lineBQ : G.Col B Q N → False := fun k =>
    disj Z hZ' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNB) (Or.inr (Or.inl (bet_trivial h3 h4 N B)))
      (col_rot (col_swap h3 h4 h6 h7 k)) hZ)
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 (swapBA nN) (swapBA nQ) os with o | ⟨-, -, -, T, hAT, hT⟩ | i
  · exact lineBQ (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o)))
  · -- N inside the angle abQ
    rcases hT with eT | oT
    · rw [eT] at hAT; exact nQ (Or.inl hAT)
    have hZB : Z ≠ B := by intro e; rw [e] at hZ'; exact nB hZ'
    rcases bet_or_out h3 h4 h6 h7 hZB hNB (col_rot (col_rot hZ)) with hb | oZ
    · -- Z behind b: on the far side of bQ from a, but the line am is on a's side
      have nA_BQ : ¬ G.Col B Q A := disj A cAM_A
      have hTQ : T ≠ Q := by
        intro e; rw [e] at oT
        exact lineBQ (col_of_out h3 h4 h6 h7 oT)
      have hAQ : A ≠ Q := by intro e; rw [← e] at nA_BQ; exact nA_BQ (Or.inl (bet_trivial h3 h4 B A))
      have osAT : G.OS B Q A T :=
        os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nA_BQ) (Or.inl (bet_trivial h3 h4 B Q)) ⟨hAQ, hTQ, Or.inr (bs hAT)⟩
      have nT_BQ : ¬ G.Col B Q T := by obtain ⟨D, -, t2⟩ := osAT; exact t2.1
      have osAN : G.OS B Q A N :=
        os_trans h1 h2 h3 h4 h5 h6 h7 h8 osAT (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nT_BQ)
          (Or.inr (Or.inl (bet_trivial h3 h4 Q B))) oT)
      have ts1 : G.TS B Q Z N :=
        ⟨disj Z hZ', fun k => lineBQ k, B, Or.inr (Or.inl (bet_trivial h3 h4 Q B)), hb⟩
      obtain ⟨-, -, R, hR, hZRA⟩ :=
        ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 ts1) (os_symm osAN))
      exact disj R (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM hZ' cAM_A hZRA) hR
    · -- Z on the ray bn: then it is on the ray am, which bn does not meet
      have osNZ : G.OS A B N Z := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nN) cAB_B (out_symm oZ)
      have nZ : ¬ G.Col A B Z := by obtain ⟨D, -, t2⟩ := osNZ; exact t2.1
      have hZA : Z ≠ A := by intro e; rw [e] at nZ; exact nZ cAB_A
      rcases bet_or_out h3 h4 h6 h7 hZA (Ne.symm hAM) (col_rot (col_rot hZ')) with hb | ho
      · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nZ, nM, A, cAB_A, hb⟩ (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osNZ) osNM)
      · exact nomeet ⟨Z, Or.inr oZ, Or.inr ho⟩
  · -- Q inside the angle abn: then bQ would meet am
    have hno : ¬ G.Out B Q N := fun o => lineBQ (col_of_out h3 h4 h6 h7 o)
    obtain ⟨X, rB, rA⟩ := meets Q i hno
    exact disj X (colray rA) (colray rB)

/-- **Bolyai §2, second case**: if bn ∥ am and c lies on the line bn behind b, then cn ∥ am.
Bolyai: "si vero c in bp~ fuerit; sit bq|||cd: cadit bq~ in abn (§1), secatque am~, adeoque et
cd~ secat am~". For a ray cPp inside acn: draw bq ∥ cPp (`bolyai_par_exists`). If bq were not
inside abn, it would meet cPp (the ray cPp crosses ab at G). So bq meets am at some Y. The line
cG separates a from b; the crossing of cG with aY (or bY) is on m's side of ab, hence on the ray
cPp; it cannot be on bY ⊂ bq, so cPp meets aY.  Footprint: A1–A9 and A11. -/
theorem bolyai_2b (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B C M N : P}
    (h : G.BolyaiPar B N A M) (hb : G.Bet C B N) (hCB : C ≠ B) : G.BolyaiPar C N A M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O Pp Z : P}, G.OnRay O Pp Z → G.Col O Pp Z := fun {O Pp Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Pp O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨nN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nAM : ¬ G.Col A M B := h.1
  have hNB : N ≠ B := h.2.1
  have hAB : A ≠ B := by
    intro e; rw [e] at nAM; exact nAM (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nAM (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAB_B : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cBN_C : G.Col B N C := Or.inr (Or.inr hb)
  have cBN_B : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
  have hNC : N ≠ C := by intro e; rw [e] at hb; exact hCB (h6 C B hb)
  have lineBN : ∀ X, G.Col C N X → G.Col B N X := fun X k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNC) (Or.inr (Or.inl (bs hb))) (Or.inl (bet_trivial h3 h4 C N)) k
  have nA_BN : ¬ G.Col B N A := fun k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k cAM_A
  have nABC : ¬ G.Col A B C := fun k =>
    nA_BN (col_swap h3 h4 h6 h7 (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCB) (col_rot k)
      (Or.inr (Or.inr (bs hb))) (Or.inr (Or.inl (bet_trivial h3 h4 C B))))))
  have oCBN : G.Out C B N := ⟨Ne.symm hCB, hNC, Or.inl hb⟩
  refine ⟨bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h cBN_C, hNC, ?_, ?_⟩
  · rintro ⟨X, rC, rA⟩
    exact bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h (lineBN X (colray rC)) (colray rA)
  intro Pp hin hno
  have hPC : Pp ≠ C := hin.2.2.1
  have nCAN : ¬ G.Col C A N := fun k => nA_BN (lineBN A (col_rot (col_swap h3 h4 h6 h7 k)))
  obtain ⟨-, -, -, Gp, hAGB, hG⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nCAN hin (out_symm oCBN)
  rcases hG with eG | oG
  · rw [eG] at hAGB; exact (nABC (Or.inr (Or.inl (bs hAGB)))).elim
  by_cases hGA : Gp = A
  · rw [hGA] at oG; exact ⟨A, Or.inr oG, Or.inl rfl⟩
  have hGB : Gp ≠ B := by
    intro e; rw [e] at oG; exact hno (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oG) oCBN)
  have hGC : Gp ≠ C := oG.1
  have nB_CP : ¬ G.Col C Pp B := fun k =>
    nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hGB (Or.inr (Or.inr hAGB)) (Or.inl (bet_trivial h3 h4 Gp B))
      (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hPC) (Or.inr (Or.inl (bet_trivial h3 h4 Pp C)))
        (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oG))) k)))
  -- Bolyai's bq ∥ cPp
  obtain ⟨Q, hQ⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nB_CP
  have hQB : Q ≠ B := hQ.2.1
  have hcontra : ∀ X, G.OnRay B Q X → G.OnRay C Pp X → False := fun X r1 r2 =>
    hQ.2.2.1 ⟨X, r1, r2⟩
  have onCP : ∀ {H : P}, G.Bet C H Gp → G.OnRay C Pp H := fun {H} hCHG => by
    by_cases hHC : H = C
    · exact Or.inl hHC
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hHC, hGC, Or.inl hCHG⟩ oG)
  have oBAG : G.Out B A Gp := ⟨hAB, hGB, Or.inr (bs hAGB)⟩
  have osQP : G.OS B N Q Pp :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNB) cBN_C cBN_B hCB (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hQ).2
  have os : G.OS B N A Q :=
    os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nA_BN) cBN_B oBAG) cBN_C oG) (os_symm osQP)
  have nQ_BN : ¬ G.Col B N Q := by obtain ⟨D, -, t2⟩ := os; exact t2.1
  -- bq lies inside abn: the other two positions make bq meet cPp
  have bqA : G.Out B A Q → False := fun o =>
    hcontra Gp (Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oBAG) o)) (Or.inr oG)
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nA_BN nQ_BN os with o | ⟨-, -, -, T, hNTQ, hT⟩ | iQ
  · exact (bqA o).elim
  · exfalso
    rcases hT with eT | oT
    · rw [eT] at hNTQ; exact nQ_BN (Or.inr (Or.inr (bs hNTQ)))
    obtain ⟨Z, hBZQ, hTZC⟩ := h7 C Q N B T hb (bs hNTQ)
    have nCBT : ¬ G.Col B C T := fun k =>
      nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oT.1) (col_of_out h3 h4 h6 h7 oT)
        (Or.inr (Or.inl (bet_trivial h3 h4 T B))) (col_rot (col_swap h3 h4 h6 h7 k)))
    have hZB : Z ≠ B := by
      intro e; rw [e] at hTZC; exact nCBT (Or.inr (Or.inr hTZC))
    obtain ⟨-, -, -, H, hCHG, hH⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nCBT
      ⟨hCB, oT.1, hQB, Z, bs hTZC, Or.inr ⟨hZB, hQB, Or.inl hBZQ⟩⟩
      (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oT oBAG)
    rcases hH with eH | oH
    · rw [eH] at hCHG
      exact nB_CP (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGC) (Or.inr (Or.inl (bet_trivial h3 h4 Gp C)))
        (col_of_out h3 h4 h6 h7 oG) (Or.inr (Or.inl (bs hCHG))))
    · exact hcontra H (Or.inr oH) (onCP hCHG)
  · -- bq inside abn: it meets am at Y
    have hnoQ : ¬ G.Out B Q N := fun o => nQ_BN (col_of_out h3 h4 h6 h7 (out_symm o))
    obtain ⟨Y, rBY, rAY⟩ := h.2.2.2 Q (inangle_symm h3 h4 h6 h7 iQ) hnoQ
    rcases rBY with eY | oY
    · rw [eY] at rAY; exact (nAM (colray rAY)).elim
    rcases rAY with eYA | oAY
    · rw [eYA] at oY; exact (bqA oY).elim
    -- the line cG separates a from b; m's side of ab meets it only on the ray cPp
    have tsCM : G.TS A B C M :=
      ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 ⟨nABC, nN, B, cAB_B, hb⟩) osNM)
    have cG : G.Col A B Gp := Or.inr (Or.inl (bs hAGB))
    have side : ∀ X, G.Col C Gp X → G.OS A B X M → G.Out C X Pp := fun X hX osX => by
      have nX : ¬ G.Col A B X := by obtain ⟨D, t1, -⟩ := osX; exact t1.1
      have hXC : X ≠ C := by
        intro e; rw [e] at osX; exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 tsCM osX
      have hXG : X ≠ Gp := by intro e; rw [e] at nX; exact nX cG
      rcases bet_or_out h3 h4 h6 h7 hXC hGC (col_rot (col_rot hX)) with hb' | ho
      · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 tsCM (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nABC) cG
          ⟨Ne.symm hGC, hXG, Or.inl (bs hb')⟩) osX)).elim
      · exact out_trans h1 h2 h3 h4 h5 h6 h7 h8 ho oG
    have osMY : G.OS A B M Y := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oAY)
    have nA_CG : ¬ G.Col C Gp A := fun k =>
      nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGA) (Or.inr (Or.inl (bet_trivial h3 h4 Gp A))) (Or.inl hAGB)
        (col_swap h3 h4 h6 h7 (col_rot k)))
    have nB_CG : ¬ G.Col C Gp B := fun k =>
      nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hGB (Or.inr (Or.inr hAGB)) (Or.inl (bet_trivial h3 h4 Gp B)) (col_rot k))
    have tsAB : G.TS C Gp A B := ⟨nA_CG, nB_CG, Gp, Or.inl (bet_trivial h3 h4 C Gp), hAGB⟩
    by_cases cY : G.Col C Gp Y
    · exact ⟨Y, Or.inr (side Y cY (os_symm osMY)), Or.inr oAY⟩
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nA_CG cY with tsAY | osAY
    · obtain ⟨-, -, X, hX, hAXY⟩ := tsAY
      have hXA : X ≠ A := by intro e; rw [e] at hX; exact nA_CG hX
      have oAX : G.Out A X M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, oAY.1, Or.inl hAXY⟩ oAY
      exact ⟨X, Or.inr (side X hX (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oAX)))),
        Or.inr oAX⟩
    · exfalso
      obtain ⟨-, -, X, hX, hBXY⟩ :=
        ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tsAB osAY)
      have hXB : X ≠ B := by intro e; rw [e] at hX; exact nB_CG hX
      have oBXY : G.Out B X Y := ⟨hXB, oY.1, Or.inl hBXY⟩
      exact hcontra X (Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oBXY oY))
        (Or.inr (side X hX (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 osMY cAB_B (out_symm oBXY)))))

/-! ### Toward §4: supplements and vertical angles -/

/-- The angle ABC is the angle CBA, read the other way round (SST `conga_pseudo_refl`).
Footprint: A1–A8. -/
theorem conga_pseudo_refl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (hA : A ≠ B) (hC : C ≠ B) :
    G.CongA A B C C B A := by
  obtain ⟨C0, oC, eC⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hC (Ne.symm hA)
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hA) oC oC (out_refl h3 h4 hA)
    (cong_symm h1 h2 eC) eC (h1 A C0)

/-- **Satz 11.13**: supplements of equal angles are equal. Proof: cut off equal arms, reflect
them through the vertices, and the five-segment axiom carries the third side over.
Footprint: A1–A8. -/
theorem conga_supp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F A' D' : P} (h : G.CongA A B C D E F)
    (hA : G.Bet A B A') (hA'B : A' ≠ B) (hD : G.Bet D E D') (hD'E : D' ≠ E) :
    G.CongA A' B C D' E F := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨hAB, hCB, hDE, hFE, k⟩ := h
  obtain ⟨D0, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hDE (Ne.symm hAB)
  obtain ⟨F0, oF, eF⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hFE (Ne.symm hCB)
  have e3 : G.Cong A C D0 F0 :=
    k A C D0 F0 (out_refl h3 h4 hAB) (out_refl h3 h4 hCB) oD oF
      (cong_symm h1 h2 eD) (cong_symm h1 h2 eF)
  obtain ⟨A1, mA⟩ := reflect_exists h1 h2 h4 B A
  obtain ⟨D1, mD⟩ := reflect_exists h1 h2 h4 E D0
  have hD0E : D0 ≠ E := oD.1
  have hA1B : A1 ≠ B := by
    intro e; rw [e] at mA; exact hAB (h3 A B B mA.2)
  have hD1E : D1 ≠ E := by
    intro e; rw [e] at mD; exact hD0E (h3 D0 E E mD.2)
  have eAB : G.Cong A B D0 E := cong_comm h1 h2 (cong_symm h1 h2 eD)
  have eBA1 : G.Cong B A1 E D1 :=
    cong_trans h1 h2 (cong_symm h1 h2 mA.2) (cong_trans h1 h2 eAB mD.2)
  have e4 : G.Cong A1 C D1 F0 :=
    h5 A B A1 C D0 E D1 F0 hAB mA.1 mD.1 eAB eBA1 e3 (cong_symm h1 h2 eF)
  have oA1 : G.Out B A1 A' := out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hA1B hA'B hAB (bs mA.1) (bs hA)
  have oD1 : G.Out E D1 D' :=
    out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hD1E hD'E hDE (bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oD mD.1)) (bs hD)
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 oA1 (out_refl h3 h4 hCB) oD1 oF eBA1 (cong_symm h1 h2 eF) e4

/-- **Satz 11.14**: vertical angles are equal.  Footprint: A1–A8. -/
theorem l11_14 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' C' : P} (hA : G.Bet A B A') (hC : G.Bet C B C')
    (hAB : A ≠ B) (hCB : C ≠ B) (hA'B : A' ≠ B) (hC'B : C' ≠ B) :
    G.CongA A B C A' B C' :=
  conga_trans h1 h2 h3 h4 h5 h6 h7 h8
    (conga_comm h1 h2 (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hC'B hAB) (bet_symm h3 h4 h6 h7 hC)
      hCB hA hA'B))
    (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hC'B hA'B)

/-! ### Comparing angles -/

/-- Definition 11.27: the angle ABC is at most DEF if it is congruent to DEPp for some Pp in the
angle DEF. -/
abbrev LeA (G : Tarski P) (A B C D E F : P) : Prop :=
  ∃ Pp, G.InAngle Pp D E F ∧ G.CongA A B C D E Pp

/-- The angle ABC is smaller than DEF: it is congruent to DEPp for some Pp inside DEF that is not
on the arm EF. (Equivalent to SST's `LtA` = `LeA` and not `CongA`, by uniqueness of angle
copying; this form is the one used below.) -/
abbrev LtA (G : Tarski P) (A B C D E F : P) : Prop :=
  ∃ Pp, G.InAngle Pp D E F ∧ ¬ G.Out E Pp F ∧ G.CongA A B C D E Pp

/-- **Pons asinorum** (Euclid I.5): the base angles of an isosceles triangle are equal.
Footprint: A1–A8. -/
theorem conga_isosceles (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (e : G.Cong B A B C) (hAB : A ≠ B) (hCB : C ≠ B)
    (hAC : A ≠ C) : G.CongA B A C B C A :=
  l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hAB)) (out_refl h3 h4 (Ne.symm hAC))
    (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 hAC) (cong_comm h1 h2 e) (h1 A C)
    (cong_symm h1 h2 e)

/-- An angle equal to a straight angle is straight.  Footprint: A1–A8. -/
theorem conga_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (h : G.CongA A B C D E F) (hb : G.Bet A B C) :
    G.Bet D E F := by
  obtain ⟨hAB, hCB, hDE, hFE, k⟩ := h
  obtain ⟨D0, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hDE (Ne.symm hAB)
  obtain ⟨F0, oF, eF⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hFE (Ne.symm hCB)
  have e3 : G.Cong A C D0 F0 :=
    k A C D0 F0 (out_refl h3 h4 hAB) (out_refl h3 h4 hCB) oD oF
      (cong_symm h1 h2 eD) (cong_symm h1 h2 eF)
  have b0 : G.Bet D0 E F0 := bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hb
    ⟨cong_comm h1 h2 (cong_symm h1 h2 eD), e3, cong_symm h1 h2 eF⟩
  exact bet_symm h3 h4 h6 h7
    (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oF (bet_symm h3 h4 h6 h7 (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oD b0)))

/-- Nested interiors: a ray inside an angle that lies inside ABC lies inside ABC.
Footprint: A1–A8. -/
theorem inangle_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C Pp Q : P} (nP : ¬ G.Col B A Pp)
    (hP : G.InAngle Pp A B C) (hQ : G.InAngle Q A B Pp) : G.InAngle Q A B C := by
  obtain ⟨hAB, hCB, -, X, hAXC, hX⟩ := hP
  rcases hX with eX | oX
  · rw [eX] at hAXC; exact ⟨hAB, hCB, hQ.2.2.1, B, hAXC, Or.inl rfl⟩
  · obtain ⟨-, -, hQB, Y, hAYX, hY⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nP hQ (out_symm oX)
    exact ⟨hAB, hCB, hQB, Y, bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAYX hAXC, hY⟩

/-- A ray strictly inside an angle cuts off a smaller angle.  Footprint: A1–A8. -/
theorem lta_of_inangle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {D E F Pp : P} (h : G.InAngle Pp D E F) (hno : ¬ G.Out E Pp F) :
    G.LtA D E Pp D E F :=
  ⟨Pp, h, hno, conga_refl h1 h2 h3 h4 h5 h6 h7 h8 h.1 h.2.2.1⟩

/-- `LtA` respects equal angles on the left.  Footprint: A1–A8. -/
theorem lta_conga_left (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C A' B' C' D E F : P} (h : G.CongA A B C A' B' C')
    (hl : G.LtA A' B' C' D E F) : G.LtA A B C D E F := by
  obtain ⟨Pp, hin, hno, hc⟩ := hl
  exact ⟨Pp, hin, hno, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 h hc⟩

/-- An angle equal to a zero angle is a zero angle.  Footprint: A1–A8. -/
theorem conga_out_zero (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (h : G.CongA A B C D E F) (o : G.Out E D F) :
    G.Out B A C := by
  obtain ⟨hAB, hCB, hDE, -, k⟩ := h
  obtain ⟨C0, oC, eC⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hCB (Ne.symm hAB)
  obtain ⟨D0, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hDE (Ne.symm hAB)
  have e : G.Cong A C0 D0 D0 :=
    k A C0 D0 D0 (out_refl h3 h4 hAB) oC oD (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oD o) (cong_symm h1 h2 eD)
      (cong_trans h1 h2 eC (cong_symm h1 h2 eD))
  have eA : A = C0 := h3 A C0 D0 e
  rw [← eA] at oC
  exact oC

/-- **Satz 11.30** (strict form): a smaller angle stays smaller when the larger angle is
replaced by an equal one. Proof: transport the crossing point of the inner ray along the
congruent triangle (4.14, 4.16, 11.3).  Footprint: A1–A8. -/
theorem lta_conga_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F D' E' F' : P} (nDEF : ¬ G.Col E D F)
    (hl : G.LtA A B C D E F) (h : G.CongA D E F D' E' F') : G.LtA A B C D' E' F' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨Pp, ⟨hDE, hFE, -, X, hDXF, hX⟩, hno, hc⟩ := hl
  rcases hX with eX | oX
  · rw [eX] at hDXF; exact (nDEF (Or.inr (Or.inr (bs hDXF)))).elim
  have hAB : A ≠ B := hc.1
  have hCB : C ≠ B := hc.2.1
  have hDF : D ≠ F := by
    intro e; rw [e] at nDEF; exact nDEF (Or.inl (bet_trivial h3 h4 E F))
  obtain ⟨-, -, hD'E', hF'E', k⟩ := h
  obtain ⟨D0, oD0, eD0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hD'E' (Ne.symm hDE)
  obtain ⟨F0, oF0, eF0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF'E' (Ne.symm hFE)
  have eDF : G.Cong D F D0 F0 :=
    k D F D0 F0 (out_refl h3 h4 hDE) (out_refl h3 h4 hFE) oD0 oF0
      (cong_symm h1 h2 eD0) (cong_symm h1 h2 eF0)
  have cDFX : G.Col D F X := Or.inr (Or.inl (bs hDXF))
  obtain ⟨X', hc3⟩ := l4_14 h1 h2 h3 h4 h5 h6 h7 h8 cDFX eDF
  have eEX : G.Cong E X E' X' := cong_comm h1 h2 (l4_16 h1 h2 h3 h4 h5 h6 h7 h8 cDFX hc3
    (cong_comm h1 h2 (cong_symm h1 h2 eD0)) (cong_comm h1 h2 (cong_symm h1 h2 eF0)) hDF)
  obtain ⟨-, eDX, eFX⟩ := hc3
  have bX' : G.Bet D0 X' F0 := bet_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hDXF ⟨eDX, eDF, cong_comm h1 h2 eFX⟩
  have hXE : X ≠ E := oX.1
  have hX'E' : X' ≠ E' := by
    intro e; rw [e] at eEX; exact hXE (h3 E X E' eEX).symm
  have hD0E' : D0 ≠ E' := oD0.1
  have hF0E' : F0 ≠ E' := oF0.1
  have c1 : G.CongA D E X D0 E' X' :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hDE) (out_refl h3 h4 hXE) (out_refl h3 h4 hD0E')
      (out_refl h3 h4 hX'E') (cong_symm h1 h2 eD0) eEX eDX
  have hc' : G.CongA A B C D' E' X' :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 hc (out_refl h3 h4 hAB) (out_refl h3 h4 hCB)
      (out_refl h3 h4 hDE) oX) c1) (out_refl h3 h4 hAB) (out_refl h3 h4 hCB) (out_symm oD0)
      (out_refl h3 h4 hX'E')
  have nE'D0F0 : ¬ G.Col E' D0 F0 := fun k' =>
    nDEF (col_of_cong3 h1 h2 h3 h4 h5 h6 h7 h8 k' ⟨eD0, eF0, cong_symm h1 h2 eDF⟩)
  have nE'D'F0 : ¬ G.Col E' D' F0 := fun k' =>
    nE'D0F0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hD'E') (Or.inr (Or.inl (bet_trivial h3 h4 D' E')))
      (col_of_out h3 h4 h6 h7 (out_symm oD0)) k')
  have hin : G.InAngle X' D' E' F' :=
    inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nE'D'F0
      (inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nE'D0F0 ⟨hD0E', hF0E', hX'E', X', bX', Or.inr (out_refl h3 h4 hX'E')⟩ oD0)
      oF0
  refine ⟨X', hin, ?_, hc'⟩
  intro o
  have cX'F0 : G.Col E' X' F0 := col_of_out h3 h4 h6 h7 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o (out_symm oF0))
  by_cases hXF : X' = F0
  · rw [hXF] at eDX
    have eXF : X = F := between_cong h1 h2 h3 h4 h5 h6 h7 hDXF (cong_trans h1 h2 eDX (cong_symm h1 h2 eDF))
    rw [eXF] at oX
    exact hno (out_symm oX)
  · exact nE'D0F0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXF (col_rot cX'F0) (Or.inr (Or.inr bX'))
      (Or.inl (bet_trivial h3 h4 X' F0)))

/-- If Pp is inside the angle DEF (off the line DE), then F is inside the supplementary angle
D'EPp: inner Pasch (A7) in the triangle D'DF.  Footprint: A1–A8. -/
theorem inangle_supp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {D E F Pp D' : P} (nP : ¬ G.Col E D Pp) (h : G.InAngle Pp D E F)
    (hb : G.Bet D E D') (hD'E : D' ≠ E) : G.InAngle F D' E Pp := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨hDE, hFE, hPE, X, hDXF, hX⟩ := h
  rcases hX with eX | oX
  · rw [eX] at hDXF
    exact ⟨hD'E, hPE, hFE, D', bet_trivial_left h3 h4 h6 h7 D' Pp,
      Or.inr (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hD'E hFE hDE (bs hb) (bs hDXF))⟩
  have nX : ¬ G.Col E D X :=
    not_col_of_out h1 h2 h3 h4 h5 h6 h7 h8 nP (Or.inr (Or.inl (bet_trivial h3 h4 D E))) (out_symm oX)
  have nD'X : ¬ G.Col E D' X := fun k =>
    nX (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hD'E) (Or.inr (Or.inl (bet_trivial h3 h4 D' E))) (Or.inr (Or.inr hb)) k)
  obtain ⟨Z, hXZD', hEZF⟩ := h7 F D' D X E (bs hDXF) (bs hb)
  have hZE : Z ≠ E := by
    intro e; rw [e] at hXZD'; exact nD'X (Or.inr (Or.inr hXZD'))
  exact inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nD'X
    ⟨hD'E, oX.1, hFE, Z, bs hXZD', Or.inr ⟨hZE, hFE, Or.inl hEZF⟩⟩ oX

/-- **Supplements reverse comparisons** (SST 11.36, strict form): if ABC < DEF (ABC proper),
then the supplement of DEF is smaller than the supplement of ABC.  Footprint: A1–A8. -/
theorem lta_supp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F A' D' : P} (nABC : ¬ G.Col B A C)
    (hl : G.LtA A B C D E F) (hA : G.Bet A B A') (hA'B : A' ≠ B) (hD : G.Bet D E D')
    (hD'E : D' ≠ E) : G.LtA D' E F A' B C := by
  obtain ⟨Pp, hin, hno, hc⟩ := hl
  have hDE : D ≠ E := hin.1
  have nP : ¬ G.Col E D Pp := by
    intro k
    rcases bet_or_out h3 h4 h6 h7 hDE hin.2.2.1 (col_swap h3 h4 h6 h7 k) with hb | ho
    · exact nABC (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 (conga_bet h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 hc) hb))))
    · exact nABC (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 hc ho))
  have nD'P : ¬ G.Col E D' Pp := fun k =>
    nP (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hD'E) (Or.inr (Or.inl (bet_trivial h3 h4 D' E))) (Or.inr (Or.inr hD)) k)
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nD'P
    (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_supp h1 h2 h3 h4 h5 h6 h7 h8 nP hin hD hD'E) (fun o => hno (out_symm o)))
    (conga_symm h1 h2 (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 hc hA hA'B hD hD'E))

/-- Two rays inside each other's angles (with the common arm HG') coincide.
Footprint: A1–A8. -/
theorem inangle_antisym (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {G' H I Q : P} (nI : ¬ G.Col H G' I)
    (hQ : G.InAngle Q G' H I) (hI : G.InAngle I G' H Q) : G.Out H Q I := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨-, hIH, hQH, X, hGXI, hX⟩ := hQ
  rcases hX with eX | oX
  · rw [eX] at hGXI; exact (nI (Or.inr (Or.inr (bs hGXI)))).elim
  obtain ⟨-, -, -, Y, hGYQ, hY⟩ := hI
  have cHQX : G.Col H Q X := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oX))
  have cHQH : G.Col H Q H := Or.inr (Or.inl (bet_trivial h3 h4 Q H))
  have cHQQ : G.Col H Q Q := Or.inl (bet_trivial h3 h4 H Q)
  by_cases cQ : G.Col H Q I
  · rcases bet_or_out h3 h4 h6 h7 hQH hIH (col_swap h3 h4 h6 h7 cQ) with hb | ho
    · have hXHI : G.Bet X H I := bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oX) hb
      have hXI : X ≠ I := by intro e; rw [e] at hXHI; exact hIH (h6 I H hXHI)
      exact (nI (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXI (Or.inr (Or.inr hGXI))
        (Or.inr (Or.inl (bs hXHI))) (Or.inl (bet_trivial h3 h4 X I))))).elim
    · exact ho
  have nG : ¬ G.Col H Q G' := by
    intro k
    by_cases hXG : X = G'
    · rw [hXG] at oX
      rcases hY with eY | oY
      · rw [eY] at hGYQ; exact not_bet_of_out h3 h4 h6 h7 oX hGYQ
      · have cY : G.Col H Q Y := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQH) k cHQQ hGYQ
        exact cQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oY.1) (Or.inr (Or.inl (bet_trivial h3 h4 Y H)))
          (col_rot (col_swap h3 h4 h6 h7 cY)) (col_of_out h3 h4 h6 h7 oY))
    · exact cQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXG (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQH) cHQX k cHQH) (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQH) cHQX k cHQQ)
        (Or.inr (Or.inr (bs hGXI))))
  have ts : G.TS H Q G' I := ⟨nG, cQ, X, cHQX, hGXI⟩
  rcases hY with eY | oY
  · rw [eY] at hGYQ; exact (nG (Or.inr (Or.inr hGYQ))).elim
  by_cases hYQ : Y = Q
  · rw [hYQ] at oY; exact oY
  have hGQ : G' ≠ Q := by intro e; rw [e] at nG; exact nG cHQQ
  have osGY : G.OS H Q G' Y := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nG) cHQQ ⟨hGQ, hYQ, Or.inr (bs hGYQ)⟩
  have nY : ¬ G.Col H Q Y := by obtain ⟨D, -, t2⟩ := osGY; exact t2.1
  exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ts (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osGY (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nY) cHQH oY))).elim

/-- **Transitivity of `LtA`** (for proper angles).  Footprint: A1–A8. -/
theorem lta_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F G' H I : P} (nDEF : ¬ G.Col E D F)
    (nGHI : ¬ G.Col H G' I) (l1 : G.LtA A B C D E F) (l2 : G.LtA D E F G' H I) :
    G.LtA A B C G' H I := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨Q, hQin, hQno, hcQ⟩ := l2
  have nQ : ¬ G.Col H G' Q := by
    intro k
    rcases bet_or_out h3 h4 h6 h7 hQin.1 hQin.2.2.1 (col_swap h3 h4 h6 h7 k) with hb | ho
    · exact nDEF (Or.inr (Or.inr (bs (conga_bet h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 hcQ) hb))))
    · exact nDEF (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 hcQ ho))
  obtain ⟨Pp, hPin, -, hcP⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDEF l1 hcQ
  refine ⟨Pp, inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nQ hQin hPin, ?_, hcP⟩
  intro o
  obtain ⟨hGH, hQH, -, X, hGXQ, hX⟩ := hPin
  rcases hX with eX | oX
  · rw [eX] at hGXQ; exact nQ (Or.inr (Or.inr (bs hGXQ)))
  · exact hQno (inangle_antisym h1 h2 h3 h4 h5 h6 h7 h8 nGHI hQin
      ⟨hGH, hQH, o.2.1, X, hGXQ, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX o)⟩)

/-- Order of rays: if C is on the segment AD and D is strictly inside the angle ABK, then D is
inside the angle CBK (the rays go BA, BC, BD, BK).  Footprint: A1–A8. -/
theorem inangle_between (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D K : P} (nD : ¬ G.Col B A D) (nK : ¬ G.Col B A K)
    (hACD : G.Bet A C D) (hD : G.InAngle D A B K) (hDK : ¬ G.Out B D K) :
    G.InAngle D C B K := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨-, hKB, hDB, X, hAXK, hX⟩ := hD
  rcases hX with eX | oX
  · rw [eX] at hAXK; exact (nK (Or.inr (Or.inr (bs hAXK)))).elim
  have hXA : X ≠ A := by intro e; rw [e] at oX; exact nD (col_of_out h3 h4 h6 h7 oX)
  have hXK : X ≠ K := by intro e; rw [e] at oX; exact hDK (out_symm oX)
  have nABX : ¬ G.Col A B X := fun k =>
    nK (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (Or.inr (Or.inl (bet_trivial h3 h4 X A)))
      (col_rot (col_swap h3 h4 h6 h7 k)) (Or.inl hAXK)))
  obtain ⟨W, hAWX, oW⟩ := cross_segment h1 h2 h3 h4 h5 h6 h7 h8 nABX hACD (out_symm oX)
  have hAWK : G.Bet A W K := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAWX hAXK
  have hWK : W ≠ K := by
    intro e; rw [e] at hAWX; exact hXK (bet_antisymm h6 h7 (bs hAWX) (bs hAXK))
  have nW : ¬ G.Col B W K := fun k =>
    nK (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hWK (Or.inr (Or.inr hAWK)) (col_rot k)
      (Or.inl (bet_trivial h3 h4 W K))))
  exact inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nW
    ⟨oW.1, hKB, hDB, X, bet_trans_right h3 h4 h6 h7 hAWX hAXK, Or.inr oX⟩ oW

/-- **Bolyai §4, first step** ("Nam datur per (§1.) bdm > nam"): for b off the line am and any
proper angle nam, there is d on am (and e beyond d) with nam < bde. Bolyai's proof: take the
parallel bK ∥ am and copy the supplement γ of nam onto bK towards a; its ray meets am at c (or
γ ≥ abK, and c := a); put d on am beyond c with cd ≡ cb. Then adb ≡ cbd < cbK ≤ γ (isosceles
triangle, d inside cbK), and taking supplements, nam < bde.  Footprint: A1–A9 and A11. -/
theorem bolyai_4_step (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N : P} (nB : ¬ G.Col A M B)
    (nN : ¬ G.Col A M N) :
    ∃ D E, G.Out A D M ∧ G.Bet A D E ∧ E ≠ D ∧ G.LtA N A M B D E := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hNA : N ≠ A := by intro e; rw [e] at nN; exact nN (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  -- points of the line am other than a are off the line ab
  have offAB : ∀ X, X ≠ A → G.Col A M X → ¬ G.Col B A X := fun X hXA cX k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (Or.inr (Or.inl (bet_trivial h3 h4 X A)))
      (col_rot (col_swap h3 h4 h6 h7 cX)) (col_rot k))
  -- γ: the supplement of nam
  obtain ⟨Mm, mM⟩ := reflect_exists h1 h2 h4 A M
  have hMmA : Mm ≠ A := by
    intro e; rw [e] at mM; exact hAM (h3 M A A mM.2).symm
  have nγ : ¬ G.Col A Mm N := fun k =>
    nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hMmA) (Or.inr (Or.inl (bet_trivial h3 h4 Mm A))) (Or.inr (Or.inr mM.1)) k)
  -- Bolyai's parallel bK
  obtain ⟨K, hK⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nB
  obtain ⟨nK, osKM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hK
  have hKB : K ≠ B := hK.2.1
  have nBKA : ¬ G.Col B K A := fun k => nK (col_rot (col_rot k))
  obtain ⟨F0, cF0, osF0⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nγ hKB nBKA
  have nF0 : ¬ G.Col B K F0 := by obtain ⟨D, t1, -⟩ := osF0; exact t1.1
  -- the point c on am, with cbK ≤ γ
  obtain ⟨C, hC, hCB, rel⟩ : ∃ C, (C = A ∨ G.Out A C M) ∧ C ≠ B ∧
      (G.CongA K B C Mm A N ∨ G.LtA K B C Mm A N) := by
    by_cases oA : G.Out B A F0
    · exact ⟨A, Or.inl rfl, hAB, Or.inl (conga_symm h1 h2 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 cF0
        (out_refl h3 h4 hMmA) (out_refl h3 h4 hNA) (out_refl h3 h4 hKB) oA))⟩
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nBKA nF0 (os_symm osF0) with o | i | i
    · exact (oA o).elim
    · exact ⟨A, Or.inl rfl, hAB, Or.inr (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nF0
        (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 i oA) (conga_symm h1 h2 cF0))⟩
    · have hno : ¬ G.Out B F0 K := fun o => nF0 (col_rot (col_swap h3 h4 h6 h7
        (col_of_out h3 h4 h6 h7 o)))
      obtain ⟨X, rB, rA⟩ := hK.2.2.2 F0 (inangle_symm h3 h4 h6 h7 i) hno
      rcases rB with eX | oX
      · rw [eX] at rA
        rcases rA with e | o
        · exact (hAB e.symm).elim
        · exact (nM (col_of_out h3 h4 h6 h7 o)).elim
      refine ⟨X, ?_, oX.1, Or.inl (conga_symm h1 h2 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 cF0
        (out_refl h3 h4 hMmA) (out_refl h3 h4 hNA) (out_refl h3 h4 hKB) oX))⟩
      rcases rA with e | o
      · exact Or.inl e
      · exact Or.inr o
  have cC : G.Col A M C := by
    rcases hC with e | o
    · rw [e]; exact cAM_A
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  -- d on am beyond c with cd ≡ cb
  obtain ⟨D, oD, hACD, hDC, eCD⟩ : ∃ D, G.Out A D M ∧ G.Bet A C D ∧ D ≠ C ∧ G.Cong C D C B := by
    rcases hC with e | o
    · rw [e]
      obtain ⟨D, oD, eD⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) hAB
      have hDA : D ≠ A := oD.1
      exact ⟨D, oD, bet_trivial_left h3 h4 h6 h7 A D, hDA, eD⟩
    · obtain ⟨D, hACD, eD⟩ := h4 A C C B
      have hDC : D ≠ C := by intro e; rw [e] at eD; exact hCB (h3 C B C (cong_symm h1 h2 eD))
      have hDA : D ≠ A := by
        intro e; rw [e] at hACD; exact o.1 (h6 A C hACD).symm
      exact ⟨D, out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨o.1, hDA, Or.inl hACD⟩) o, hACD, hDC, eD⟩
  have hDA : D ≠ A := oD.1
  have cD : G.Col A M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD))
  have nD : ¬ G.Col B A D := offAB D hDA cD
  have hDB : D ≠ B := by intro e; rw [e] at nD; exact nD (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
  obtain ⟨E, mE⟩ := reflect_exists h1 h2 h4 D A
  have hED : E ≠ D := by
    intro e; rw [e] at mE; exact hDA (h3 A D D mE.2).symm
  refine ⟨D, E, oD, mE.1, hED, ?_⟩
  -- d is strictly inside the angle abK
  have osDK : G.OS B A D K :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inl (bet_trivial h3 h4 B A))
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB
      (os_symm (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osKM (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oD))))
  have nKBA : ¬ G.Col B A K := fun k => nK (col_swap h3 h4 h6 h7 k)
  have hDK : ¬ G.Out B D K := fun o => hK.2.2.1 ⟨D, Or.inr o, Or.inr oD⟩
  have inD : G.InAngle D A B K := by
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nD nKBA osDK with o | i | ⟨-, -, -, X, hAXD, hX⟩
    · exact (hDK o).elim
    · exact i
    · exfalso
      rcases hX with eX | oX
      · rw [eX] at hAXD; exact nD (Or.inr (Or.inr (bs hAXD)))
      · apply hK.2.2.1
        refine ⟨X, Or.inr oX, ?_⟩
        by_cases hXA : X = A
        · exact Or.inl hXA
        · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hDA, Or.inl hAXD⟩ oD)
  have lt1 : G.LtA C B D C B K :=
    lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_between h1 h2 h3 h4 h5 h6 h7 h8 nD nKBA hACD inD hDK) hDK
  -- adb ≡ cdb ≡ cbd
  have hCD : C ≠ D := Ne.symm hDC
  have oDAC : G.Out D A C := ⟨Ne.symm hDA, hCD, Or.inr (bs hACD)⟩
  have cADB : G.CongA A D B C B D :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hCD (Ne.symm hDB)) oDAC (out_refl h3 h4 (Ne.symm hDB))
      (out_refl h3 h4 hCD) (out_refl h3 h4 (Ne.symm hDB)))
      (conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 eCD hDC (Ne.symm hCB) hDB)
  have nBCK : ¬ G.Col B C K := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 hK (col_rot (col_swap h3 h4 h6 h7 k)) cC
  have lt2 : G.LtA A D B Mm A N := by
    rcases rel with c | l
    · exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBCK (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cADB lt1)
        (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 c) (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNA hMmA))
    · exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nBCK nγ (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cADB lt1)
        (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hCB hKB) l)
  -- supplements: nam < bde
  have nDEB : ¬ G.Col D E B := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hED.symm (Or.inr (Or.inr mE.1))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) (Or.inl (bet_trivial h3 h4 A D)) (Or.inl mE.1)
        (col_of_out h3 h4 h6 h7 oD)) k)
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDEB
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNA (Ne.symm hAM))
      (lta_supp h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nD (col_swap h3 h4 h6 h7 (col_rot k))) lt2 mE.1 hED (bs mM.1) (Ne.symm hAM)))
    (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hED (Ne.symm hDB))

/-- **Angle continuity along a ray** — the one principle §4 needs beyond Tarski's axioms as
formalized here. As X runs from A to D along the ray AM (E beyond D), the angle BXE takes every
value between BAM and BDE: if BAM < UVW < BDE, then BCE ≡ UVW for some C strictly between A
and D. This is Bolyai's sliding of the angle in §4 ("usquequo an~ in dp~ veniat"). It is true in
absolute geometry with Dedekind's axiom A11, but deriving it requires the Legendre-type theory of
thin triangles (their angle defect tends to zero), which is not yet formalized. It is therefore
stated here as an explicit hypothesis, so that §4's footprint names it. -/
abbrev AngleCont (G : Tarski P) : Prop :=
  ∀ A M B D E U V W : P, ¬ G.Col A M B → G.Out A D M → G.Bet A D E → E ≠ D →
    G.LtA B A M U V W → G.LtA U V W B D E →
    ∃ C, G.Bet A C D ∧ C ≠ A ∧ C ≠ D ∧ G.CongA B C E U V W

/-- **Bolyai, Appendix §4** ("Si man > mab; pro quovis puncto b ipsius ab~ datur tale c in am~,
ut sit bcm = nam"): if the angle man exceeds mab, there is c on am with bcm = nam (the arm cm
is represented by a point e of am beyond c). Bolyai's proof: there is d with bdm > nam (§1,
`bolyai_4_step`), and sliding the angle nam along am from a to d it passes through b
(`AngleCont`).  Footprint: A1–A9, A11 and `AngleCont` — the principle is itself a theorem
(`angle_cont`, A1–A9 and A11, proved later from the Saccheri–Legendre theory), so §4 holds
outright and is used so from §13 on. -/
theorem bolyai_4 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hc : G.AngleCont) {A B M N : P}
    (nB : ¬ G.Col A M B) (nN : ¬ G.Col A M N) (hlt : G.LtA M A B M A N) :
    ∃ C E, G.Out A C M ∧ G.Bet A C E ∧ E ≠ C ∧ G.CongA B C E N A M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hNA : N ≠ A := by intro e; rw [e] at nN; exact nN (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  obtain ⟨D, E, oD, hADE, hED, lt2⟩ := bolyai_4_step h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nB nN
  have hlt' : G.LtA B A M N A M :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nN
      (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Ne.symm hAM)) hlt)
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) hNA)
  obtain ⟨C, hACD, hCA, hCD, hcong⟩ := hc A M B D E N A M nB oD hADE hED hlt' lt2
  have hACE : G.Bet A C E := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hACD hADE
  have hEC : E ≠ C := by
    intro e; rw [e] at hADE; exact hCD (bet_antisymm h6 h7 (bs hADE) (bs hACD))
  exact ⟨C, E, out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hCA, oD.1, Or.inl hACD⟩ oD, hACE, hEC, hcong⟩

/-! ### Toward §5: the exterior-angle theorem -/

/-- **Euclid I.16, the exterior-angle theorem**: in a triangle XYZ with YZ extended to W, the
exterior angle XZW exceeds the interior angle XYZ. Euclid's proof: reflect X in the midpoint M
of YZ to X'; then XYZ ≡ X'ZY (point reflection), and X' lies strictly inside the angle YZG (G on
XZ beyond Z), which is vertical to XZW.  Footprint: A1–A8 (no parallel axiom). -/
theorem exterior_angle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {X Y Z W : P} (nX : ¬ G.Col X Y Z) (hW : G.Bet Y Z W)
    (hWZ : W ≠ Z) : G.LtA X Y Z X Z W := by
  have bs : ∀ {A B C : P}, G.Bet A B C → G.Bet C B A := fun h => bet_symm h3 h4 h6 h7 h
  have hXY : X ≠ Y := by
    intro e; rw [e] at nX; exact nX (Or.inr (Or.inr (bet_trivial h3 h4 Z Y)))
  have hYZ : Y ≠ Z := by intro e; rw [e] at nX; exact nX (Or.inl (bet_trivial h3 h4 X Z))
  have hXZ : X ≠ Z := by
    intro e; rw [e] at nX; exact nX (Or.inr (Or.inl (bet_trivial h3 h4 Y Z)))
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 Y Z
  obtain ⟨X', mX⟩ := reflect_exists h1 h2 h4 M X
  obtain ⟨Gp, mG⟩ := reflect_exists h1 h2 h4 Z X
  have hMZ : M ≠ Z := by intro e; rw [e] at mM; exact hYZ (h3 Y Z Z mM.2)
  have hMY : M ≠ Y := by intro e; rw [e] at mM; exact hYZ (eq_of_cong_null h1 h2 h3 mM.2)
  have hGZ : Gp ≠ Z := by intro e; rw [e] at mG; exact hXZ (h3 X Z Z mG.2)
  have hX'Z : X' ≠ Z := by
    intro e; rw [e] at mX
    exact hXY (reflect_unique h1 h2 h3 h5 (midpoint_symm h1 h2 h3 h4 h6 h7 mX)
      (midpoint_symm h1 h2 h3 h4 h6 h7 mM))
  -- X is off the line ZM (= the line YZ)
  have nXZM : ¬ G.Col Z M X := fun k =>
    nX (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hMZ) (Or.inl (bs mM.1))
      (Or.inr (Or.inl (bet_trivial h3 h4 M Z))) k)))
  -- points of the line ZGp (= the line XZ)
  have cZG_X : G.Col Z Gp X := Or.inr (Or.inr mG.1)
  have cZG_Z : G.Col Z Gp Z := Or.inr (Or.inl (bet_trivial h3 h4 Gp Z))
  have nZMG : ¬ G.Col Z M Gp := fun k =>
    nXZM (col_swap h3 h4 h6 h7 (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGZ) cZG_X
      (col_rot (col_swap h3 h4 h6 h7 k)) cZG_Z)))
  have nZYG : ¬ G.Col Z Y Gp := fun k =>
    nX (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGZ) cZG_X (col_rot (col_swap h3 h4 h6 h7 k)) cZG_Z)
  -- XYZ ≡ X'ZY
  have c1 : G.CongA X Y Z X' Z Y :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hXY) ⟨hMY, Ne.symm hYZ, Or.inl mM.1⟩ (out_refl h3 h4 hX'Z)
      ⟨hMZ, hYZ, Or.inl (bs mM.1)⟩ (l7_13 h1 h2 h3 h4 h5 h6 h7 mM mX) (cong_right_comm h1 h2 mM.2)
      (cong_right_comm h1 h2 mX.2)
  -- X' is strictly inside the angle YZGp
  obtain ⟨T, hZTX', hMTG⟩ := h7 Gp X' X Z M (bs mG.1) (bs mX.1)
  have hTZ : T ≠ Z := by
    intro e; rw [e] at hMTG
    exact nZMG (Or.inr (Or.inr (bs hMTG)))
  have oZT : G.Out Z T X' := ⟨hTZ, hX'Z, Or.inl hZTX'⟩
  obtain ⟨-, -, -, R, hYRG, hR⟩ := inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nZMG
    ⟨hMZ, hGZ, hTZ, T, hMTG, Or.inr (out_refl h3 h4 hTZ)⟩ ⟨hMZ, hYZ, Or.inl (bs mM.1)⟩
  have inX' : G.InAngle X' Y Z Gp := by
    refine ⟨hYZ, hGZ, hX'Z, R, hYRG, ?_⟩
    rcases hR with e | o
    · exact Or.inl e
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o oZT)
  have hXX' : X ≠ X' := by
    intro e; rw [← e] at mX
    exact nXZM (by rw [midpoint_self h6 mX]; exact Or.inl (bet_trivial h3 h4 Z X))
  have strict : ¬ G.Out Z X' Gp := by
    intro o
    have cXX'Z : G.Col X X' Z := col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGZ) cZG_X
      (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))) cZG_Z
    exact nXZM (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXX' (Or.inr (Or.inl (bs mX.1))) cXX'Z
      (Or.inr (Or.inl (bet_trivial h3 h4 X' X)))))
  have l1 : G.LtA X Y Z Y Z Gp :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c1 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hX'Z hYZ))
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inX' strict)
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nZYG l1
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (l11_14 h1 h2 h3 h4 h5 h6 h7 h8 hW (bs mG.1) hYZ hGZ hWZ hXZ) (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hWZ hXZ))

/-- If bn ∥ am, every point d of the ray am is strictly inside the angle abn.
Footprint: A1–A9. -/
theorem par_inangle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N D : P} (h : G.BolyaiPar B N A M)
    (oD : G.Out A D M) : G.InAngle D A B N ∧ ¬ G.Out B D N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨nN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nB := h.1
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have hDA : D ≠ A := oD.1
  have nD : ¬ G.Col B A D := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) (Or.inr (Or.inl (bet_trivial h3 h4 D A)))
      (col_of_out h3 h4 h6 h7 oD) (col_rot k))
  have hDK : ¬ G.Out B D N := fun o => h.2.2.1 ⟨D, Or.inr o, Or.inr oD⟩
  have osDK : G.OS B A D N :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inl (bet_trivial h3 h4 B A))
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB
      (os_symm (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osNM (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nM) cAB_A (out_symm oD))))
  refine ⟨?_, hDK⟩
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nD (fun k => nN (col_swap h3 h4 h6 h7 k)) osDK with
    o | i | ⟨-, -, -, X, hAXD, hX⟩
  · exact (hDK o).elim
  · exact i
  · exfalso
    rcases hX with eX | oX
    · rw [eX] at hAXD; exact nD (Or.inr (Or.inr (bs hAXD)))
    · apply h.2.2.1
      refine ⟨X, Or.inr oX, ?_⟩
      by_cases hXA : X = A
      · exact Or.inl hXA
      · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hDA, Or.inl hAXD⟩ oD)

/-- **Bolyai's u = bpm increases** along the line: if q is beyond p (towards w), then
bpw < bqw — the exterior-angle theorem.  Footprint: A1–A8. -/
theorem u_increasing (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {B Pp Q W : P} (nB : ¬ G.Col B Pp Q) (hb : G.Bet Pp Q W)
    (hWQ : W ≠ Q) : G.LtA B Pp W B Q W := by
  have hBP : B ≠ Pp := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inr (bet_trivial h3 h4 Q Pp)))
  have hQP : Q ≠ Pp := by
    intro e; rw [e] at nB; exact nB (Or.inl (bet_trivial h3 h4 B Pp))
  have hWP : W ≠ Pp := by
    intro e; rw [e] at hb; exact hQP (h6 Pp Q hb).symm
  exact lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
    (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBP hQP) (out_refl h3 h4 hBP) ⟨hWP, hQP, Or.inr hb⟩
      (out_refl h3 h4 hBP) (out_refl h3 h4 hQP))
    (exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nB hb hWQ)

/-- **Bolyai's v = pbn decreases** along the ray am (bn ∥ am): if q is beyond p, then
qbn < pbn — the rays go ba, bp, bq, bn.  Footprint: A1–A9. -/
theorem v_decreasing (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N Pp Q : P} (h : G.BolyaiPar B N A M)
    (hPQ : G.Bet A Pp Q) (oQ : G.Out A Q M) (hQP : Q ≠ Pp) : G.LtA Q B N Pp B N := by
  obtain ⟨inQ, noQ⟩ := par_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 h oQ
  have nB := h.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cQ : G.Col A M Q := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oQ))
  have cP : G.Col A M Pp := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cQ hPQ
  have nQ : ¬ G.Col B A Q := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oQ.1) (Or.inr (Or.inl (bet_trivial h3 h4 Q A)))
      (col_of_out h3 h4 h6 h7 oQ) (col_rot k))
  have nN : ¬ G.Col B A N := fun k => (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h).1 (col_swap h3 h4 h6 h7 k)
  have hPB : Pp ≠ B := by intro e; rw [e] at cP; exact nB cP
  have hQB : Q ≠ B := by intro e; rw [e] at cQ; exact nB cQ
  have hNB : N ≠ B := h.2.1
  have noQP : ¬ G.Out B Q Pp := fun o =>
    nB (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 hQP (col_rot (col_of_out h3 h4 h6 h7 o))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cQ cP cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cQ cP (Or.inl (bet_trivial h3 h4 A M)))))
  have nBNP : ¬ G.Col B N Pp := fun k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k cP
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBNP
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hQB hNB)
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_symm h3 h4 h6 h7 (inangle_between h1 h2 h3 h4 h5 h6 h7 h8 nQ nN hPQ inQ noQ)) noQP))
    (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNB hPB)

/-- **The parallel does not depend on the starting point**, backwards: if bn ∥ am and e is on
the line am behind a, then bn ∥ em.  A ray from b inside ebn crosses en; the ray ba crosses en
at t, so the ray lies inside ebt (and meets the segment ea) or inside abn (and meets the ray am,
by bn ∥ am).  Footprint: A1–A9. -/
theorem bolyai_par_back (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N E : P} (h : G.BolyaiPar B N A M)
    (hE : G.Bet E A M) (hEA : E ≠ A) : G.BolyaiPar B N E M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨nN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nB := h.1
  have hNB : N ≠ B := h.2.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nM : ¬ G.Col A B M := fun k => nB (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_E : G.Col A M E := Or.inr (Or.inr hE)
  have hEM : E ≠ M := by intro e; rw [e] at hE; exact hAM (h6 M A hE).symm
  have lineEM : ∀ X, G.Col E M X → G.Col A M X := fun X k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 hEM (Or.inr (Or.inl (bs hE))) (Or.inl (bet_trivial h3 h4 E M)) k
  have lineBN : ∀ Z, G.Col B N Z → ¬ G.Col A M Z := fun Z k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k
  have oEAM : G.Out E A M := ⟨Ne.symm hEA, Ne.symm hEM, Or.inl hE⟩
  refine ⟨fun k => nB (lineEM B k), hNB, ?_, ?_⟩
  · rintro ⟨X, rB, rE⟩
    exact lineBN X (colray rB) (lineEM X (colray rE))
  intro Pp hin hno
  obtain ⟨-, -, hPB, Y, hEYN, hY⟩ := hin
  have noE : ∀ {Q : P}, G.Bet E Q N → Q ≠ B := fun {Q} hq e => by
    rw [e] at hq; exact lineBN E (Or.inr (Or.inr hq)) cAM_E
  have nE : ¬ G.Col B A E := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hEA (Or.inl (bet_trivial h3 h4 E A)) (Or.inl hE)
      (col_swap h3 h4 h6 h7 (col_rot k)))
  have hEB : E ≠ B := by
    intro e; rw [e] at nE; exact nE (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
  have nN' : ¬ G.Col B A N := fun k => nN (col_swap h3 h4 h6 h7 k)
  have nM' : ¬ G.Col B A M := fun k => nM (col_swap h3 h4 h6 h7 k)
  have cBA_A : G.Col B A A := Or.inl (bet_trivial h3 h4 B A)
  have osMN : G.OS B A M N :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) cBA_A (Or.inr (Or.inl (bet_trivial h3 h4 A B))) hAB (os_symm osNM)
  obtain ⟨-, -, T, hT, hETN⟩ := ts_symm h3 h4 h6 h7
    (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 ⟨nE, nM', A, cBA_A, hE⟩) osMN)
  -- the line am is on one side of the line bn
  have nA_BN : ¬ G.Col B N A := fun k => lineBN A k cAM_A
  have nE_BN : ¬ G.Col B N E := fun k => lineBN E k cAM_E
  have osAE : G.OS B N A E := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nA_BN nE_BN with ⟨-, -, R, hR, hARE⟩ | o
    · exact (lineBN R hR (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cAM_E hARE)).elim
    · exact o
  have hTN : T ≠ N := by intro e; rw [e] at hT; exact nN' hT
  have hEN : E ≠ N := by
    intro e; rw [e] at nE_BN; exact nE_BN (Or.inl (bet_trivial h3 h4 B N))
  have hTB : T ≠ B := noE hETN
  -- the crossing t lies on the ray ba
  have oT : G.Out B T A := by
    rcases bet_or_out h3 h4 h6 h7 hTB hAB (col_rot (col_rot hT)) with hb | o
    · exfalso
      have osET : G.OS B N E T :=
        os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nE_BN) (Or.inl (bet_trivial h3 h4 B N))
          ⟨hEN, hTN, Or.inr (bs hETN)⟩
      have nT_BN : ¬ G.Col B N T := by obtain ⟨_, -, t2⟩ := osET; exact t2.1
      exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nT_BN, nA_BN, B, Or.inr (Or.inl (bet_trivial h3 h4 N B)), hb⟩
        (os_symm (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osAE osET))
    · exact o
  have cBT_B : G.Col B T B := Or.inr (Or.inl (bet_trivial h3 h4 T B))
  have cBT_A : G.Col B T A := col_of_out h3 h4 h6 h7 oT
  rcases hY with eY | oY
  · exact (noE hEYN eY).elim
  have hYB : Y ≠ B := oY.1
  rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hEYN hETN with hb | hb
  · -- the ray lies inside ebt: it meets the segment ea
    have nBET : ¬ G.Col B E T := fun k =>
      nE (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hTB) cBT_B cBT_A (col_rot (col_swap h3 h4 h6 h7 k)))
    obtain ⟨-, -, -, W, hEWA, hW⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nBET
      ⟨hEB, hTB, hYB, Y, hb, Or.inr (out_refl h3 h4 hYB)⟩ oT
    rcases hW with eW | oW
    · rw [eW] at hEWA; exact (nB (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_E cAM_A hEWA)).elim
    refine ⟨W, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oW oY), ?_⟩
    by_cases hWE : W = E
    · exact Or.inl hWE
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWE, Ne.symm hEA, Or.inl hEWA⟩ oEAM)
  · -- the ray lies inside abn: it meets the ray am
    have hTYN : G.Bet T Y N := bet_trans_right h3 h4 h6 h7 hb hEYN
    have nBTN : ¬ G.Col B T N := fun k => nN' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hTB) cBT_B cBT_A k)
    obtain ⟨hAB', hNB', -, X, hAXN, hX⟩ := inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nBTN
      ⟨hTB, hNB, hYB, Y, hTYN, Or.inr (out_refl h3 h4 hYB)⟩ oT
    have inP : G.InAngle Pp A B N := by
      refine ⟨hAB', hNB', hPB, X, hAXN, ?_⟩
      rcases hX with eX | oX
      · exact Or.inl eX
      · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX oY)
    obtain ⟨Z, rB, rA⟩ := h.2.2.2 Pp inP hno
    refine ⟨Z, rB, ?_⟩
    rcases rA with eZ | oZ
    · rw [eZ]; exact Or.inr oEAM
    · have hAZ : G.Bet E A Z := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oZ) (bs hE))
      have hZE : Z ≠ E := by intro e; rw [e] at hAZ; exact hEA (h6 E A hAZ)
      exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨Ne.symm hEA, hZE, Or.inl hAZ⟩) oEAM)

/-- If bn ∥ am, c is on the ray am and e is on the line am before c (behind a, at a, or between
a and c), then c is strictly inside the angle ebn.  Footprint: A1–A9. -/
theorem par_inangle_back (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N C E : P} (h : G.BolyaiPar B N A M)
    (oC : G.Out A C M) (hE : G.Bet E A C ∨ G.Bet A E C) (hEC : E ≠ C) :
    G.InAngle C E B N ∧ ¬ G.Out B C N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨inC, noC⟩ := par_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 h oC
  by_cases hEA : E = A
  · rw [hEA]; exact ⟨inC, noC⟩
  rcases hE with hb | hb
  · have hEAM : G.Bet E A M := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oC (bs hb))
    have hME : M ≠ E := by intro e; rw [e] at hEAM; exact hEA (h6 E A hEAM)
    exact par_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 (bolyai_par_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h hEAM hEA)
      (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨Ne.symm hEA, Ne.symm hEC, Or.inl hb⟩)
        ⟨Ne.symm hEA, hME, Or.inl hEAM⟩)
  · have nB := h.1
    have nC : ¬ G.Col B A C := fun k =>
      nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oC.1) (Or.inr (Or.inl (bet_trivial h3 h4 C A)))
        (col_of_out h3 h4 h6 h7 oC) (col_rot k))
    have nN : ¬ G.Col B A N := fun k => (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h).1 (col_swap h3 h4 h6 h7 k)
    exact ⟨inangle_between h1 h2 h3 h4 h5 h6 h7 h8 nC nN hb inC noC, noC⟩

/-- **§5, the far end**: if bn ∥ am, there is c on the ray am (and d beyond it) with
v = cbn < u = bcd.  Copy abn to a (angle fam), let §4 give c with fam < bcd; and
cbn < abn ≡ fam.  Footprint: A1–A9 and A11. -/
theorem par_far_point (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ C D, G.Out A C M ∧ G.Bet A C D ∧ D ≠ C ∧ G.LtA C B N B C D := by
  have nB := h.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have nN : ¬ G.Col B A N := fun k => (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h).1 (col_swap h3 h4 h6 h7 k)
  have nBNA : ¬ G.Col B N A := fun k => (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h).1 (col_rot (col_rot k))
  have hNB : N ≠ B := h.2.1
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨F, cF, osF⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nN (Ne.symm hAM) nB
  have nF : ¬ G.Col A M F := by obtain ⟨_, t1, -⟩ := osF; exact t1.1
  have hFA : F ≠ A := by
    intro e; rw [e] at nF; exact nF (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  obtain ⟨D, E, oD, hADE, hED, lt⟩ := bolyai_4_step h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nB nF
  refine ⟨D, E, oD, hADE, hED, ?_⟩
  obtain ⟨inD, -⟩ := par_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 h oD
  have hDA : D ≠ A := oD.1
  have hDB : D ≠ B := inD.2.2.1
  have cAD_M : G.Col A D M := col_of_out h3 h4 h6 h7 oD
  have noDA : ¬ G.Out B D A := fun o =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) (Or.inr (Or.inl (bet_trivial h3 h4 D A))) cAD_M
      (col_swap h3 h4 h6 h7 (col_rot (col_of_out h3 h4 h6 h7 o))))
  have l1 : G.LtA D B N A B N :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBNA
      (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hDB hNB)
        (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_symm h3 h4 h6 h7 inD) noDA))
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNB hAB)
  have l2 : G.LtA D B N F A M :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nN l1 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cF (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) hFA))
  have nAFM : ¬ G.Col A F M := fun k => nF (col_rot (col_swap h3 h4 h6 h7 k))
  have nDBE : ¬ G.Col D B E := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hDA (Or.inl (bet_trivial h3 h4 D A)) (col_swap h3 h4 h6 h7 cAD_M)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hED) (Or.inr (Or.inl (bet_trivial h3 h4 E D))) (Or.inr (Or.inr hADE))
        (col_rot (col_swap h3 h4 h6 h7 k))))
  exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nAFM nDBE l2 lt

/-- **§5, the near end** (Bolyai: "fiat ce = cb"): for c on the ray am and d beyond c, the point
e before c with ce ≡ cb has u = bed < v = ebn, since bed ≡ ebc (isosceles) and c is inside ebn.
Footprint: A1–A9. -/
theorem par_near_point (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N C D : P} (h : G.BolyaiPar B N A M)
    (oC : G.Out A C M) (hACD : G.Bet A C D) (hDC : D ≠ C) :
    ∃ E, (G.Bet E A C ∨ G.Bet A E C) ∧ G.Bet E C D ∧ E ≠ C ∧ G.LtA B E D E B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nB := h.1
  have hCA : C ≠ A := oC.1
  have cC : G.Col A M C := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oC))
  have hCB : C ≠ B := by intro e; rw [e] at cC; exact nB cC
  obtain ⟨E, hDCE, eCE⟩ := h4 D C C B
  have hEC : E ≠ C := by
    intro e; rw [e] at eCE; exact hCB (h3 C B C (cong_symm h1 h2 eCE))
  have hEpos : G.Bet E A C ∨ G.Bet A E C := by
    obtain ⟨-, -, hb | hb⟩ := out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 (Ne.symm hCA) hEC hDC hACD (bs hDCE)
    · exact Or.inl (bs hb)
    · exact Or.inr (bs hb)
  refine ⟨E, hEpos, bs hDCE, hEC, ?_⟩
  obtain ⟨inC, noC⟩ := par_inangle_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h oC hEpos hEC
  have hEB : E ≠ B := inC.1
  have hDE : D ≠ E := by intro e; rw [e] at hDCE; exact hEC (h6 E C hDCE)
  have iso : G.CongA B E C E B C :=
    conga_comm h1 h2 (conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 eCE hEC (Ne.symm hCB) hEB)
  have c1 : G.CongA B E D B E C :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEB) (Ne.symm hEC)) (out_refl h3 h4 (Ne.symm hEB))
      ⟨hDE, Ne.symm hEC, Or.inr (bs hDCE)⟩ (out_refl h3 h4 (Ne.symm hEB))
      (out_refl h3 h4 (Ne.symm hEC))
  exact lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c1 iso) (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inC noC)

/-- **§5, both ends**: if bn ∥ am, there are points e, c on the line am and d beyond c, with
u < v at e and v < u at c.  The crossing f lies between them.  Footprint: A1–A9 and A11. -/
theorem bolyai_5_ends (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ C D E, G.Out A C M ∧ G.Bet A C D ∧ D ≠ C ∧ (G.Bet E A C ∨ G.Bet A E C) ∧
      G.Bet E C D ∧ E ≠ C ∧ G.LtA C B N B C D ∧ G.LtA B E D E B N := by
  obtain ⟨C, D, oC, hACD, hDC, lt1⟩ := par_far_point h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h
  obtain ⟨E, hE, hECD, hEC, lt2⟩ := par_near_point h1 h2 h3 h4 h5 h6 h7 h8 h9 h oC hACD hDC
  exact ⟨C, D, E, oC, hACD, hDC, hE, hECD, hEC, lt1, lt2⟩

/-- **Uniqueness of a copied angle on one side** (SST 11.21): if ABC ≡ ABC' with C, C' on the
same side of the line ab, the rays bc, bc' coincide — otherwise a and b would both lie on the
perpendicular bisector of c c0, which separates c from c0.  Footprint: A1–A9. -/
theorem conga_os_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C C' : P} (h : G.CongA A B C A B C')
    (os : G.OS B A C C') : G.Out B C C' := by
  obtain ⟨hAB, hCB, -, hC'B, k⟩ := h
  obtain ⟨C0, oC0, eC0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hC'B (Ne.symm hCB)
  have eA : G.Cong A C A C0 :=
    k A C A C0 (out_refl h3 h4 hAB) (out_refl h3 h4 hCB) (out_refl h3 h4 hAB) oC0
      (cong_refl h1 h2 B A) (cong_symm h1 h2 eC0)
  have osC0 : G.OS B A C C0 :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 os (Or.inr (Or.inl (bet_trivial h3 h4 A B))) (out_symm oC0)
  have nC : ¬ G.Col B A C := by obtain ⟨_, t1, -⟩ := osC0; exact t1.1
  have nC0 : ¬ G.Col B A C0 := by obtain ⟨_, -, t2⟩ := osC0; exact t2.1
  by_cases e : C = C0
  · rw [e]; exact oC0
  exfalso
  obtain ⟨Mp, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 C C0
  have hMC : Mp ≠ C := by
    intro e'; rw [e'] at mM; exact e (h3 C C0 C (cong_symm h1 h2 mM.2))
  have cM : G.Col A B Mp :=
    per_per_col h1 h2 h3 h5 h6 h9 ⟨C0, mM, eA⟩ ⟨C0, mM, cong_symm h1 h2 eC0⟩ hMC
  exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nC, nC0, Mp, col_swap h3 h4 h6 h7 cM, mM.1⟩ osC0

/-- **No angle is smaller than itself.**  Footprint: A1–A9. -/
theorem lta_irrefl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C : P} (nC : ¬ G.Col B A C) :
    ¬ G.LtA A B C A B C := by
  rintro ⟨Pp, ⟨-, -, -, X, hAXC, hX⟩, hno, hc⟩
  rcases hX with eX | oX
  · rw [eX] at hAXC; exact nC (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 hAXC)))
  have hXA : X ≠ A := by
    intro e; rw [e] at oX; exact nC (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 hc oX))
  have hCA : C ≠ A := by
    intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial h3 h4 B A))
  have os : G.OS B A C Pp :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nC) (Or.inl (bet_trivial h3 h4 B A)) ⟨hCA, hXA, Or.inr hAXC⟩)
      (Or.inr (Or.inl (bet_trivial h3 h4 A B))) oX
  exact hno (out_symm (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 hc os))

/-- **`LtA` is asymmetric.**  Footprint: A1–A9. -/
theorem lta_asym (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nABC : ¬ G.Col B A C)
    (nDEF : ¬ G.Col E D F) (l1 : G.LtA A B C D E F) (l2 : G.LtA D E F A B C) : False :=
  lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nABC (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nDEF nABC l1 l2)

/-- A smaller angle is not equal.  Footprint: A1–A9. -/
theorem lta_not_conga (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nDEF : ¬ G.Col E D F)
    (l : G.LtA A B C D E F) (c : G.CongA A B C D E F) : False :=
  lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nDEF (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) l)

/-- **Trichotomy of angles** (proper ones): copy abc onto ed on f's side and compare rays.
Footprint: A1–A9. -/
theorem lta_trichotomy (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nABC : ¬ G.Col B A C)
    (nDEF : ¬ G.Col E D F) :
    G.LtA A B C D E F ∨ G.CongA A B C D E F ∨ G.LtA D E F A B C := by
  have hDE : D ≠ E := Ne.symm (ne_of_not_col h3 h4 h6 h7 nDEF)
  have hAB : A ≠ B := Ne.symm (ne_of_not_col h3 h4 h6 h7 nABC)
  have hCB : C ≠ B := by
    intro e; rw [e] at nABC; exact nABC (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
  obtain ⟨F', cF', osF'⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nABC hDE nDEF
  have nF' : ¬ G.Col E D F' := by obtain ⟨_, t1, -⟩ := osF'; exact t1.1
  by_cases o : G.Out E F' F
  · exact Or.inr (Or.inl (conga_out h1 h2 h3 h4 h5 h6 h7 h8 cF' (out_refl h3 h4 hAB) (out_refl h3 h4 hCB)
      (out_refl h3 h4 hDE) (out_symm o)))
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nF' nDEF osF' with o' | i | i
  · exact (o o').elim
  · exact Or.inl ⟨F', i, o, cF'⟩
  · exact Or.inr (Or.inr (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nF'
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 i (fun o' => o (out_symm o'))) (conga_symm h1 h2 cF')))

/-- §1: parallelism to am is a property of the ray am, not of the point m on it.
Footprint: A1–A8. -/
theorem bolyai_par_ray (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M N W : P} (h : G.BolyaiPar B N A M) (oW : G.Out A W M) :
    G.BolyaiPar B N A W := by
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  have hWA : W ≠ A := oW.1
  have lineAW : ∀ X, G.Col A W X → G.Col A M X := fun X k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hWA) (Or.inr (Or.inl (bet_trivial h3 h4 W A))) (col_of_out h3 h4 h6 h7 oW) k
  have toM : ∀ X, G.OnRay A W X → G.OnRay A M X := fun X r => by
    rcases r with e | o
    · exact Or.inl e
    · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o oW)
  refine ⟨fun k => nB (lineAW B k), hNB, fun ⟨X, r1, r2⟩ => nomeet ⟨X, r1, toM X r2⟩,
    fun Pp i n => ?_⟩
  obtain ⟨X, r1, r2⟩ := meets Pp i n
  refine ⟨X, r1, ?_⟩
  rcases r2 with e | o
  · exact Or.inl e
  · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o (out_symm oW))

/-- **The parallel does not depend on the starting point**, forwards: if bn ∥ am and e lies on
the ray am before w, then bn ∥ ew.  A ray inside ebn is inside abn, so it meets aw; it cannot
meet it before e, for then it would be on a's side of the line be, while e separates a from n.
Footprint: A1–A9. -/
theorem bolyai_par_fwd (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N E W : P} (h : G.BolyaiPar B N A M)
    (oW : G.Out A W M) (hAEW : G.Bet A E W) (hWE : W ≠ E) : G.BolyaiPar B N E W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have hW := bolyai_par_ray h1 h2 h3 h4 h5 h6 h7 h8 h oW
  by_cases hEA : E = A
  · rw [hEA]; exact hW
  obtain ⟨nN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hW
  have nB := hW.1
  have hNB : N ≠ B := hW.2.1
  have hAW : A ≠ W := Ne.symm oW.1
  have cAW_A : G.Col A W A := Or.inr (Or.inl (bet_trivial h3 h4 W A))
  have cAW_E : G.Col A W E := Or.inr (Or.inl (bs hAEW))
  have lineEW : ∀ X, G.Col E W X → G.Col A W X := fun X k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hWE) (Or.inr (Or.inr hAEW)) (Or.inl (bet_trivial h3 h4 E W)) k
  have lineBN : ∀ Z, G.Col B N Z → ¬ G.Col A W Z := fun Z k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 hW k
  have oEW : G.Out A E W := ⟨hEA, oW.1, Or.inl hAEW⟩
  refine ⟨fun k => nB (lineEW B k), hNB, ?_, ?_⟩
  · rintro ⟨X, rB, rE⟩
    exact lineBN X (colray rB) (lineEW X (colray rE))
  intro Pp hin hno
  obtain ⟨inE, -⟩ := par_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 hW oEW
  have nBEA : ¬ G.Col B E A := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEA) (Or.inr (Or.inl (bet_trivial h3 h4 E A))) (Or.inl hAEW)
      (col_swap h3 h4 h6 h7 (col_rot k)))
  have nBNE : ¬ G.Col B N E := fun k => lineBN E k cAW_E
  have nBEN : ¬ G.Col B E N := fun k => nBNE (col_rot (col_swap h3 h4 h6 h7 k))
  have hNE : N ≠ E := by
    intro e; rw [e] at nBEN; exact nBEN (Or.inl (bet_trivial h3 h4 B E))
  have inP : G.InAngle Pp A B N :=
    inangle_symm h3 h4 h6 h7 (inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nBNE (inangle_symm h3 h4 h6 h7 inE)
      (inangle_symm h3 h4 h6 h7 hin))
  obtain ⟨X, rB, rA⟩ := hW.2.2.2 Pp inP hno
  refine ⟨X, rB, ?_⟩
  have oXP : G.Out B X Pp := by
    rcases rB with e | o
    · exfalso; rw [e] at rA; exact nB (colray rA)
    · exact o
  -- the ray cannot meet aw before e
  have bad : G.Bet A X E → X ≠ E → False := fun hAXE hXE => by
    have cX : G.Col A W X := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAW cAW_A cAW_E hAXE
    have osAP : G.OS B E A Pp :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBEA) (Or.inl (bet_trivial h3 h4 B E))
        ⟨Ne.symm hEA, hXE, Or.inr (bs hAXE)⟩) (Or.inr (Or.inl (bet_trivial h3 h4 E B))) oXP
    obtain ⟨-, -, -, Y, hEYN, hY⟩ := hin
    rcases hY with eY | oY
    · rw [eY] at hEYN; exact lineBN E (Or.inr (Or.inr hEYN)) cAW_E
    by_cases hYE : Y = E
    · rw [hYE] at oY
      have oXE : G.Out B X E := out_trans h1 h2 h3 h4 h5 h6 h7 h8 oXP (out_symm oY)
      exact nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXE (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAW cX cAW_E cAW_A)
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAW cX cAW_E (Or.inl (bet_trivial h3 h4 A W)))
        (col_rot (col_of_out h3 h4 h6 h7 oXE)))
    have osNP : G.OS B E N Pp :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBEN) (Or.inl (bet_trivial h3 h4 B E))
        ⟨hNE, hYE, Or.inr hEYN⟩) (Or.inr (Or.inl (bet_trivial h3 h4 E B))) oY
    obtain ⟨-, -, -, Z, hAZN, hZ⟩ := inE
    rcases hZ with eZ | oZ
    · rw [eZ] at hAZN; exact nN (Or.inl hAZN)
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nBEA, nBEN, Z, col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oZ)),
        hAZN⟩ (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osAP (os_symm osNP))
  rcases rA with eX | oX
  · exfalso
    apply bad
    · rw [eX]; exact bet_trivial_left h3 h4 h6 h7 A E
    · rw [eX]; exact Ne.symm hEA
  have oXE : G.Out A X E := out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX (out_symm oEW)
  by_cases hXE : X = E
  · exact Or.inl hXE
  rcases oXE.2.2 with hb | hb
  · exact (bad hb hXE).elim
  · exact Or.inr (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hXE hWE (Ne.symm hEA) (bs hb) (bs hAEW))

/-- **u < v propagates backwards** (bn ∥ am, d on the ray am): if y is before x and u < v at x,
then u < v at y — u = byd < bxd < v(x) = xbn < ybn.  Footprint: A1–A9. -/
theorem uv_back (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N D X Y : P} (h : G.BolyaiPar B N A M)
    (oD : G.Out A D M) (hAYX : G.Bet A Y X) (hAXD : G.Bet A X D) (hYX : Y ≠ X) (hDX : D ≠ X)
    (lt : G.LtA B X D X B N) : G.LtA B Y D Y B N := by
  have nB := h.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have hXA : X ≠ A := by intro e; rw [e] at hAYX; exact hYX ((h6 A Y hAYX).symm.trans e.symm)
  have hDA : D ≠ A := oD.1
  have cD : G.Col A M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD))
  have cX : G.Col A M X := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cD hAXD
  have cY : G.Col A M Y := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cX hAYX
  have oX : G.Out A X M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hDA, Or.inl hAXD⟩ oD
  have hYXD : G.Bet Y X D := bet_trans_right h3 h4 h6 h7 hAYX hAXD
  have nBYX : ¬ G.Col B Y X := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYX (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cY cX cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cY cX cAM_M) (col_rot k))
  have nXBD : ¬ G.Col X B D := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDX) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cD cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cD cAM_M)
      (col_rot (col_swap h3 h4 h6 h7 k)))
  have nBXN : ¬ G.Col B X N := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h (col_rot (col_swap h3 h4 h6 h7 k)) cX
  have nBYN : ¬ G.Col B Y N := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h (col_rot (col_swap h3 h4 h6 h7 k)) cY
  exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nBXN nBYN
    (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nXBD nBXN (u_increasing h1 h2 h3 h4 h5 h6 h7 h8 nBYX hYXD hDX) lt)
    (v_decreasing h1 h2 h3 h4 h5 h6 h7 h8 h9 h hAYX oX (Ne.symm hYX))

/-- **§5, the cut** (A11): with u < v at e and v < u at c (e before c before d on the ray am),
there is f between e and c with u < v at every point before f and not after it.
Footprint: A1–A9 and A11. -/
theorem bolyai_5_cut (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N C D E : P}
    (h : G.BolyaiPar B N A M) (oD : G.Out A D M) (hAEC : G.Bet A E C) (hACD : G.Bet A C D)
    (hDC : D ≠ C) (ltC : G.LtA C B N B C D) (ltE : G.LtA B E D E B N) :
    ∃ F, G.Bet E F C ∧ (∀ X, G.Bet E X F → X ≠ F → G.LtA B X D X B N) ∧
      (∀ X, G.Bet F X C → X ≠ F → ¬ G.LtA B X D X B N) := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nB := h.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have cD : G.Col A M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD))
  have cC : G.Col A M C := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cD hACD
  have nCBD : ¬ G.Col C B D := fun k =>
    nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDC) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cC cD cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cC cD cAM_M)
      (col_rot (col_swap h3 h4 h6 h7 k)))
  have nBCN : ¬ G.Col B C N := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h (col_rot (col_swap h3 h4 h6 h7 k)) cC
  have notC : ¬ G.LtA B C D C B N := fun l => lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nCBD nBCN l ltC
  -- points of the segment ec
  have seg : ∀ {X : P}, G.Bet E X C → G.Bet A X D ∧ D ≠ X := fun {X} hX => by
    have hAXC : G.Bet A X C := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAEC hX
    refine ⟨bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAXC hACD, fun e => ?_⟩
    rw [← e] at hAXC
    exact hDC (bet_antisymm h6 h7 (bs hACD) (bs hAXC))
  have back : ∀ {X Y : P}, G.Bet E X C → G.Bet E Y X → Y ≠ X →
      G.LtA B X D X B N → G.LtA B Y D Y B N := fun {X Y} hX hYX hne lt =>
    uv_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h oD (bet_exch2 h1 h2 h3 h4 h5 h6 h7 (bet_inner_trans h3 h4 h6 h7 hAEC hX) hYX) (seg hX).1 hne
      (seg hX).2 lt
  have order : ∀ x, x ∈ {x | G.Bet E x C ∧ G.LtA B x D x B N} →
      ∀ y, y ∈ {y | G.Bet E y C ∧ ¬ G.LtA B y D y B N} → G.Bet E x y := by
    intro x hx y hy
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hx.1 hy.1 with hb | hb
    · exact hb
    · by_cases hyx : y = x
      · rw [hyx]; exact bet_trivial h3 h4 E x
      · exact (hy.2 (back hx.1 hb hyx hx.2)).elim
  obtain ⟨F, hF⟩ := h11 {x | G.Bet E x C ∧ G.LtA B x D x B N}
    {y | G.Bet E y C ∧ ¬ G.LtA B y D y B N} ⟨E, order⟩
  have hEX : G.Bet E E C ∧ G.LtA B E D E B N := ⟨bet_trivial_left h3 h4 h6 h7 E C, ltE⟩
  have hCY : G.Bet E C C ∧ ¬ G.LtA B C D C B N := ⟨bet_trivial h3 h4 E C, notC⟩
  have hEFC : G.Bet E F C := hF E hEX C hCY
  refine ⟨F, hEFC, fun X hEX' hXF => ?_, fun X hFX hXF hl => ?_⟩
  · by_contra hn
    have hXY : G.Bet E X C ∧ ¬ G.LtA B X D X B N := ⟨bet_exch3 h1 h2 h3 h4 h5 h6 h7 hEX' hEFC, hn⟩
    exact hXF (bet_antisymm h6 h7 (bs (hF E hEX X hXY)) (bs hEX'))
  · have hXX : G.Bet E X C ∧ G.LtA B X D X B N := ⟨bet_exch2 h1 h2 h3 h4 h5 h6 h7 hEFC hFX, hl⟩
    exact hXF (bet_antisymm h6 h7 (hF X hXX C hCY) hFX)

/-- **§5, no jump down at the cut**: at the cut point f it cannot be that v < u.  Otherwise
there is p before f with v(p) < u(f) (the ray at b making u(f) with bn crosses the segment ef);
§4's continuity (`AngleCont`) gives x between p and f with u(x) ≡ v(p) > v(x), against u < v
before f.  Footprint: A1–A9 and `AngleCont`. -/
theorem bolyai_5_not_vu (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (hc : G.AngleCont) {A B M N D E F : P}
    (h : G.BolyaiPar B N A M) (oD : G.Out A D M) (hAEF : G.Bet A E F) (hAFD : G.Bet A F D)
    (hDF : D ≠ F) (hEF : E ≠ F) (below : ∀ X, G.Bet E X F → X ≠ F → G.LtA B X D X B N)
    (lt : G.LtA F B N B F D) : False := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nB := h.1
  have hNB : N ≠ B := h.2.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have hDA : D ≠ A := oD.1
  have cD : G.Col A M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD))
  have colAD : ∀ {X : P}, G.Bet A X D → G.Col A M X := fun {X} hX =>
    col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cD hX
  have colAF : ∀ {X : P}, G.Bet A X F → G.Col A M X := fun {X} hX =>
    colAD (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hX hAFD)
  have cF : G.Col A M F := colAD hAFD
  have cE : G.Col A M E := colAF hAEF
  have offAM : ∀ {X Y : P}, X ≠ Y → G.Col A M X → G.Col A M Y → ¬ G.Col B X Y :=
    fun {X Y} hXY cX cY k =>
      nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cY cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cY cAM_M) (col_rot k))
  have offBN : ∀ {X : P}, G.Col A M X → ¬ G.Col B N X := fun {X} cX k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k cX
  have nBXN : ∀ {X : P}, G.Col A M X → ¬ G.Col B X N := fun {X} cX k =>
    offBN cX (col_rot (col_swap h3 h4 h6 h7 k))
  have onray : ∀ {X : P}, G.Bet A X F → X ≠ A → G.Out A X M := fun {X} hX hXA =>
    out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXA, hDA, Or.inl (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hX hAFD)⟩ oD
  have hFB : F ≠ B := by intro e; rw [e] at cF; exact nB cF
  have hEB : E ≠ B := by intro e; rw [e] at cE; exact nB cE
  have nFBD : ¬ G.Col F B D := fun k =>
    offAM (Ne.symm hDF) cF cD (col_swap h3 h4 h6 h7 k)
  -- step 1: a point p before f with v(p) < u(f)
  have fromR : ∀ r, G.Bet E r F → r ≠ F → G.CongA r B N B F D →
      ∃ p, G.Bet E p F ∧ p ≠ F ∧ G.LtA p B N B F D := by
    intro r hErF hrF c
    obtain ⟨m, hrm, erm⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 r F
    have hmF : m ≠ F := by intro e; rw [e] at erm; exact hrF (h3 r F F erm)
    have hmr : m ≠ r := by
      intro e; rw [e] at erm; exact hrF (h3 r F r (cong_symm h1 h2 erm))
    have hArF : G.Bet A r F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAEF hErF
    have hArm : G.Bet A r m := bet_inner_trans h3 h4 h6 h7 hArF hrm
    have hAmF : G.Bet A m F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hArF hrm
    have hmA : m ≠ A := by intro e; rw [e] at hArm; exact hmr (e.trans (h6 A r hArm))
    exact ⟨m, bet_exch2 h1 h2 h3 h4 h5 h6 h7 hErF hrm, hmF,
      lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (nBXN (colAF hArF)) (v_decreasing h1 h2 h3 h4 h5 h6 h7 h8 h9 h hArm (onray hAmF hmA) hmr) c⟩
  have key : ∃ p, G.Bet E p F ∧ p ≠ F ∧ G.LtA p B N B F D := by
    rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 (nBXN cE) nFBD with l | c | l
    · exact ⟨E, bet_trivial_left h3 h4 h6 h7 E F, hEF, l⟩
    · exact fromR E (bet_trivial_left h3 h4 h6 h7 E F) hEF c
    obtain ⟨R, inR, -, cR⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (nBXN cE) l (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hEB hNB)
    obtain ⟨-, -, -, Z, hNZE, hZ⟩ := inR
    have nE : ¬ G.Col B N E := offBN cE
    have nF' : ¬ G.Col B N F := offBN cF
    rcases hZ with eZ | oZ
    · rw [eZ] at hNZE; exact (nE (Or.inr (Or.inr (bs hNZE)))).elim
    have hZB : Z ≠ B := oZ.1
    have hZN : Z ≠ N := by
      intro e; rw [e] at oZ
      exact (nFBD (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cR oZ))).elim
    have hEN : E ≠ N := by
      intro e; rw [e] at nE; exact nE (Or.inl (bet_trivial h3 h4 B N))
    have osEF : G.OS B N E F := by
      rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nE nF' with ⟨-, -, T, hT, hETF⟩ | o
      · exact (offBN (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cE cF hETF) hT).elim
      · exact o
    have osEZ : G.OS B N E Z :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nE) (Or.inl (bet_trivial h3 h4 B N)) ⟨hEN, hZN, Or.inr hNZE⟩
    have nZ : ¬ G.Col B N Z := by obtain ⟨_, -, t2⟩ := osEZ; exact t2.1
    have osER : G.OS B N E R :=
      os_out h1 h2 h3 h4 h5 h6 h7 h8 osEZ (Or.inr (Or.inl (bet_trivial h3 h4 N B))) oZ
    have nR : ¬ G.Col B N R := by obtain ⟨_, -, t2⟩ := osER; exact t2.1
    have osRF : G.OS B N R F := os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osER) osEF
    by_cases oRF : G.Out B R F
    · exfalso
      exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nFBD lt (conga_symm h1 h2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
        (conga_out h1 h2 h3 h4 h5 h6 h7 h8 cR (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 hDF)
          (out_refl h3 h4 hNB) (out_symm oRF))
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNB hFB)))
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nR nF' osRF with o | i | i
    · exact (oRF o).elim
    · exfalso
      exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nFBD (nBXN cF)
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nF' ⟨R, i, oRF, cR⟩ (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNB hFB)) lt
    have hFR : ¬ G.Out B F R := fun o => oRF (out_symm o)
    obtain ⟨-, -, -, Y, hNYZ, hY⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nR i (out_symm oZ)
    rcases hY with eY | oY
    · rw [eY] at hNYZ; exact (nZ (Or.inr (Or.inr (bs hNYZ)))).elim
    have hYZE : G.Bet Y Z E := bet_trans_right h3 h4 h6 h7 hNYZ hNZE
    have hYB : Y ≠ B := oY.1
    have nBYE : ¬ G.Col B Y E := fun k =>
      offAM (Ne.symm hEF) cF cE (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYB) (Or.inr (Or.inl (bet_trivial h3 h4 Y B)))
        (col_of_out h3 h4 h6 h7 oY) k)
    obtain ⟨-, -, -, r, hFrE, hr⟩ := inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nBYE
      ⟨hYB, hEB, hZB, Z, hYZE, Or.inr (out_refl h3 h4 hZB)⟩ oY
    rcases hr with er | orZ
    · rw [er] at hFrE
      exact (offAM (Ne.symm hEF) cF cE (Or.inr (Or.inr (bs hFrE)))).elim
    have orR : G.Out B r R := out_trans h1 h2 h3 h4 h5 h6 h7 h8 orZ oZ
    have hrF : r ≠ F := by intro e; rw [e] at orR; exact hFR orR
    exact fromR r (bs hFrE) hrF (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 orR.1 hNB)
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cR) (out_refl h3 h4 hNB) orR
        (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 hDF)))
  -- step 2: continuity of u between p and f
  obtain ⟨p, hEpF, hpF, ltp⟩ := key
  have hApF : G.Bet A p F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAEF hEpF
  have hpFD : G.Bet p F D := bet_trans_right h3 h4 h6 h7 hApF hAFD
  have hDp : D ≠ p := by intro e; rw [e] at hpFD; exact hpF (h6 p F hpFD)
  have cp : G.Col A M p := colAF hApF
  have hpB : p ≠ B := by intro e; rw [e] at cp; exact nB cp
  have ltu : G.LtA B p F p B N :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hpB) hDp) (out_refl h3 h4 (Ne.symm hpB))
        ⟨Ne.symm hpF, hDp, Or.inl hpFD⟩ (out_refl h3 h4 (Ne.symm hpB)) (out_refl h3 h4 hDp))
      (below p hEpF hpF)
  obtain ⟨X, hpXF, hXp, hXF, cX⟩ := hc p F B F D p B N
    (fun k => offAM hpF cp cF (col_rot (col_rot k))) (out_refl h3 h4 (Ne.symm hpF)) hpFD hDF
    ltu ltp
  have hApX : G.Bet A p X := bet_inner_trans h3 h4 h6 h7 hApF hpXF
  have hAXF : G.Bet A X F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hApF hpXF
  have hXA : X ≠ A := by intro e; rw [e] at hApX; exact hXp (e.trans (h6 A p hApX))
  have hXD : X ≠ D := by
    intro e; rw [e] at hAXF; exact hDF (bet_antisymm h6 h7 (bs hAXF) (bs hAFD)).symm
  have cX' : G.Col A M X := colAF hAXF
  have lv : G.LtA X B N B X D :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (nBXN cp) (v_decreasing h1 h2 h3 h4 h5 h6 h7 h8 h9 h hApX (onray hAXF hXA) hXp)
      (conga_symm h1 h2 cX)
  exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => offAM hXD cX' cD (col_swap h3 h4 h6 h7 k)) (nBXN cX')
    (below X (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hEpF hpXF) hXF) lv

/-- Points of the line am other than each other see b off their line.  Footprint: A1–A8. -/
theorem par_off (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B M N X Y : P} (h : G.BolyaiPar B N A M) (hXY : X ≠ Y)
    (cX : G.Col A M X) (cY : G.Col A M Y) : ¬ G.Col B X Y := by
  intro k
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1
  exact h.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cY (Or.inr (Or.inl (bet_trivial h3 h4 M A))))
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cY (Or.inl (bet_trivial h3 h4 A M))) (col_rot k))

/-- A point of the line am is off the line bn.  Footprint: A1–A9. -/
theorem par_offN (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N X : P} (h : G.BolyaiPar B N A M)
    (cX : G.Col A M X) : ¬ G.Col B X N := fun k =>
  bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h (col_rot (col_swap h3 h4 h6 h7 k)) cX

/-- **§5, no jump up at the cut**: if u < v at the cut point f, take a ray bq inside fbn with
qbn > u(f); it meets fd at q (bn ∥ fd).  Either u(q) ≡ v(q) — then q is the point sought — or
u < v at q, or (by `AngleCont` on fq) u < v at some x beyond f; both contradict the cut.
Footprint: A1–A9 and `AngleCont`. -/
theorem bolyai_5_not_uv (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (hc : G.AngleCont) {A B M N C D F : P}
    (h : G.BolyaiPar B N A M) (oD : G.Out A D M) (hAFC : G.Bet A F C) (hACD : G.Bet A C D)
    (hDC : D ≠ C) (hFC : F ≠ C) (above : ∀ X, G.Bet F X C → X ≠ F → ¬ G.LtA B X D X B N)
    (ltC : G.LtA C B N B C D) (lt : G.LtA B F D F B N) :
    ∃ F' W, G.Bet A F' W ∧ W ≠ F' ∧ G.Out A W M ∧ G.BolyaiPar B N F' W ∧
      G.CongA B F' W F' B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nB := h.1
  have hNB : N ≠ B := h.2.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have hDA : D ≠ A := oD.1
  have cD : G.Col A M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD))
  have hAFD : G.Bet A F D := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hAFC hACD
  have hFCD : G.Bet F C D := bet_trans_right h3 h4 h6 h7 hAFC hACD
  have cF : G.Col A M F := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cD hAFD
  have cC : G.Col A M C := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_A cD hACD
  have hDF : D ≠ F := by intro e; rw [e] at hFCD; exact hFC (h6 F C hFCD)
  have hFB : F ≠ B := by intro e; rw [e] at cF; exact nB cF
  have hCB : C ≠ B := by intro e; rw [e] at cC; exact nB cC
  have nFBD : ¬ G.Col F B D := fun k => par_off h1 h2 h3 h4 h5 h6 h7 h8 h (Ne.symm hDF) cF cD (col_swap h3 h4 h6 h7 k)
  have nCBD : ¬ G.Col C B D := fun k => par_off h1 h2 h3 h4 h5 h6 h7 h8 h (Ne.symm hDC) cC cD (col_swap h3 h4 h6 h7 k)
  have nBFN : ¬ G.Col B F N := par_offN h1 h2 h3 h4 h5 h6 h7 h8 h9 h cF
  have nBCN : ¬ G.Col B C N := par_offN h1 h2 h3 h4 h5 h6 h7 h8 h9 h cC
  have nBNF : ¬ G.Col B N F := fun k => nBFN (col_rot (col_swap h3 h4 h6 h7 k))
  have colFD : ∀ {X : P}, G.Col F D X → G.Col A M X := fun {X} k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDF) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cF cD cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cF cD cAM_M) k
  have hF := bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9 h oD hAFD hDF
  -- a ray bq inside fbn with qbn > u(f)
  obtain ⟨R, inR, noRF, cR⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBFN lt (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hFB hNB)
  obtain ⟨-, -, -, X0, hNX0F, hX0⟩ := inR
  have hNF : N ≠ F := by
    intro e; rw [e] at nBNF; exact nBNF (Or.inl (bet_trivial h3 h4 B F))
  have cNF_N : G.Col N F N := Or.inr (Or.inl (bet_trivial h3 h4 F N))
  have cNF_F : G.Col N F F := Or.inl (bet_trivial h3 h4 N F)
  have offNF : ∀ {X Y : P}, X ≠ Y → G.Col N F X → G.Col N F Y → ¬ G.Col B X Y :=
    fun {X Y} hXY cX cY k => nBNF (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY (col3 h1 h2 h3 h4 h5 h6 h7 h8 hNF cX cY cNF_N)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hNF cX cY cNF_F) (col_rot k))))
  have colNF : ∀ {X : P}, G.Bet N X F → G.Col N F X := fun {X} hX => Or.inr (Or.inl (bs hX))
  rcases hX0 with eX | oX0
  · rw [eX] at hNX0F; exact (nBNF (Or.inr (Or.inr (bs hNX0F)))).elim
  have hX0B : X0 ≠ B := oX0.1
  have hX0F : X0 ≠ F := by intro e; rw [e] at oX0; exact noRF (out_symm oX0)
  have hX0N : X0 ≠ N := by
    intro e; rw [e] at oX0
    exact nFBD (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cR oX0))
  obtain ⟨Q, hX0QF, eQ⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 X0 F
  have hQF : Q ≠ F := by intro e; rw [e] at eQ; exact hX0F (h3 X0 F F eQ)
  have hQX0 : Q ≠ X0 := by
    intro e; rw [e] at eQ; exact hX0F (h3 X0 F X0 (cong_symm h1 h2 eQ))
  have hNQF : G.Bet N Q F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hNX0F hX0QF
  have hNX0Q : G.Bet N X0 Q := bet_inner_trans h3 h4 h6 h7 hNX0F hX0QF
  have hQN : Q ≠ N := by intro e; rw [e] at hNX0Q; exact hX0N (h6 N X0 hNX0Q).symm
  have cQ : G.Col N F Q := colNF hNQF
  have cX0 : G.Col N F X0 := colNF hNX0F
  have hQB : Q ≠ B := by
    intro e; rw [e] at hNQF; exact nBNF (Or.inr (Or.inr (bs hNQF)))
  have noQN : ¬ G.Out B Q N := fun o => offNF hQN cQ cNF_N (col_of_out h3 h4 h6 h7 o)
  have inQ : G.InAngle Q F B N := ⟨hFB, hNB, hQB, Q, bs hNQF, Or.inr (out_refl h3 h4 hQB)⟩
  have l1 : G.LtA B F D N B Q :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 cR (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 hDF) (out_refl h3 h4 hNB) oX0)
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨hNB, hQB, hX0B, X0, hNX0Q, Or.inr (out_refl h3 h4 hX0B)⟩
        (fun o => offNF (Ne.symm hQX0) cX0 cQ (col_of_out h3 h4 h6 h7 o)))
  -- it meets the ray fd at q
  obtain ⟨q, rBq, rFq⟩ := hF.2.2.2 Q inQ noQN
  have cq : G.Col A M q := by
    rcases rFq with e | o
    · rw [e]; exact cF
    · exact colFD (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o)))
  have oqQ : G.Out B q Q := by
    rcases rBq with e | o
    · exfalso; rw [e] at cq; exact nB cq
    · exact o
  have hqF : q ≠ F := by
    intro e; rw [e] at oqQ; exact offNF (Ne.symm hQF) cNF_F cQ (col_of_out h3 h4 h6 h7 oqQ)
  have oq : G.Out F q D := by
    rcases rFq with e | o
    · exact (hqF e).elim
    · exact o
  have l2 : G.LtA B F D q B N :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (offNF (Ne.symm hQN) cNF_N cQ) l1
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hNB hQB) (out_refl h3 h4 hNB) (out_refl h3 h4 hQB)
        oqQ (out_refl h3 h4 hNB))
  -- a point w beyond q
  obtain ⟨W, hFqW, eW⟩ := h4 F q F q
  have hWq : W ≠ q := by
    intro e; rw [e] at eW; exact hqF (h3 F q q (cong_symm h1 h2 eW)).symm
  have hWF : W ≠ F := by intro e; rw [e] at hFqW; exact hqF (h6 F q hFqW).symm
  have hAFq : G.Bet A F q := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oq) (bs hAFD))
  have hAqW : G.Bet A q W := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hAFq hFqW (Ne.symm hqF)
  have hqA : q ≠ A := by intro e; rw [e] at hAFq; exact hqF (e.trans (h6 A F hAFq))
  have hWA : W ≠ A := by intro e; rw [e] at hAqW; exact hqA (h6 A q hAqW).symm
  have oqM : G.Out A q M := by
    have hb : G.Bet A q D ∨ G.Bet A D q := by
      rcases oq.2.2 with hb | hb
      · exact Or.inl (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAFD hb)
      · exact Or.inr (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAFq hb)
    exact out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hqA, hDA, hb⟩ oD
  have oWM : G.Out A W M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWA, hqA, Or.inr hAqW⟩ oqM
  have cW : G.Col A M W := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oWM))
  have hq := bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9 h oWM hAqW hWq
  have oFW : G.Out F W D := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWF, hqF, Or.inr hFqW⟩ oq
  have oFDC : G.Out F D C := ⟨hDF, Ne.symm hFC, Or.inr hFCD⟩
  -- u < v cannot hold anywhere strictly between f and w
  have noUV : ∀ y, G.Bet F y W → y ≠ F → y ≠ W → G.LtA B y W y B N → False := by
    intro y hFyW hyF hyW l
    have oyD : G.Out F y D := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hyF, hWF, Or.inl hFyW⟩ oFW
    have cy : G.Col A M y := colFD (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oyD)))
    have hyB : y ≠ B := by intro e; rw [e] at cy; exact nB cy
    have first : G.Bet F y C → False := fun hFyC => by
      have hFyD : G.Bet F y D := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hFyC hFCD
      have hDy : D ≠ y := by
        intro e; rw [← e] at hFyC; exact hDC (bet_antisymm h6 h7 (bs hFCD) (bs hFyC))
      exact above y hFyC hyF (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
        (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hyB) (Ne.symm hyW)) (out_refl h3 h4 (Ne.symm hyB))
          (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hDy (Ne.symm hyW) (Ne.symm hyF) (bs hFyD) (bs hFyW))
          (out_refl h3 h4 (Ne.symm hyB)) (out_refl h3 h4 (Ne.symm hyW))) l)
    rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oyD oFDC).2.2 with hb | hb
    · exact first hb
    by_cases hCy : C = y
    · exact first (by rw [← hCy]; exact bet_trivial h3 h4 F C)
    have hACy : G.Bet A C y := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hAFC hb hFC
    have hCyW : G.Bet C y W := bet_trans_right h3 h4 h6 h7 hb hFyW
    have hAyW : G.Bet A y W := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 hACy hCyW hCy
    have hFCW : G.Bet F C W := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hb hFyW
    have hWC : W ≠ C := by intro e; rw [e] at hCyW; exact hCy (h6 C y hCyW)
    have lC := uv_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h oWM hACy hAyW hCy (Ne.symm hyW) l
    exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nCBD nBCN (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCB) hWC) (out_refl h3 h4 (Ne.symm hCB))
        (out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hDC hWC hFC (bs hFCD) (bs hFCW))
        (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 hWC)) lC) ltC
  -- compare u and v at q
  have nqBW : ¬ G.Col q B W := fun k => par_off h1 h2 h3 h4 h5 h6 h7 h8 h (Ne.symm hWq) cq cW (col_swap h3 h4 h6 h7 k)
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nqBW (par_offN h1 h2 h3 h4 h5 h6 h7 h8 h9 h cq) with l | c | l
  · exact (noUV q hFqW hqF (Ne.symm hWq) l).elim
  · exact ⟨q, W, hAqW, hWq, oWM, hq, c⟩
  obtain ⟨x, hFxq, hxF, hxq, cx⟩ := hc F q B q W q B N
    (fun k => par_off h1 h2 h3 h4 h5 h6 h7 h8 h (Ne.symm hqF) cF cq (col_rot (col_rot k))) (out_refl h3 h4 hqF) hFqW hWq
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFB) hDF) (out_refl h3 h4 (Ne.symm hFB))
      oq (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 hDF)) l2) l
  have hAxq : G.Bet A x q := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hAFq hFxq
  have hFxW : G.Bet F x W := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hFxq hFqW
  have hxW : x ≠ W := by
    intro e; rw [e] at hFxq; exact hWq (bet_antisymm h6 h7 (bs hFqW) (bs hFxq))
  exact (noUV x hFxW hxF hxW
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cx (v_decreasing h1 h2 h3 h4 h5 h6 h7 h8 h9 h hAxq oqM (Ne.symm hxq)))).elim

/-- §5 in detail: the corresponding point f and the point w lie on the ray from a0 (a, or a
point behind a) in m's direction, f before w.  Footprint: A1–A9, A11 and `AngleCont`. -/
theorem bolyai_5_detail (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hc : G.AngleCont) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ A0 F W, G.Bet A0 A M ∧ G.Bet A0 F W ∧ W ≠ F ∧ G.Out A0 W M ∧ G.BolyaiPar B N F W ∧
      G.CongA B F W F B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1
  obtain ⟨C, D, E, oC, hACD, hDC, hE, hECD, hEC, ltC, ltE⟩ := bolyai_5_ends h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h
  have hCA : C ≠ A := oC.1
  have hDA : D ≠ A := by intro e; rw [e] at hACD; exact hCA (h6 A C hACD).symm
  have oD : G.Out A D M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hDA, hCA, Or.inr hACD⟩ oC
  -- start from e when e is behind a
  obtain ⟨A', h', oD', hA'EC, hA'CD, hA'AM⟩ : ∃ A', G.BolyaiPar B N A' M ∧ G.Out A' D M ∧
      G.Bet A' E C ∧ G.Bet A' C D ∧ G.Bet A' A M := by
    by_cases hEA : E = A
    · refine ⟨A, h, oD, ?_, hACD, bet_trivial_left h3 h4 h6 h7 A M⟩
      rw [hEA]; exact bet_trivial_left h3 h4 h6 h7 A C
    rcases hE with hb | hb
    · have hEAM : G.Bet E A M := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oC (bs hb))
      have hEM : E ≠ M := by intro e; rw [e] at hEAM; exact hAM (h6 M A hEAM).symm
      have oECM : G.Out E C M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨Ne.symm hEA, Ne.symm hEC, Or.inl hb⟩)
        ⟨Ne.symm hEA, Ne.symm hEM, Or.inl hEAM⟩
      have hDE : D ≠ E := by intro e; rw [e] at hECD; exact hEC (h6 E C hECD)
      exact ⟨E, bolyai_par_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h hEAM hEA,
        out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hDE, Ne.symm hEC, Or.inr hECD⟩ oECM, bet_trivial_left h3 h4 h6 h7 E C, hECD,
        hEAM⟩
    · exact ⟨A, h, oD, hb, hACD, bet_trivial_left h3 h4 h6 h7 A M⟩
  obtain ⟨F, hEFC, below, above⟩ := bolyai_5_cut h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h' oD' hA'EC hA'CD hDC ltC ltE
  have hA'FC : G.Bet A' F C := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hA'EC hEFC
  have hA'FD : G.Bet A' F D := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hA'FC hA'CD
  have hDF : D ≠ F := by
    intro e; rw [e] at hA'CD
    exact hDC (e.trans (bet_antisymm h6 h7 (bs hA'FC) (bs hA'CD)).symm)
  have hA'M : A' ≠ M := ne_of_not_col h3 h4 h6 h7 h'.1
  have cD' : G.Col A' M D := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oD'))
  have cF' : G.Col A' M F :=
    col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hA'M (Or.inr (Or.inl (bet_trivial h3 h4 M A'))) cD' hA'FD
  have nFBD : ¬ G.Col F B D := fun k =>
    par_off h1 h2 h3 h4 h5 h6 h7 h8 h' (Ne.symm hDF) cF' cD' (col_swap h3 h4 h6 h7 k)
  have nBFN : ¬ G.Col B F N := par_offN h1 h2 h3 h4 h5 h6 h7 h8 h9 h' cF'
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nFBD nBFN with l | c | l
  · by_cases hFC : F = C
    · exfalso; rw [hFC] at l nFBD nBFN; exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nFBD nBFN l ltC
    obtain ⟨F', W, hb, hne, oW, p, a⟩ := bolyai_5_not_uv h1 h2 h3 h4 h5 h6 h7 h8 h9 hc h' oD' hA'FC hA'CD hDC hFC above ltC l
    exact ⟨A', F', W, hA'AM, hb, hne, oW, p, a⟩
  · exact ⟨A', F, D, hA'AM, hA'FD, hDF, oD', bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9 h' oD' hA'FD hDF, c⟩
  · by_cases hEF : E = F
    · exfalso; rw [← hEF] at l nFBD nBFN; exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nFBD nBFN ltE l
    exact (bolyai_5_not_vu h1 h2 h3 h4 h5 h6 h7 h8 h9 hc h' oD' (bet_inner_trans h3 h4 h6 h7 hA'EC hEFC) hA'FD hDF hEF
      below l).elim

/-- **Bolyai, Appendix §5** ("Si bn ∥ am, datur in am tale f, ut fm ≃ bn"): if bn ∥ am, there
is a point f on the line am with bfm ≡ fbn — f and b are corresponding points, the ray from f
being again parallel to bn.  From the two ends (§4 and the isosceles step), the Dedekind cut
(A11), and the continuity of the sliding angle (`AngleCont`), which rules out a jump at the
cut.  Footprint: A1–A9, A11 and `AngleCont`. -/
theorem bolyai_5 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hc : G.AngleCont) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ F W, G.Col A M F ∧ G.BolyaiPar B N F W ∧ G.CongA B F W F B N := by
  obtain ⟨A0, F, W, hA0, hF, -, oW, p, c⟩ := bolyai_5_detail h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hc h
  have hA0M : A0 ≠ M := Ne.symm oW.2.1
  have cA0 : G.Col A0 M A0 := Or.inr (Or.inl (bet_trivial h3 h4 M A0))
  have cW : G.Col A0 M W := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oW))
  exact ⟨F, W, col3 h1 h2 h3 h4 h5 h6 h7 h8 hA0M (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 hA0)))
    (Or.inl (bet_trivial h3 h4 A0 M)) (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hA0M cA0 cW hF), p, c⟩

/-- **Bolyai, Appendix §6** ("Si fm ≃ bn, erit … mfbn ≡ nbfm"): if bn ∥ fw and bfw ≡ fbn
(f, b corresponding points), then also fw ∥ bn — the figure is the same seen from f.
A ray fp inside bfw: copy bfp at b inside fbn; that ray meets fw at x (bn ∥ fw); cut fx' ≡ bx
on fp; the triangles fbx' and bfx have equal sides, so fbx' ≡ bfx ≡ fbn, and x' lies on bn.
Footprint: A1–A9 (no continuity). -/
theorem bolyai_6 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {B F N W : P} (h : G.BolyaiPar B N F W)
    (c : G.CongA B F W F B N) : G.BolyaiPar F W B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨-, osNW⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nB := h.1
  have hFW : F ≠ W := ne_of_not_col h3 h4 h6 h7 nB
  have hFB : F ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 W B)))
  have nFBW : ¬ G.Col F B W := fun k => nB (col_rot (col_swap h3 h4 h6 h7 k))
  have hWB : W ≠ B := by
    intro e; rw [e] at nFBW; exact nFBW (Or.inl (bet_trivial h3 h4 F B))
  have cFB_B : G.Col F B B := Or.inl (bet_trivial h3 h4 F B)
  have cFB_F : G.Col F B F := Or.inr (Or.inl (bet_trivial h3 h4 B F))
  refine ⟨fun k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k (Or.inr (Or.inl (bet_trivial h3 h4 W F))),
    Ne.symm hFW, fun ⟨X, r1, r2⟩ => h.2.2.1 ⟨X, r2, r1⟩, ?_⟩
  intro Pp hin hno
  by_cases oB : G.Out F B Pp
  · exact ⟨B, Or.inr oB, Or.inl rfl⟩
  -- p is on w's side of the line fb
  have osW : G.OS F B W Pp := by
    obtain ⟨-, -, -, X0, hBX0W, hX0⟩ := hin
    rcases hX0 with e | o
    · rw [e] at hBX0W; exact (nFBW (Or.inr (Or.inr (bs hBX0W)))).elim
    have hX0B : X0 ≠ B := by intro e; rw [e] at o; exact oB o
    exact os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nFBW) cFB_B ⟨hWB, hX0B, Or.inr hBX0W⟩) cFB_F o
  -- copy bfp at b and let it meet fw
  obtain ⟨P', inP', noP', cP'⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFBW (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 hin hno) c
  obtain ⟨X, rBX, rFX⟩ := h.2.2.2 P' inP' noP'
  have hXB : X ≠ B := by intro e; rw [e] at rFX; exact nB (colray rFX)
  have oBX : G.Out B X P' := by
    rcases rBX with e | o
    · exact (hXB e).elim
    · exact o
  have hXF : X ≠ F := by
    intro e; rw [e] at oBX; exact oB (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cP' oBX)
  have oFX : G.Out F X W := by
    rcases rFX with e | o
    · exact (hXF e).elim
    · exact o
  -- x' on fp with fx' ≡ bx
  obtain ⟨X', oX', eX'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hin.2.2.1 (Ne.symm hXB)
  have osX' : G.OS F B W X' := os_out h1 h2 h3 h4 h5 h6 h7 h8 osW cFB_F (out_symm oX')
  have nX' : ¬ G.Col F B X' := by obtain ⟨_, -, t2⟩ := osX'; exact t2.1
  have hX'B : X' ≠ B := by intro e; rw [e] at nX'; exact nX' cFB_B
  have e1 : G.Cong B X' F X := by
    obtain ⟨-, -, -, -, k⟩ := cP'
    exact k B X' F X (out_refl h3 h4 (Ne.symm hFB)) oX' (out_refl h3 h4 hFB) oBX
      (cong_right_comm h1 h2 (cong_refl h1 h2 F B)) eX'
  have c2 : G.CongA F B X' B F X :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hFB) (out_refl h3 h4 hX'B) (out_refl h3 h4 (Ne.symm hFB))
      (out_refl h3 h4 hXF) (cong_right_comm h1 h2 (cong_refl h1 h2 B F)) e1 eX'
  have c3 : G.CongA F B X' F B N :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFB) (Ne.symm hFW)) (out_refl h3 h4 (Ne.symm hFB)) oFX
        (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 (Ne.symm hFW))) c)
  have os' : G.OS B F X' N :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFB) (Or.inl (bet_trivial h3 h4 B F)) (Or.inr (Or.inl (bet_trivial h3 h4 F B)))
      hFB (os_symm (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osNW osX'))
  exact ⟨X', Or.inr oX', Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 c3 os')⟩

/-- §2 both ways in one: the parallel may start from any point y of its own line before r.
Footprint: A1–A9 and A11. -/
theorem bolyai_par_src (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {X Y R C Q : P}
    (h : G.BolyaiPar X R C Q) (hY : G.Bet X Y R ∨ G.Bet Y X R) (hYR : Y ≠ R) :
    G.BolyaiPar Y R C Q := by
  by_cases hYX : Y = X
  · rw [hYX]; exact h
  rcases hY with hb | hb
  · exact bolyai_2a h1 h2 h3 h4 h5 h6 h7 h8 h hb hYX hYR
  · exact bolyai_2b h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h hb hYX

/-- An acute angle: smaller than a right angle. -/
abbrev Acute (G : Tarski P) (A B C : P) : Prop :=
  ∃ X Y Z, G.Per X Y Z ∧ X ≠ Y ∧ Z ≠ Y ∧ G.LtA A B C X Y Z

/-- In a right triangle the angle at a non-right vertex is smaller than the right angle (by the
exterior-angle theorem).  Footprint: A1–A8. -/
theorem per_acute (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A F C : P} (hper : G.Per A F C) (hAF : A ≠ F) (hCF : C ≠ F) :
    G.LtA A C F A F C := by
  have nAFC : ¬ G.Col A F C := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hper k with e | e
    · exact hAF e
    · exact hCF e
  have nACF : ¬ G.Col A C F := fun k => nAFC (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  obtain ⟨C', mC, eC⟩ := hper
  have hC'F : C' ≠ F := by intro e; rw [e] at mC; exact hCF (h3 C F F mC.2)
  have right : G.CongA A F C A F C' :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAF) (out_refl h3 h4 hCF) (out_refl h3 h4 hAF)
      (out_refl h3 h4 hC'F) (cong_refl h1 h2 F A) (cong_left_comm h1 h2 mC.2) eC
  have nFAC' : ¬ G.Col F A C' := fun k =>
    nAFC (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hC'F)
      (Or.inr (Or.inl (bet_trivial h3 h4 C' F))) (Or.inr (Or.inr mC.1))
      (col_rot (col_swap h3 h4 h6 h7 k)))))
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFAC'
    (exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nACF mC.1 hC'F) (conga_symm h1 h2 right)

/-- **Bolyai §9, "AF falls inside ∠ACE"**: if ∠ace is acute, the foot f of the perpendicular
from a to the line ce lies on the ray ce (f ≠ c).  At c the angle would be right; behind c it
would be obtuse (the supplement of the acute angle acf).  Footprint: A1–A9. -/
theorem acute_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A C E : P} (nACE : ¬ G.Col A C E)
    (ac : G.Acute A C E) : ∃ F, G.Out C F E ∧ G.Per A F C := by
  have hAC : A ≠ C := by intro e; rw [e] at nACE; exact nACE (Or.inl (bet_trivial_left h3 h4 h6 h7 C E))
  have hEC : E ≠ C := by intro e; rw [e] at nACE; exact nACE (Or.inl (bet_trivial h3 h4 A C))
  have nCEA : ¬ G.Col C E A := fun k => nACE (col_rot (col_rot k))
  have nCAE : ¬ G.Col C A E := fun k => nACE (col_swap h3 h4 h6 h7 k)
  obtain ⟨X, Y, Z, pXYZ, hXY, hZY, lt⟩ := ac
  have nYXZ : ¬ G.Col Y X Z := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pXYZ (col_swap h3 h4 h6 h7 k) with e | e
    · exact hXY e
    · exact hZY e
  obtain ⟨F, cF, pF⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nCEA
  have pAFC : G.Per A F C :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (pF C (Or.inr (Or.inl (bet_trivial h3 h4 E C))))
  have hAF : A ≠ F := by intro e; rw [← e] at cF; exact nCEA cF
  by_cases hFC : F = C
  · exfalso
    have pACE : G.Per A C E := by
      have := pF E (Or.inl (bet_trivial h3 h4 C E)); rw [hFC] at this
      exact per_symm h1 h2 h3 h4 h5 h6 h7 this
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nYXZ lt
      (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hAC hEC hXY hZY pACE pXYZ)
  rcases bet_or_out h3 h4 h6 h7 hFC hEC (col_rot (col_rot cF)) with hb | o
  · exfalso
    have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
    have nCFA : ¬ G.Col C F A := fun k =>
      nCEA (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFC) (Or.inr (Or.inl (bet_trivial h3 h4 F C)))
        (Or.inr (Or.inr (bs hb))) k)
    have nAFC : ¬ G.Col A F C := fun k => nCFA (col_rot (col_rot (col_swap h3 h4 h6 h7 k)))
    have nFAC : ¬ G.Col F A C := fun k => nAFC (col_swap h3 h4 h6 h7 k)
    have la := per_acute h1 h2 h3 h4 h5 h6 h7 h8 pAFC hAF (Ne.symm hFC)
    have l1 : G.LtA F C A X Y Z :=
      lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFAC
        (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hFC hAC) la)
        (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hAF (Ne.symm hFC) hXY hZY pAFC pXYZ)
    obtain ⟨Xs, mX⟩ := reflect_exists h1 h2 h4 Y X
    have hXsY : Xs ≠ Y := by intro e; rw [e] at mX; exact hXY (h3 X Y Y mX.2)
    have l2 := lta_supp h1 h2 h3 h4 h5 h6 h7 h8 nCFA l1 hb hEC mX.1 hXsY
    have pXs : G.Per Xs Y Z := per_col h1 h2 h3 h4 h5 h6 h7 pXYZ hXY (Or.inr (Or.inr (bs mX.1)))
    have nYXsZ : ¬ G.Col Y Xs Z := fun k => by
      rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pXs (col_swap h3 h4 h6 h7 k) with e | e
      · exact hXsY e
      · exact hZY e
    have l3 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nYXZ lt
      (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hXY hZY hXsY hZY pXYZ pXs)
    have l4 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nCEA l2
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hEC hAC)
    exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nCAE nYXsZ l3 l4
  · exact ⟨F, o, pAFC⟩

/-! ### §5 without continuity: the incenter of the asymptotic triangle

Bolyai proves §5 by sliding an angle along am (`AngleCont`).  A proof needing no continuity:
the bisectors of the angles at a and b of the asymptotic triangle a b ω meet at a point o (the
bisector from b meets am because bn ∥ am, and then the bisector from a crosses the segment);
o is equally far from am and bn (reflection in each bisector), so the perpendicular bisector of
the two feet is a line whose reflection swaps am and bn, and the image f of b corresponds to b.
Footprint of the lemmas below: A1–A9. -/

/-- A line reflection keeps collinearity.  Footprint: A1–A8. -/
theorem reflectL_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A A' B B' C C' : P} (hUV : U ≠ V) (hA : G.ReflectL U V A A')
    (hB : G.ReflectL U V B B') (hC : G.ReflectL U V C C') (h : G.Col A B C) :
    G.Col A' B' C' := by
  rcases h with k | k | k
  · exact Or.inl (reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV hA hB hC k)
  · exact Or.inr (Or.inl (reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV hB hC hA k))
  · exact Or.inr (Or.inr (reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV hC hA hB k))

/-- A line reflection keeps rays.  Footprint: A1–A8. -/
theorem reflectL_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V O O' A A' B B' : P} (hUV : U ≠ V) (hO : G.ReflectL U V O O')
    (hA : G.ReflectL U V A A') (hB : G.ReflectL U V B B') (h : G.Out O A B) :
    G.Out O' A' B' := by
  obtain ⟨hAO, hBO, hb⟩ := h
  have ne : ∀ {X X' : P}, G.ReflectL U V X X' → X ≠ O → X' ≠ O' := fun {X X'} hX hXO e => by
    have c := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV hO hX
    rw [e] at c
    exact hXO (h3 O X O' c).symm
  refine ⟨ne hA hAO, ne hB hBO, ?_⟩
  rcases hb with k | k
  · exact Or.inl (reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV hO hA hB k)
  · exact Or.inr (reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV hO hB hA k)

/-- A point of the axis is its own mirror image.  Footprint: A1–A8. -/
theorem reflectL_self (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V X : P} (hX : G.Col U V X) : G.ReflectL U V X X := by
  obtain ⟨X', r⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V X
  have e := reflectL_of_col h1 h2 h3 hX r
  rw [e] at r; exact r

/-- **The angle bisector as a mirror**: for an angle bac there are c' on the ray ac with
ac' ≡ ab and the midpoint k of bc'; the reflection in the line ak swaps b and c', and akb is
right.  Footprint: A1–A8. -/
theorem bisect_refl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C : P} (nC : ¬ G.Col B A C) :
    ∃ K C', G.Out A C' C ∧ G.Midpoint K B C' ∧ K ≠ A ∧ G.ReflectL A K B C' ∧ G.Per A K B := by
  have hBA : B ≠ A := by
    intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial_left h3 h4 h6 h7 A C))
  have hCA : C ≠ A := by intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial h3 h4 B A))
  obtain ⟨C', oC', eC'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hCA (Ne.symm hBA)
  obtain ⟨K, mK⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 B C'
  have eAB : G.Cong A B A C' := cong_symm h1 h2 eC'
  have hKA : K ≠ A := by
    intro e; rw [e] at mK
    exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oC'.1) (Or.inr (Or.inr mK.1))
      (Or.inr (Or.inl (bet_trivial h3 h4 C' A))) (col_of_out h3 h4 h6 h7 oC'))
  refine ⟨K, C', oC', mK, hKA, ⟨K, Or.inl (bet_trivial h3 h4 A K), mK, fun W hW =>
    l4_17 h1 h2 h3 h4 h5 h6 h7 hW (Ne.symm hKA) eAB (cong_left_comm h1 h2 mK.2)⟩, ⟨C', mK, eAB⟩⟩

/-- **A point of the bisector is equally far from both arms**: o on the bisector ray ak of bac
(as built by `bisect_refl`), p the foot of o on ab.  Then p lies on the ray ab (the angle oab is
acute), and the mirror image q of p in ak is the foot of o on ac, on the ray ac, with
op ≡ oq.  Footprint: A1–A9. -/
theorem bisect_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C K C' O Pf : P} (nC : ¬ G.Col B A C)
    (oC' : G.Out A C' C) (hKA : K ≠ A) (rK : G.ReflectL A K B C') (pK : G.Per A K B)
    (oO : G.Out A O K) (nO : ¬ G.Col A B O) (cP : G.Col A B Pf)
    (pP : ∀ Y, G.Col A B Y → G.Per Y Pf O) :
    G.Out A Pf B ∧ ∃ Q, G.Out A Q C ∧ G.Col A C Q ∧ (∀ Y, G.Col A C Y → G.Per Y Q O) ∧
      G.Cong O Pf O Q := by
  have hAK : A ≠ K := Ne.symm hKA
  have hBA : B ≠ A := by
    intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial_left h3 h4 h6 h7 A C))
  have hKB : K ≠ B := by
    intro e; rw [e] at oO; exact nO (col_of_out h3 h4 h6 h7 (out_symm oO))
  have lt : G.LtA B A K B K A :=
    per_acute h1 h2 h3 h4 h5 h6 h7 h8 (per_symm h1 h2 h3 h4 h5 h6 h7 pK) (Ne.symm hKB) hAK
  have c : G.CongA O A B B A K :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hKA hBA) oO
      (out_refl h3 h4 hBA) (out_refl h3 h4 hBA) (out_refl h3 h4 hKA)
  have ac : G.Acute O A B :=
    ⟨B, K, A, per_symm h1 h2 h3 h4 h5 h6 h7 pK, Ne.symm hKB, hAK,
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c lt⟩
  obtain ⟨F0, oF0, pF0⟩ := acute_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nO (col_rot k)) ac
  have cAB_A : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cF0 : G.Col A B F0 :=
    col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 oF0)))
  have eP : Pf = F0 :=
    per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pP F0 cF0))
      (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7
        (per_symm h1 h2 h3 h4 h5 h6 h7 pF0) (Ne.symm oF0.1)
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hBA) cF0 cAB_A cP)))
  rw [← eP] at oF0
  have rO : G.ReflectL A K O O :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (col_of_out h3 h4 h6 h7 (out_symm oO))
  have rA : G.ReflectL A K A A :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr (Or.inl (bet_trivial h3 h4 K A)))
  obtain ⟨Q, rP⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 A K Pf
  have oQ : G.Out A Q C :=
    out_trans h1 h2 h3 h4 h5 h6 h7 h8 (reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hAK rA rP rK oF0) oC'
  have rK' : G.ReflectL A K C' B := reflectL_symm h1 h2 h3 h4 h6 h7 rK
  have hCA : C ≠ A := oC'.2.1
  have cAC_A : G.Col A C A := Or.inr (Or.inl (bet_trivial h3 h4 C A))
  have cAC_C' : G.Col A C C' := col_of_out h3 h4 h6 h7 (out_symm oC')
  refine ⟨oF0, Q, oQ, col_of_out h3 h4 h6 h7 (out_symm oQ), fun Y hY => ?_,
    l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hAK rO rP⟩
  obtain ⟨Y', rY⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 A K Y
  have cY : G.Col A C' Y := col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCA) cAC_A cAC_C' hY
  have cY' : G.Col A B Y' := reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hAK rA rK' rY cY
  exact reflectL_per h1 h2 h3 h4 h5 h6 h7 h8 hAK (reflectL_symm h1 h2 h3 h4 h6 h7 rY) rP rO (pP Y' cY')

/-- **The perpendicular bisector as a mirror**: if o is equally far from q and r, there is a
line through o whose reflection swaps q and r.  Footprint: A1–A9. -/
theorem perp_bisect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {Q R O : P} (hQR : Q ≠ R) (e : G.Cong O Q O R) :
    ∃ U V, U ≠ V ∧ G.Col U V O ∧ G.ReflectL U V Q R := by
  obtain ⟨K, mK⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 Q R
  have hKQ : K ≠ Q := by
    intro e'; rw [e'] at mK; exact hQR (eq_of_cong_null h1 h2 h3 mK.2)
  obtain ⟨C, nC⟩ := not_col_exists h1 h2 h3 h4 h5 h6 h7 h8 hKQ
  obtain ⟨T, pT, osT⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nC
  have hTK : T ≠ K := by
    intro e'; rw [e'] at osT
    obtain ⟨_, _, t⟩ := osT
    exact t.1 (Or.inr (Or.inl (bet_trivial h3 h4 Q K)))
  have eK : G.Cong K Q K R := cong_left_comm h1 h2 mK.2
  have pO : G.Per O K Q := ⟨R, mK, e⟩
  have pT' : G.Per T K Q := per_symm h1 h2 h3 h4 h5 h6 h7 pT
  have cO : G.Col K T O :=
    col_swap h3 h4 h6 h7 (col_rot (per_per_col h1 h2 h3 h5 h6 h9 pO pT' hKQ))
  have eT : G.Cong T Q T R := by
    obtain ⟨R', mR', eR'⟩ := pT'
    have := reflect_unique h1 h2 h3 h5 mK mR'
    rw [this]; exact eR'
  exact ⟨K, T, Ne.symm hTK, cO, K, Or.inr (Or.inl (bet_trivial h3 h4 T K)), mK, fun W hW =>
    l4_17 h1 h2 h3 h4 h5 h6 h7 hW (Ne.symm hTK) eK eT⟩

/-- **The incenter of the asymptotic triangle a b ω** (bn ∥ am): a point o with feet q on the
ray am and r on the ray bn, oq ≡ or.  The bisector of abn meets the ray am at x (bn ∥ am); the
bisector of bam crosses the segment bx at o (crossbar); `bisect_foot` at a and at b, from the
common foot p on ab.  Footprint: A1–A9. -/
theorem incenter (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N : P} (h : G.BolyaiPar B N A M) :
    ∃ O Q R, G.Out A Q M ∧ (∀ Y, G.Col A M Y → G.Per Y Q O) ∧ G.Out B R N ∧
      (∀ Y, G.Col B N Y → G.Per Y R O) ∧ G.Cong O Q O R ∧ O ≠ Q ∧ O ≠ R := by
  have nB : ¬ G.Col A M B := h.1
  obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nBAM : ¬ G.Col B A M := fun k => nB (col_rot k)
  obtain ⟨K1, M', oM', mK1, hK1A, rK1, pK1⟩ := bisect_refl h1 h2 h3 h4 h5 h6 h7 h8 nBAM
  obtain ⟨K2, N', oN', mK2, hK2B, rK2, pK2⟩ := bisect_refl h1 h2 h3 h4 h5 h6 h7 h8 nABN
  have hM'A : M' ≠ A := oM'.1
  have hN'B : N' ≠ B := oN'.1
  -- m' is off ab, n' is off ba
  have nABM' : ¬ G.Col A B M' := fun k =>
    nBAM (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hM'A) (col_rot (col_swap h3 h4 h6 h7 k))
      (Or.inr (Or.inl (bet_trivial h3 h4 M' A))) (col_of_out h3 h4 h6 h7 oM'))
  have nBAN' : ¬ G.Col B A N' := fun k =>
    nABN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hN'B) (col_rot (col_swap h3 h4 h6 h7 k))
      (Or.inr (Or.inl (bet_trivial h3 h4 N' B))) (col_of_out h3 h4 h6 h7 oN'))
  -- k1 is off ab, k2 is off ba
  have hK1B : K1 ≠ B := by
    intro e; rw [e] at mK1
    exact nABM' (by rw [eq_of_cong_null h1 h2 h3 mK1.2]; exact Or.inl (bet_trivial h3 h4 A M'))
  have hK2A : K2 ≠ A := by
    intro e; rw [e] at mK2
    exact nBAN' (by rw [eq_of_cong_null h1 h2 h3 mK2.2]; exact Or.inl (bet_trivial h3 h4 B N'))
  have nK1 : ¬ G.Col A B K1 := fun k =>
    nABM' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hK1B) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 K1 B))) (Or.inl mK1.1))
  have nK2 : ¬ G.Col B A K2 := fun k =>
    nBAN' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hK2A) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 K2 A))) (Or.inl mK2.1))
  -- the bisector from b meets the ray am
  have inK2 : G.InAngle K2 A B N :=
    inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nBAN'
      ⟨hAB, hN'B, hK2B, K2, mK2.1, Or.inr (out_refl h3 h4 hK2B)⟩ oN'
  have noK2 : ¬ G.Out B K2 N := fun o => by
    have hBN : B ≠ N := Ne.symm o.2.1
    have hK2N' : K2 ≠ N' := by
      intro e; rw [e] at mK2
      exact nBAN' (by rw [h3 A N' N' mK2.2]; exact Or.inl (bet_trivial h3 h4 B N'))
    have cK2 : G.Col B N K2 := col_of_out h3 h4 h6 h7 (out_symm o)
    have cN' : G.Col B N N' := col_of_out h3 h4 h6 h7 (out_symm oN')
    have cB : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
    have cN : G.Col B N N := Or.inl (bet_trivial h3 h4 B N)
    exact nABN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hK2N'
      (Or.inr (Or.inr mK2.1))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cK2 cN' cB)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cK2 cN' cN))
  obtain ⟨X, rBX, rAX⟩ := h.2.2.2 K2 inK2 noK2
  have hXB : X ≠ B := by
    intro e; rw [e] at rAX
    rcases rAX with e' | o
    · exact hAB e'.symm
    · exact nB (col_of_out h3 h4 h6 h7 (out_symm o))
  have oBX : G.Out B X K2 := by
    rcases rBX with e | o
    · exact (hXB e).elim
    · exact o
  have hXA : X ≠ A := by
    intro e; rw [e] at oBX; exact nK2 (col_of_out h3 h4 h6 h7 oBX)
  have oAX : G.Out A X M := by
    rcases rAX with e | o
    · exact (hXA e).elim
    · exact o
  -- the bisector from a crosses bx at o
  have inK1 : G.InAngle K1 B A X :=
    inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nABM'
      ⟨Ne.symm hAB, hM'A, hK1A, K1, mK1.1, Or.inr (out_refl h3 h4 hK1A)⟩
      (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oM' (out_symm oAX))
  obtain ⟨-, -, -, O, bBOX, hO⟩ := inK1
  have oO1 : G.Out A O K1 := by
    rcases hO with e | o
    · exfalso; rw [e] at bBOX
      exact nBAM (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (Or.inr (Or.inr bBOX))
        (Or.inr (Or.inl (bet_trivial h3 h4 X A))) (col_of_out h3 h4 h6 h7 oAX))
    · exact o
  have nO : ¬ G.Col A B O := fun k =>
    nK1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oO1.1) (Or.inr (Or.inl (bet_trivial h3 h4 O A)))
      (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (col_of_out h3 h4 h6 h7 oO1))
  have hOB : O ≠ B := by intro e; rw [e] at nO; exact nO (Or.inl (bet_trivial h3 h4 A B))
  have oO2 : G.Out B O K2 := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hOB, hXB, Or.inl bBOX⟩ oBX
  have nO' : ¬ G.Col B A O := fun k => nO (col_swap h3 h4 h6 h7 k)
  obtain ⟨Pf, cP, pP⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nO
  obtain ⟨-, Q, oQ, -, pQ, eQ⟩ :=
    bisect_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nBAM oM' hK1A rK1 pK1 oO1 nO cP pP
  obtain ⟨-, R, oR, -, pR, eR⟩ :=
    bisect_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nABN oN' hK2B rK2 pK2 oO2 nO'
      (col_swap h3 h4 h6 h7 cP) (fun Y hY => pP Y (col_swap h3 h4 h6 h7 hY))
  have hOP : O ≠ Pf := by intro e; rw [← e] at cP; exact nO cP
  refine ⟨O, Q, R, oQ, pQ, oR, pR, cong_trans h1 h2 (cong_symm h1 h2 eQ) eR, ?_, ?_⟩
  · intro e; rw [← e] at eQ; exact hOP (h3 O Pf O eQ)
  · intro e; rw [← e] at eR; exact hOP (h3 O Pf O eR)

/-- **Bolyai, Appendix §5, without continuity**: if bn ∥ am, there is a point f on the line am
corresponding to b — the ray fw (w ahead on am) is parallel to bn and bfw ≡ fbn — in the shape
of `bolyai_5_detail`.  The incenter o of a b ω has feet q on am and r on bn with oq ≡ or; the
reflection in the perpendicular bisector of qr fixes o and swaps q and r, so it takes the
perpendicular to or at r (the line bn) to the perpendicular to oq at q (the line am): f, the
image of b, lies on am, and the triangles fbr and bfq have equal sides.  f is behind q, as b is
behind r: otherwise bf would cross the line qr, and both bf and qr, being perpendicular to the
mirror, would be one line through b — impossible, the lines bn and am being disjoint.
Footprint: A1–A9 and A11 (no `AngleCont`). -/
theorem corr_point_detail (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ A0 F W, G.Bet A0 A M ∧ G.Bet A0 F W ∧ W ≠ F ∧ G.Out A0 W M ∧ G.BolyaiPar B N F W ∧
      G.CongA B F W F B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nB : ¬ G.Col A M B := h.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  obtain ⟨O, Q, R, oQ, pQ, oR, pR, eQR, hOQ, -⟩ := incenter h1 h2 h3 h4 h5 h6 h7 h8 h9 h
  have cQ : G.Col A M Q := col_of_out h3 h4 h6 h7 (out_symm oQ)
  have cR : G.Col B N R := col_of_out h3 h4 h6 h7 (out_symm oR)
  have nR : ¬ G.Col A M R := bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h cR
  have hQR : Q ≠ R := by intro e; rw [e] at cQ; exact nR cQ
  have hQA : Q ≠ A := oQ.1
  have hRB : R ≠ B := oR.1
  -- the mirror
  obtain ⟨U, V, hUV, cO, rQ⟩ := perp_bisect h1 h2 h3 h4 h5 h6 h7 h8 h9 hQR eQR
  have rO : G.ReflectL U V O O := reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 cO
  have rR : G.ReflectL U V R Q := reflectL_symm h1 h2 h3 h4 h6 h7 rQ
  obtain ⟨F, rB⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V B
  have rF : G.ReflectL U V F B := reflectL_symm h1 h2 h3 h4 h6 h7 rB
  -- f lies on am
  have pBRO : G.Per B R O := pR B (Or.inr (Or.inl (bet_trivial h3 h4 N B)))
  have pFQO : G.Per F Q O := reflectL_per h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rR rO pBRO
  have pAQO : G.Per A Q O := pQ A (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have cFAQ : G.Col F A Q := per_per_col h1 h2 h3 h5 h6 h9 pFQO pAQO (Ne.symm hOQ)
  have cF : G.Col A M F :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQA) (Or.inr (Or.inl (bet_trivial h3 h4 Q A)))
      (col_of_out h3 h4 h6 h7 oQ) (col_rot cFAQ)
  have hFB : F ≠ B := by intro e; rw [e] at cF; exact nB cF
  have cBRFQ : G.Cong B R F Q := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rR
  have cFRBQ : G.Cong F R B Q := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rF rR
  have hFQ : F ≠ Q := by intro e; rw [e] at cBRFQ; exact hRB (h3 B R Q cBRFQ).symm
  -- d ahead of q on am, n2 ahead of r on bn, and rn2 ∥ qd
  obtain ⟨D, hAQD, eD⟩ := h4 A Q A Q
  have hDQ : D ≠ Q := by
    intro e; rw [e] at eD; exact hQA (eq_of_cong_null h1 h2 h3 eD).symm
  have hDA : D ≠ A := by intro e; rw [e] at hAQD; exact hQA (h6 A Q hAQD).symm
  have oD : G.Out A D M := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hDA, hQA, Or.inr hAQD⟩ oQ
  obtain ⟨N2, hBRN2, eN2⟩ := h4 B R B R
  have hN2R : N2 ≠ R := by
    intro e; rw [e] at eN2; exact hRB (eq_of_cong_null h1 h2 h3 eN2).symm
  have hN2B : N2 ≠ B := by intro e; rw [e] at hBRN2; exact hRB (h6 B R hBRN2).symm
  have oN2 : G.Out B N N2 :=
    out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oR) ⟨hRB, hN2B, Or.inl hBRN2⟩
  have p3 : G.BolyaiPar R N2 Q D :=
    bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9
      (bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 h oN2)
        (Or.inl hBRN2) (Ne.symm hN2R)) oD hAQD hDQ
  obtain ⟨nQRN2, os1⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 p3
  -- b and f are off the line qr
  have nB' : ¬ G.Col Q R B := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hRB) (Or.inr (Or.inl (bet_trivial h3 h4 R B)))
        (col_of_out h3 h4 h6 h7 oR) (col_swap h3 h4 h6 h7 (col_rot k))) cQ
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have nF' : ¬ G.Col Q R F := fun k =>
    nR (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFQ)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cQ cF cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cQ cF cAM_M)
      (col_swap h3 h4 h6 h7 (col_rot (col_rot k))))
  have cQRZ : ∀ {Z : P}, G.Col Q R Z → G.Col Q Z R := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  -- b and f are not on opposite sides of qr
  have nts : ¬ G.TS Q R B F := by
    rintro ⟨-, -, Z, cZ, bZ⟩
    obtain ⟨Z', rZ⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V Z
    have bZ' : G.Bet F Z' B := reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rZ rF bZ
    have cZ' : G.Col R Q Z' := reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hUV rQ rR rZ cZ
    have hBF : B ≠ F := Ne.symm hFB
    by_cases hZZ : Z = Z'
    · rw [← hZZ] at rZ
      have mBF : G.Midpoint Z B F :=
        ⟨bZ, cong_left_comm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rZ rB)⟩
      have mQR : G.Midpoint Z Q R := by
        rcases l7_20 h1 h2 h3 h4 h5 h6 h7 (cQRZ cZ) (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rZ rQ) with e | m
        · exact (hQR e).elim
        · exact m
      obtain ⟨W, cW, hWZ⟩ : ∃ W, G.Col U V W ∧ W ≠ Z := by
        by_cases hU : U = Z
        · exact ⟨V, Or.inl (bet_trivial h3 h4 U V), fun e => hUV (hU.trans e.symm)⟩
        · exact ⟨U, Or.inr (Or.inl (bet_trivial h3 h4 V U)), hU⟩
      have eWB : G.Cong W B W F := by obtain ⟨_, _, _, k⟩ := rB; exact k W cW
      have eWQ : G.Cong W Q W R := by obtain ⟨_, _, _, k⟩ := rQ; exact k W cW
      have pB : G.Per B Z W := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨F, mBF, eWB⟩
      have pQ' : G.Per Q Z W := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨R, mQR, eWQ⟩
      have cBQZ : G.Col B Q Z := per_per_col h1 h2 h3 h5 h6 h9 pB pQ' (Ne.symm hWZ)
      have hZQ : Z ≠ Q := by
        intro e; rw [e] at mQR; exact hQR (eq_of_cong_null h1 h2 h3 mQR.2)
      exact nB' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZQ) (Or.inr (Or.inl (bet_trivial h3 h4 Z Q)))
        (cQRZ cZ) (col_rot cBQZ))
    · exact hZZ (l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hQR hBF nB' cZ (col_swap h3 h4 h6 h7 cZ')
        (Or.inr (Or.inl (bs bZ))) (Or.inr (Or.inl bZ')))
  have osBF : G.OS Q R B F := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nB' nF' with t | o
    · exact (nts t).elim
    · exact o
  -- so f and d are on opposite sides of qr, and q is between them
  have tsBN2 : G.TS Q R B N2 := ⟨nB', nQRN2, R, Or.inl (bet_trivial h3 h4 Q R), hBRN2⟩
  have t2 : G.TS Q R D F :=
    l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tsBN2 osBF)) os1
  obtain ⟨nD, -, T, cT, bDTF⟩ := t2
  have hDF : D ≠ F := by
    intro e; rw [e] at bDTF; have := h6 F T bDTF; rw [← this] at cT; exact nF' cT
  have cAM_D : G.Col A M D := col_of_out h3 h4 h6 h7 (out_symm oD)
  have eT : T = Q :=
    l6_21 h1 h2 h3 h4 h5 h6 h7 h8 hQR hDF nD cT (Or.inr (Or.inl (bet_trivial h3 h4 R Q)))
      (Or.inr (Or.inl (bs bDTF))) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cAM_D cF cQ)
  rw [eT] at bDTF
  have bFQD : G.Bet F Q D := bs bDTF
  -- the angles at f and b
  have ang : G.CongA F B R B F Q :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hFB) (out_refl h3 h4 hRB)
      (out_refl h3 h4 (Ne.symm hFB)) (out_refl h3 h4 (Ne.symm hFQ))
      (cong_right_comm h1 h2 (cong_refl h1 h2 B F)) cBRFQ cFRBQ
  have ang2 : G.CongA B F D F B N :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 ang) (out_refl h3 h4 (Ne.symm hFB))
      ⟨hDF, Ne.symm hFQ, Or.inr bFQD⟩ (out_refl h3 h4 hFB) (out_symm oR)
  -- where f lies relative to a
  have case1 : G.Bet A F D → ∃ A0 F W, G.Bet A0 A M ∧ G.Bet A0 F W ∧ W ≠ F ∧ G.Out A0 W M ∧
      G.BolyaiPar B N F W ∧ G.CongA B F W F B N := fun hAFD =>
    ⟨A, F, D, bet_trivial_left h3 h4 h6 h7 A M, hAFD, hDF, oD,
      bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9 h oD hAFD hDF, ang2⟩
  rcases l5_2 h1 h2 h3 h4 h5 h6 h7 hDQ (bs hAQD) bDTF with hb | hb
  · by_cases hFA : F = A
    · apply case1; rw [hFA]; exact bet_trivial_left h3 h4 h6 h7 A D
    have hFAM : G.Bet F A M := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oQ hb)
    have hFAD : G.Bet F A D := bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs hb) bFQD
    have hMF : M ≠ F := by intro e; rw [e] at hFAM; exact hFA (h6 F A hFAM)
    have oFDM : G.Out F D M :=
      out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hDF, Ne.symm hFA, Or.inr hFAD⟩
        ⟨Ne.symm hFA, hMF, Or.inl hFAM⟩
    exact ⟨F, F, D, hFAM, bet_trivial_left h3 h4 h6 h7 F D, hDF, oFDM,
      bolyai_par_ray h1 h2 h3 h4 h5 h6 h7 h8 (bolyai_par_back h1 h2 h3 h4 h5 h6 h7 h8 h9 h hFAM hFA) oFDM,
      ang2⟩
  · exact case1 (bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs hb) hAQD)

/-- **Bolyai, Appendix §5, without continuity**, in the form of `bolyai_5`.
Footprint: A1–A9 and A11. -/
theorem corr_point (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B M N : P}
    (h : G.BolyaiPar B N A M) :
    ∃ F W, G.Col A M F ∧ G.BolyaiPar B N F W ∧ G.CongA B F W F B N := by
  obtain ⟨A0, F, W, hA0, hF, -, oW, p, c⟩ := corr_point_detail h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h
  have hA0M : A0 ≠ M := Ne.symm oW.2.1
  have cA0 : G.Col A0 M A0 := Or.inr (Or.inl (bet_trivial h3 h4 M A0))
  have cW : G.Col A0 M W := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oW))
  exact ⟨F, W, col3 h1 h2 h3 h4 h5 h6 h7 h8 hA0M (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 hA0)))
    (Or.inl (bet_trivial h3 h4 A0 M)) (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hA0M cA0 cW hF), p, c⟩

/-- **Parallelism is symmetric** (from §5 and §6): if cp ∥ am then am ∥ cp.  §5 gives the
point f of am corresponding to c (here by `corr_point_detail`, which needs no continuity), §6
turns fw ∥ cp around, and §2 slides the start back to a.  Footprint: A1–A9 and A11. -/
theorem bolyai_par_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M C Q : P}
    (h : G.BolyaiPar C Q A M) : G.BolyaiPar A M C Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨A0, F, W, hA0, hF, hWF, oW, p, c⟩ := corr_point_detail h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h
  have s := bolyai_6 h1 h2 h3 h4 h5 h6 h7 h8 h9 p c
  have hA0M : A0 ≠ M := Ne.symm oW.2.1
  have hMA : M ≠ A := Ne.symm (ne_of_not_col h3 h4 h6 h7 h.1)
  -- a point r beyond a, f, w and m
  obtain ⟨T, hWT, hMT⟩ : ∃ T, G.Bet A0 W T ∧ G.Bet A0 M T := by
    rcases oW.2.2 with hb | hb
    · exact ⟨M, hb, bet_trivial h3 h4 A0 M⟩
    · exact ⟨W, bet_trivial h3 h4 A0 W, hb⟩
  have hTA0 : T ≠ A0 := by intro e; rw [e] at hMT; exact hA0M (h6 A0 M hMT)
  obtain ⟨R, hTR, eR⟩ := h4 A0 T A0 T
  have hRT : R ≠ T := by
    intro e; rw [e] at eR; exact hTA0 (h3 A0 T T (cong_symm h1 h2 eR)).symm
  have far : ∀ {X : P}, G.Bet A0 X T → R ≠ X := fun {X} hX e => by
    rw [e] at hTR; exact hRT (e.trans (bet_antisymm h6 h7 (bs hTR) (bs hX)))
  have hWR : G.Bet A0 W R := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hWT hTR
  have hMR : G.Bet A0 M R := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hMT hTR
  have hAR : G.Bet A0 A R := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hA0 hMR
  have hFR : G.Bet A0 F R := bet_exch3 h1 h2 h3 h4 h5 h6 h7 hF hWR
  have s1 : G.BolyaiPar F R C Q :=
    bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 s ⟨hWF, far (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hF hWT), Or.inl (bet_trans_right h3 h4 h6 h7 hF hWR)⟩
  have hAside : G.Bet F A R ∨ G.Bet A F R := by
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hFR hAR with hb | hb
    · exact Or.inl (bet_trans_right h3 h4 h6 h7 hb hAR)
    · exact Or.inr (bet_trans_right h3 h4 h6 h7 hb hFR)
  have hRA : R ≠ A := far (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hA0 hMT)
  exact bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 (bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 s1 hAside (Ne.symm hRA))
    ⟨hRA, hMA, Or.inr (bet_trans_right h3 h4 h6 h7 hA0 hMR)⟩

/-- A point w of the ray am lies ahead of any point e of the line am.  Footprint: A1–A8. -/
theorem line_ahead (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A M E : P} (hAM : A ≠ M) (cE : G.Col A M E) :
    ∃ W, G.Out A W M ∧ (G.Bet A E W ∨ G.Bet E A W) ∧ W ≠ E := by
  by_cases hEA : E = A
  · refine ⟨M, out_refl h3 h4 (Ne.symm hAM), Or.inl ?_, ?_⟩
    · rw [hEA]; exact bet_trivial_left h3 h4 h6 h7 A M
    · rw [hEA]; exact Ne.symm hAM
  rcases bet_or_out h3 h4 h6 h7 hEA (Ne.symm hAM) (col_rot (col_rot cE)) with hb | o
  · refine ⟨M, out_refl h3 h4 (Ne.symm hAM), Or.inr hb, ?_⟩
    intro e; rw [e] at hb; exact hEA (h6 E A hb)
  obtain ⟨W, hb, eW⟩ := h4 A E A E
  have hWE : W ≠ E := by
    intro e; rw [e] at eW; exact hEA (h3 A E E (cong_symm h1 h2 eW)).symm
  have hWA : W ≠ A := by intro e; rw [e] at hb; exact hEA (h6 A E hb).symm
  exact ⟨W, out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWA, hEA, Or.inr hb⟩ o, Or.inl hb, hWE⟩

/-- The parallel to am is a parallel to ew for every point e of the line am and w ahead of e.
Footprint: A1–A9. -/
theorem bolyai_par_tgt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N E W : P} (h : G.BolyaiPar B N A M)
    (oW : G.Out A W M) (hE : G.Bet A E W ∨ G.Bet E A W) (hWE : W ≠ E) : G.BolyaiPar B N E W := by
  rcases hE with hb | hb
  · exact bolyai_par_fwd h1 h2 h3 h4 h5 h6 h7 h8 h9 h oW hb hWE
  · have hW := bolyai_par_ray h1 h2 h3 h4 h5 h6 h7 h8 h oW
    by_cases hEA : E = A
    · rw [hEA]; exact hW
    · exact bolyai_par_back h1 h2 h3 h4 h5 h6 h7 h8 h9 hW hb hEA

/-- **Two parallels to am do not cross at all** (Bolyai §3, for whole lines): if bn ∥ am and
cq ∥ am with c off the line bn, the lines bn and cq have no common point — from a common point x
there would be two parallels to am along different lines (§2), against uniqueness (§1).
Footprint: A1–A9 and A11. -/
theorem bolyai_lines_disjoint (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N C Q X : P}
    (h : G.BolyaiPar B N A M) (h' : G.BolyaiPar C Q A M) (nC : ¬ G.Col B N C)
    (kB : G.Col B N X) (kC : G.Col C Q X) : False := by
  have fromLine : ∀ {U V : P}, G.BolyaiPar U V A M → G.Col U V X →
      ∃ R, G.BolyaiPar X R A M ∧ G.Col U V R := by
    intro U V hu kU
    have hVU : V ≠ U := hu.2.1
    by_cases hXU : X = U
    · rw [hXU]; exact ⟨V, hu, Or.inl (bet_trivial h3 h4 U V)⟩
    rcases bet_or_out h3 h4 h6 h7 hXU hVU (col_rot (col_rot kU)) with hb | o
    · exact ⟨V, bolyai_2b h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hu hb hXU, Or.inl (bet_trivial h3 h4 U V)⟩
    · obtain ⟨R, hR, -, cR⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 hu (Or.inr o)
      exact ⟨R, hR, cR⟩
  obtain ⟨R1, p1, c1⟩ := fromLine h kB
  obtain ⟨R2, p2, c2⟩ := fromLine h' kC
  have o := bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 p2
  have hR1X : R1 ≠ X := p1.2.1
  have hR2X : R2 ≠ X := p2.2.1
  have hBN : B ≠ N := Ne.symm h.2.1
  have hCQ : C ≠ Q := Ne.symm h'.2.1
  have cBN_B : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
  have cBN_N : G.Col B N N := Or.inl (bet_trivial h3 h4 B N)
  have c3 : G.Col B N R2 :=
    col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hR1X) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN kB c1 cBN_B) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN kB c1 cBN_N)
      (col_of_out h3 h4 h6 h7 o)
  exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hR2X) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN kB c3 cBN_B) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN kB c3 cBN_N)
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hCQ kC c2 (Or.inr (Or.inl (bet_trivial h3 h4 Q C)))))

/-- **Bolyai §7, am in the middle** ("si am intra bn et cp cadat"): if bn ∥ am, cq ∥ am, and b,
c lie on opposite sides of the line am, then bn ∥ cq.  The segment bc crosses am at e.  A ray bp
inside cbn is inside ebn, so it meets am at x (bn ∥ ew); beyond x it lies inside the angle at x
between xc and am's direction, so it meets cq because am ∥ cq (`bolyai_par_symm`).
Footprint: A1–A9 and A11. -/
theorem bolyai_7_mid (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N C Q : P}
    (h : G.BolyaiPar B N A M) (h' : G.BolyaiPar C Q A M) (ts : G.TS A M B C) :
    G.BolyaiPar B N C Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have tsBC := ts
  obtain ⟨nB, nC, E, cE, hBEC⟩ := ts
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have onAM : ∀ {U V Z : P}, U ≠ V → G.Col A M U → G.Col A M V → G.Col U V Z → G.Col A M Z :=
    fun {U V Z} hUV cU cV k => col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cU cV cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cU cV cAM_M) k
  have hEB : E ≠ B := by intro e; rw [e] at cE; exact nB cE
  have hEC : E ≠ C := by intro e; rw [e] at cE; exact nC cE
  have hCB : C ≠ B := by intro e; rw [e] at hBEC; exact hEB (h6 B E hBEC).symm
  have hBN : B ≠ N := Ne.symm h.2.1
  have nBNC : ¬ G.Col B N C := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h
      (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hBN (Or.inr (Or.inl (bet_trivial h3 h4 N B))) k hBEC) cE
  refine ⟨fun k => bolyai_lines_disjoint h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h h' nBNC
      (Or.inr (Or.inl (bet_trivial h3 h4 N B))) k, h.2.1, bolyai_3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h h' nBNC, ?_⟩
  intro Pp hin hno
  by_cases oC : G.Out B C Pp
  · exact ⟨C, Or.inr oC, Or.inl rfl⟩
  -- the ray meets am at x
  obtain ⟨W, oW, hEW, hWE⟩ := line_ahead h1 h2 h3 h4 h5 h6 h7 h8 hAM cE
  have hE := bolyai_par_tgt h1 h2 h3 h4 h5 h6 h7 h8 h9 h oW hEW hWE
  have hE' := bolyai_par_tgt h1 h2 h3 h4 h5 h6 h7 h8 h9 h' oW hEW hWE
  have oCE : G.Out B C E := ⟨hCB, hEB, Or.inr hBEC⟩
  have nBCN : ¬ G.Col B C N := fun k => nBNC (col_rot (col_swap h3 h4 h6 h7 k))
  obtain ⟨X, rB, rE⟩ := hE.2.2.2 Pp (inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nBCN hin oCE) hno
  have cW : G.Col A M W := col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oW))
  have cX : G.Col A M X := onAM (Ne.symm hWE) cE cW (colray rE)
  have hXB : X ≠ B := by intro e; rw [e] at cX; exact nB cX
  have oBX : G.Out B X Pp := by
    rcases rB with e | o
    · exact (hXB e).elim
    · exact o
  have hXE : X ≠ E := by intro e; rw [e] at oBX; exact oC (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oCE oBX)
  have oEX : G.Out E X W := by
    rcases rE with e | o
    · exact (hXE e).elim
    · exact o
  -- the parallel from x to cq
  obtain ⟨W2, hEXW2, eW2⟩ := h4 E X E X
  have hW2X : W2 ≠ X := by
    intro e; rw [e] at eW2; exact hXE (h3 E X X (cong_symm h1 h2 eW2)).symm
  have hW2E : W2 ≠ E := by intro e; rw [e] at hEXW2; exact hXE (h6 E X hEXW2).symm
  have oEWW2 : G.Out E W W2 := out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oEX) ⟨hXE, hW2E, Or.inl hEXW2⟩
  have hsX : G.BolyaiPar X W2 C Q :=
    bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hE') oEWW2)
      (Or.inl hEXW2) (Ne.symm hW2X)
  have cW2 : G.Col A M W2 := onAM (Ne.symm hXE) cE cX (Or.inl hEXW2)
  -- y beyond x from b
  obtain ⟨Y, hBXY, eY⟩ := h4 B X B X
  have hYX : Y ≠ X := by
    intro e; rw [e] at eY; exact hXB (h3 B X X (cong_symm h1 h2 eY)).symm
  have nY : ¬ G.Col A M Y := fun k => nB (onAM (Ne.symm hYX) cX k (Or.inr (Or.inr hBXY)))
  have offXC : ∀ {Z : P}, G.Col A M Z → Z ≠ X → ¬ G.Col X C Z := fun {Z} cZ hZX k =>
    nC (onAM (Ne.symm hZX) cX cZ (col_rot (col_swap h3 h4 h6 h7 k)))
  have nXCB : ¬ G.Col X C B := fun k =>
    nB (onAM hXE cX cE (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCB) (col_swap h3 h4 h6 h7 (col_rot k))
      (Or.inr (Or.inl (bs hBEC))) (Or.inr (Or.inl (bet_trivial h3 h4 C B)))))
  have nXCY : ¬ G.Col X C Y := fun k =>
    nXCB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYX) (Or.inr (Or.inl (bet_trivial h3 h4 Y X)))
      (col_rot (col_swap h3 h4 h6 h7 k)) (Or.inr (Or.inr hBXY)))
  have nXCE : ¬ G.Col X C E := offXC cE (Ne.symm hXE)
  have nXCW2 : ¬ G.Col X C W2 := offXC cW2 hW2X
  -- sides of the line xc
  have cXC_C : G.Col X C C := Or.inl (bet_trivial h3 h4 X C)
  have cXC_X : G.Col X C X := Or.inr (Or.inl (bet_trivial h3 h4 C X))
  have tsBY : G.TS X C B Y := ⟨nXCB, nXCY, X, cXC_X, hBXY⟩
  have osBE : G.OS X C B E :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nXCB) cXC_C ⟨Ne.symm hCB, hEC, Or.inr (bs hBEC)⟩
  have tsEY : G.TS X C E Y := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tsBY osBE
  have tsEW2 : G.TS X C E W2 := ⟨nXCE, nXCW2, X, cXC_X, hEXW2⟩
  have osYW2 : G.OS X C Y W2 :=
    l9_8_1 (ts_symm h3 h4 h6 h7 tsEY) (ts_symm h3 h4 h6 h7 tsEW2)
  -- sides of the line am, seen from x
  have osCY : G.OS A M C Y :=
    l9_8_1 (ts_symm h3 h4 h6 h7 tsBC) (ts_symm h3 h4 h6 h7 ⟨nB, nY, X, cX, hBXY⟩)
  have osCY' : G.OS X W2 C Y :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hW2X) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cW2 cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cX cW2 cAM_M) hAM osCY
  have nXW2C : ¬ G.Col X W2 C := fun k => nC (onAM (Ne.symm hW2X) cX cW2 k)
  have nXW2Y : ¬ G.Col X W2 Y := fun k => nY (onAM (Ne.symm hW2X) cX cW2 k)
  have inY : G.InAngle Y C X W2 := by
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nXW2C nXW2Y osCY' with o | i | i
    · exact (nXCY (col_of_out h3 h4 h6 h7 o)).elim
    · exfalso
      obtain ⟨-, -, -, T, hW2TY, hT⟩ := i
      rcases hT with eT | oT
      · rw [eT] at hW2TY; exact nXW2Y (Or.inr (Or.inr (bs hW2TY)))
      · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nXCW2, nXCY, T, col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oT)),
          hW2TY⟩ (os_symm osYW2)
    · exact inangle_symm h3 h4 h6 h7 i
  have noY : ¬ G.Out X Y W2 := fun o =>
    nXW2Y (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o)))
  -- the ray xy meets cq
  obtain ⟨Z, rXZ, rCZ⟩ := hsX.2.2.2 Y inY noY
  have hZX : Z ≠ X := by
    intro e; rw [e] at rCZ; exact bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h' (colray rCZ) cX
  have oXZ : G.Out X Z Y := by
    rcases rXZ with e | o
    · exact (hZX e).elim
    · exact o
  have hBXZ : G.Bet B X Z := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oXZ) (bs hBXY))
  have hZB : Z ≠ B := by intro e; rw [e] at hBXZ; exact hXB (h6 B X hBXZ).symm
  exact ⟨Z, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hZB, hXB, Or.inr hBXZ⟩ oBX), rCZ⟩

/-- **Bolyai, Appendix §7, in the plane** ("Si bn ∥ am, et cp ∥ am: erit etiam bn ∥ cp"): two
rays parallel to the same ray am, b off the line cq, are parallel.  One of the three lines lies
between the other two ("intra duas reliquas") — here proved: if none did, the ray from a towards
b or c would meet the other parallel (by symmetry) on the wrong side.  If am is in the middle,
`bolyai_7_mid`; if bn (or cq) is, take the parallel from the outer point, apply `bolyai_7_mid`
with the middle line, and identify it by uniqueness (§1).
Footprint: A1–A9 and A11. -/
theorem bolyai_7 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N C Q : P}
    (h : G.BolyaiPar B N A M) (h' : G.BolyaiPar C Q A M) (nC : ¬ G.Col B N C) :
    G.BolyaiPar B N C Q := by
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have nB := h.1
  have nC' := h'.1
  have hBN : B ≠ N := Ne.symm h.2.1
  have hCQ : C ≠ Q := Ne.symm h'.2.1
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cBN_B : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
  have cCQ_C : G.Col C Q C := Or.inr (Or.inl (bet_trivial h3 h4 Q C))
  have dis : ∀ {X : P}, G.Col B N X → ¬ G.Col C Q X := fun {X} kB kC =>
    bolyai_lines_disjoint h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h h' nC kB kC
  have nCQB : ¬ G.Col C Q B := dis cBN_B
  have nBNA : ¬ G.Col B N A := fun k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h k cAM_A
  have nCQA : ¬ G.Col C Q A := fun k => bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h' k cAM_A
  rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nB nC' with ts | osBC
  · exact bolyai_7_mid h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h h' ts
  rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nBNA nC with ts | osAC
  · -- bn in the middle
    obtain ⟨K, ck⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nC
    have k1 := bolyai_7_mid h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 ck (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h) (ts_symm h3 h4 h6 h7 ts)
    exact bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 ck (bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 k1 h'))
  rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nCQA nCQB with ts | osAB
  · -- cq in the middle
    obtain ⟨K, bk⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nCQB
    have k1 := bolyai_7_mid h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 bk (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h') (ts_symm h3 h4 h6 h7 ts)
    exact bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 bk (bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 k1 h)
  -- none in the middle is impossible
  exfalso
  have sA := bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h
  have sA' := bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h'
  have osCQline : ∀ {Z : P}, G.Col B N Z → G.OS C Q B Z := fun {Z} kZ => by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nCQB (dis kZ) with ⟨-, -, T, cT, hBTZ⟩ | o
    · exact (dis (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hBN cBN_B kZ hBTZ) cT).elim
    · exact o
  have osBNline : ∀ {Z : P}, G.Col C Q Z → G.OS B N C Z := fun {Z} kZ => by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nC (fun k => dis k kZ) with ⟨-, -, T, cT, hCTZ⟩ | o
    · exact (dis cT (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hCQ cCQ_C kZ hCTZ)).elim
    · exact o
  by_cases oABC : G.Out A B C
  · rcases oABC.2.2 with hb | hb
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nBNA, nC, B, cBN_B, hb⟩ osAC
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nCQA, nCQB, C, cCQ_C, hb⟩ osAB
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nB nC' osBC with o | i | i
  · exact oABC o
  · -- the ray ab meets cq
    obtain ⟨Z, rAZ, rCZ⟩ := sA'.2.2.2 B (inangle_symm h3 h4 h6 h7 i)
      (fun o => nB (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))))
    have cZ : G.Col C Q Z := colray rCZ
    have oAZ : G.Out A Z B := by
      rcases rAZ with e | o
      · exfalso; rw [e] at cZ; exact nCQA cZ
      · exact o
    rcases oAZ.2.2 with hb | hb
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nCQA, nCQB, Z, cZ, hb⟩ osAB
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8
        (ts_symm h3 h4 h6 h7 ⟨nBNA, fun k => dis k cZ, B, cBN_B, hb⟩) (os_symm (osBNline cZ)))) osAC
  · -- the ray ac meets bn
    obtain ⟨Y, rAY, rBY⟩ := sA.2.2.2 C (inangle_symm h3 h4 h6 h7 i)
      (fun o => nC' (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))))
    have cY : G.Col B N Y := colray rBY
    have oAY : G.Out A Y C := by
      rcases rAY with e | o
      · exfalso; rw [e] at cY; exact nBNA cY
      · exact o
    rcases oAY.2.2 with hb | hb
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nBNA, nC, Y, cY, hb⟩ osAC
    · exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8
        (ts_symm h3 h4 h6 h7 ⟨nCQA, dis cY, C, cCQ_C, hb⟩) (os_symm (osCQline cY)))) osAB

/-- **Bolyai, Appendix §8** ("Si bn ∥ et ≃ cp, atque am … ⊥ ad bc in medio a erigatur, erit
bn ∥ am"): if bn ∥ cq with b, c corresponding (cbn ≡ bcq), the perpendicular am to bc at its
midpoint a, on n's side, is parallel to bn as well.  Every point z of am is equidistant from b
and c, so cbz ≡ bcz (isosceles) — "mabn ≡ macp" — and z lies on bn exactly when it lies on cq;
so am meets neither ray.  A ray from b inside abn meets cq at y; c and y are on the same side
of am, b on the other, so the segment by crosses am, on m's side of bc.
Footprint: A1–A9 (no continuity). -/
theorem bolyai_8 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C M N Q : P} (h : G.BolyaiPar B N C Q)
    (c : G.CongA C B N B C Q) (mA : G.Midpoint A B C) (hper : G.Per M A B) (hMA : M ≠ A)
    (os : G.OS B C M N) : G.BolyaiPar B N A M := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨nN', osNQ⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nQB := h.1
  have hNB : N ≠ B := h.2.1
  have hCB : C ≠ B := by
    intro e; rw [e] at nQB; exact nQB (Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
  have hBC : B ≠ C := Ne.symm hCB
  have cBC_B : G.Col B C B := Or.inr (Or.inl (bet_trivial h3 h4 C B))
  have cBC_C : G.Col B C C := Or.inl (bet_trivial h3 h4 B C)
  have cBC_A : G.Col B C A := Or.inr (Or.inl (bs mA.1))
  have cCB_B : G.Col C B B := Or.inl (bet_trivial h3 h4 C B)
  have cCB_C : G.Col C B C := Or.inr (Or.inl (bet_trivial h3 h4 B C))
  have hAB : A ≠ B := by intro e; rw [e] at mA; exact hBC (h3 B C B (cong_symm h1 h2 mA.2))
  have hAC : A ≠ C := by intro e; rw [e] at mA; exact hBC (h3 B C C mA.2)
  have toBC : ∀ {U V : P}, G.OS C B U V → G.OS B C U V := fun {U V} o =>
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 hBC cBC_C cBC_B hCB o
  have nN : ¬ G.Col B C N := fun k => nN' (col_swap h3 h4 h6 h7 k)
  have nM : ¬ G.Col B C M := by obtain ⟨_, t1, -⟩ := os; exact t1.1
  have eqd : ∀ {X : P}, G.Col A M X → G.Cong X B X C := fun {X} k => by
    obtain ⟨B', mB', e⟩ := per_col h1 h2 h3 h4 h5 h6 h7 hper hMA k
    rw [reflect_unique h1 h2 h3 h5 mB' mA] at e; exact e
  have nAMB : ¬ G.Col A M B := fun k =>
    nM (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB (Or.inl (bet_trivial h3 h4 A B)) (Or.inr (Or.inr (bs mA.1)))
      (col_rot (col_swap h3 h4 h6 h7 k)))
  have nAMC : ¬ G.Col A M C := fun k =>
    nM (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAC (Or.inr (Or.inr mA.1)) (Or.inl (bet_trivial h3 h4 A C))
      (col_rot (col_swap h3 h4 h6 h7 k)))
  -- mabn ≡ macp: a point of am on n's side lies on bn iff it lies on cq
  have refl : ∀ {Z : P}, G.Col A M Z → G.OS B C Z N → (G.Out B Z N ∨ G.Out C Z Q) → False := by
    intro Z cZ oZ hor
    have nZ : ¬ G.Col B C Z := by obtain ⟨_, t1, -⟩ := oZ; exact t1.1
    have hZB : Z ≠ B := by intro e; rw [e] at nZ; exact nZ cBC_B
    have hZC : Z ≠ C := by intro e; rw [e] at nZ; exact nZ cBC_C
    have iso : G.CongA Z B C Z C B :=
      conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 (eqd cZ) (Ne.symm hZB) (Ne.symm hZC) hBC
    have osC : G.OS C B Z N := os_sub h1 h2 h3 h4 h5 h6 h7 h8 hCB cCB_B cCB_C hBC oZ
    rcases hor with o | o
    · have cc : G.CongA B C Z B C Q :=
        conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 (conga_comm h1 h2 iso)) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hCB hZB) (out_refl h3 h4 hCB) (out_refl h3 h4 hZB)
            (out_refl h3 h4 hCB) (out_symm o)) c)
      exact h.2.2.1 ⟨Z, Or.inr o, Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cc (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osC osNQ))⟩
    · have cc : G.CongA C B Z C B N :=
        conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 iso) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBC hZC) (out_refl h3 h4 hBC) (out_refl h3 h4 hZC)
            (out_refl h3 h4 hBC) (out_symm o)) (conga_symm h1 h2 c))
      exact h.2.2.1 ⟨Z, Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cc oZ), Or.inr o⟩
  refine ⟨nAMB, hNB, ?_, ?_⟩
  · rintro ⟨X, rB, rA⟩
    have hXB : X ≠ B := by intro e; rw [e] at rA; exact nAMB (colray rA)
    have oX : G.Out B X N := by
      rcases rB with e | o
      · exact (hXB e).elim
      · exact o
    exact refl (colray rA) (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nN) cBC_B (out_symm oX))) (Or.inl oX)
  intro Pp hin hno
  by_cases oA : G.Out B A Pp
  · exact ⟨A, Or.inr oA, Or.inl rfl⟩
  have oAC : G.Out B A C := ⟨hAB, hCB, Or.inl mA.1⟩
  have nBAN : ¬ G.Col B A N := fun k =>
    nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
      (col_of_out h3 h4 h6 h7 oAC) k)
  -- the ray meets cq at y
  obtain ⟨Y, rBY, rCY⟩ := h.2.2.2 Pp (inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nBAN hin oAC) hno
  have hYB : Y ≠ B := by intro e; rw [e] at rCY; exact nQB (colray rCY)
  have oBY : G.Out B Y Pp := by
    rcases rBY with e | o
    · exact (hYB e).elim
    · exact o
  have hYC : Y ≠ C := by intro e; rw [e] at oBY; exact oA (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oAC oBY)
  have oCY : G.Out C Y Q := by
    rcases rCY with e | o
    · exact (hYC e).elim
    · exact o
  have osNY : G.OS B C N Y := toBC (os_out h1 h2 h3 h4 h5 h6 h7 h8 osNQ cCB_C (out_symm oCY))
  have nY : ¬ G.Col B C Y := by obtain ⟨_, -, t2⟩ := osNY; exact t2.1
  have missCQ : ∀ {Z : P}, G.Out C Z Q → ¬ G.Col A M Z := fun {Z} oZ cZ =>
    refl cZ (os_symm (toBC (os_out h1 h2 h3 h4 h5 h6 h7 h8 osNQ cCB_C (out_symm oZ)))) (Or.inr oZ)
  -- b and y are on opposite sides of am
  have tsBC : G.TS A M B C := ⟨nAMB, nAMC, A, Or.inr (Or.inl (bet_trivial h3 h4 M A)), mA.1⟩
  have osCY : G.OS A M C Y := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nAMC (missCQ oCY) with ⟨-, -, T, cT, hCTY⟩ | o
    · exfalso
      have hTC : T ≠ C := by intro e; rw [e] at cT; exact nAMC cT
      exact missCQ (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hTC, hYC, Or.inl hCTY⟩ oCY) cT
    · exact o
  obtain ⟨-, -, X, cX, hBXY⟩ :=
    ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 tsBC) osCY)
  have hXB : X ≠ B := by intro e; rw [e] at cX; exact nAMB cX
  have oBXY : G.Out B X Y := ⟨hXB, hYB, Or.inl hBXY⟩
  have osMX : G.OS B C M X :=
    os_trans h1 h2 h3 h4 h5 h6 h7 h8 os (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osNY (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nY) cBC_B (out_symm oBXY)))
  have nX : ¬ G.Col B C X := by obtain ⟨_, -, t2⟩ := osMX; exact t2.1
  have hXA : X ≠ A := by intro e; rw [e] at nX; exact nX cBC_A
  refine ⟨X, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oBXY oBY), ?_⟩
  rcases bet_or_out h3 h4 h6 h7 hXA hMA (col_rot (col_rot cX)) with hb | o
  · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nX, nM, A, cBC_A, hb⟩ (os_symm osMX)).elim
  · exact Or.inr o

/-! ## Space: three dimensions where Bolyai needs them

For §9 onwards Bolyai works in space.  A space geometry keeps A1–A8 and A11 and replaces the
plane's upper-dimension axiom A9 by two axioms of dimension three.  A *plane* is the set of
points equidistant from two distinct points p₀, q₀ (the mirror plane of p₀q₀). -/

/-- **Lower dimension 3**: at any point a, the lines ab and ac have a common perpendicular ax
(false in the plane: take ab ⊥ ac).  In absolute geometry this is equivalent to the existence
of four non-coplanar points; we take it as the axiom. -/
def Normal3 (G : Tarski P) : Prop :=
  ∀ A B C : P, ∃ X, X ≠ A ∧ G.Per B A X ∧ G.Per C A X

/-- **Upper dimension 3**: inside every plane (the points equidistant from p₀ ≠ q₀), three
points equidistant from two distinct points of that plane are collinear — A9 for each plane
(false in four dimensions). -/
def Upper3 (G : Tarski P) : Prop :=
  ∀ P0 Q0 A B C X Y : P, P0 ≠ Q0 → X ≠ Y → G.Cong X P0 X Q0 → G.Cong Y P0 Y Q0 →
    G.Cong A P0 A Q0 → G.Cong B P0 B Q0 → G.Cong C P0 C Q0 →
    G.Cong A X A Y → G.Cong B X B Y → G.Cong C X C Y → G.Bet A B C ∨ G.Bet B C A ∨ G.Bet C A B

/-- **Absolute space**: A1–A8, A11 and dimension three. -/
structure IsAbsolute3 (G : Tarski P) : Prop where
  a1 : G.A1
  a2 : G.A2
  a3 : G.A3
  a4 : G.A4
  a5 : G.A5
  a6 : G.A6
  a7 : G.A7
  a8 : G.A8
  a11 : G.A11
  normal3 : G.Normal3
  upper3 : G.Upper3

/-- The plane of p₀ ≠ q₀ (its mirror plane) as a geometry of its own: its points, with the
same betweenness and congruence. -/
def planeG (G : Tarski P) (P0 Q0 : P) : Tarski {X : P // G.Cong X P0 X Q0} :=
  ⟨fun a b c => G.Bet a.1 b.1 c.1, fun a b c d => G.Cong a.1 b.1 c.1 d.1⟩

/-- A plane contains every point between two of its points.  Footprint: A1–A7. -/
theorem plane_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 X Y Z : P} (hb : G.Bet X Z Y) (hX : G.Cong X P0 X Q0)
    (hY : G.Cong Y P0 Y Q0) : G.Cong Z P0 Z Q0 := by
  by_cases hXY : X = Y
  · rw [← hXY] at hb; rw [← h6 X Z hb]; exact hX
  · exact l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 hb))) hXY hX hY

/-- A plane contains the whole line through two of its points (SST 4.17).  Footprint: A1–A7. -/
theorem plane_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 A B X : P} (hcol : G.Col A B X) (hAB : A ≠ B) (hA : G.Cong A P0 A Q0)
    (hB : G.Cong B P0 B Q0) : G.Cong X P0 X Q0 :=
  l4_17 h1 h2 h3 h4 h5 h6 h7 hcol hAB hA hB

/-- **A plane of space satisfies the plane axioms A1–A9** (with three non-collinear points of
it): A1–A3, A5, A6 restrict; A4 and A7 stay inside the plane because it contains the lines
through its points; A9 is `Upper3`.  Footprint: A1–A8 and `Upper3`. -/
theorem plane_axioms (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 U V W : P} (hPQ : P0 ≠ Q0)
    (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) :
    (G.planeG P0 Q0).A1 ∧ (G.planeG P0 Q0).A2 ∧ (G.planeG P0 Q0).A3 ∧ (G.planeG P0 Q0).A4 ∧
      (G.planeG P0 Q0).A5 ∧ (G.planeG P0 Q0).A6 ∧ (G.planeG P0 Q0).A7 ∧ (G.planeG P0 Q0).A8 ∧
      (G.planeG P0 Q0).A9 := by
  have hUV : U ≠ V := ne_of_not_col h3 h4 h6 h7 nUVW
  refine ⟨fun a b => h1 a.1 b.1, fun a b c d e f => h2 a.1 b.1 c.1 d.1 e.1 f.1,
    fun a b c hc => Subtype.ext (h3 a.1 b.1 c.1 hc), ?_,
    fun a b c d a' b' c' d' hab => h5 a.1 b.1 c.1 d.1 a'.1 b'.1 c'.1 d'.1 (fun e => hab (Subtype.ext e)),
    fun a b hb => Subtype.ext (h6 a.1 b.1 hb), ?_, ?_, ?_⟩
  · -- A4: segment construction stays in the plane
    intro a b c d
    obtain ⟨E, hbE, eE⟩ := h4 a.1 b.1 c.1 d.1
    by_cases hab : a.1 = b.1
    · by_cases hcd : c.1 = d.1
      · rw [hcd] at eE
        have hE : b.1 = E := h3 b.1 E d.1 eE
        refine ⟨⟨E, hE ▸ b.2⟩, hbE, ?_⟩
        show G.Cong b.1 E c.1 d.1
        rw [hcd]; exact eE
      · obtain ⟨Wp, hWp, hWb⟩ : ∃ Wp : P, G.Cong Wp P0 Wp Q0 ∧ Wp ≠ b.1 := by
          by_cases hUb : U = b.1
          · exact ⟨V, hV, by rw [← hUb]; exact Ne.symm hUV⟩
          · exact ⟨U, hU, hUb⟩
        obtain ⟨X, oX, eX⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hWb hcd
        have hX : G.Cong X P0 X Q0 :=
          l4_17 h1 h2 h3 h4 h5 h6 h7 (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oX)))
            (Ne.symm hWb) b.2 hWp
        refine ⟨⟨X, hX⟩, ?_, eX⟩
        show G.Bet a.1 b.1 X
        rw [hab]; exact bet_trivial_left h3 h4 h6 h7 b.1 X
    · exact ⟨⟨E, l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inl hbE) hab a.2 b.2⟩, hbE, eE⟩
  · -- A7: Pasch's point lies between plane points
    intro a b c x y hx hy
    obtain ⟨Z, hZ1, hZ2⟩ := h7 a.1 b.1 c.1 x.1 y.1 hx hy
    exact ⟨⟨Z, plane_bet h1 h2 h3 h4 h5 h6 h7 hZ1 x.2 b.2⟩, hZ1, hZ2⟩
  · -- A8: the three given points
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨W, hW⟩, fun hb => nUVW (Or.inl hb),
      fun hb => nUVW (Or.inr (Or.inl hb)), fun hb => nUVW (Or.inr (Or.inr hb))⟩
  · -- A9: Upper3
    intro a b c x y hxy ea eb ec
    exact hup P0 Q0 a.1 b.1 c.1 x.1 y.1 hPQ (fun e => hxy (Subtype.ext e)) x.2 y.2 a.2 b.2 c.2
      ea eb ec

/-- **Every plane of an absolute space is an absolute plane**: the points of the plane of
p₀ ≠ q₀, with the same betweenness and congruence, satisfy A1–A9 and A11 (A9 is `Upper3`; A4 and
A11 stay inside the plane because it contains the lines through its points).  So every theorem
proved above for the plane — chapters 2–11 and Bolyai §1–§8 — holds in every plane of space.
Footprint: A1–A8, A11 and `Upper3`, with three non-collinear points of the plane. -/
theorem plane_absolute (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) {P0 Q0 U V W : P} (hPQ : P0 ≠ Q0)
    (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) : (G.planeG P0 Q0).IsAbsolute := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hU hV hW nUVW
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  -- A11: the cut point lies between plane points
  rintro X Y ⟨a, ha⟩
  obtain ⟨b, hb⟩ := h11 (Subtype.val '' X) (Subtype.val '' Y)
    ⟨a.1, by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ha x hx y hy⟩
  by_cases hne : (∃ x, x ∈ X) ∧ (∃ y, y ∈ Y)
  · obtain ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ := hne
    exact ⟨⟨b, plane_bet h1 h2 h3 h4 h5 h6 h7 (hb x0.1 ⟨x0, hx0, rfl⟩ y0.1 ⟨y0, hy0, rfl⟩)
      x0.2 y0.2⟩, fun x hx y hy => hb x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩⟩
  · exact ⟨a, fun x hx y hy => (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩

/-- **A plane through any three points**: by `Normal3` there is a common perpendicular ax to ab
and ac at a; a lies in the mirror plane of x and its reflection x' in a, and so do b and c
(a right angle at a means b is equidistant from x and x').  Footprint: A1–A6 and `Normal3`. -/
theorem plane_through (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (hn : G.Normal3) (A B C : P) :
    ∃ P0 Q0, P0 ≠ Q0 ∧ G.Cong A P0 A Q0 ∧ G.Cong B P0 B Q0 ∧ G.Cong C P0 C Q0 := by
  obtain ⟨X, hXA, ⟨X1, m1, e1⟩, ⟨X2, m2, e2⟩⟩ := hn A B C
  obtain ⟨Q0, mQ⟩ := reflect_exists h1 h2 h4 A X
  have hXQ : X ≠ Q0 := by
    intro e; rw [← e] at mQ; exact hXA (h6 X A mQ.1)
  refine ⟨X, Q0, hXQ, cong_left_comm h1 h2 mQ.2, ?_, ?_⟩
  · rw [reflect_unique h1 h2 h3 h5 m1 mQ] at e1; exact e1
  · rw [reflect_unique h1 h2 h3 h5 m2 mQ] at e2; exact e2

/-- **Three non-collinear points determine the plane**: if a, b, c (not collinear) lie in two
planes, every point x of the first lies in the second.  Inside the first plane (an absolute
plane), x is on the line ab, or across ab from c or from c', the reflection of c in the midpoint
of ab; then x is on a line through two points of the second plane.  Footprint: A1–A8 and
`Upper3`. -/
theorem plane_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 P1 Q1 A B C X : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hC : G.Cong C P0 C Q0)
    (hA1 : G.Cong A P1 A Q1) (hB1 : G.Cong B P1 B Q1) (hC1 : G.Cong C P1 C Q1)
    (nABC : ¬ G.Col A B C) (hX : G.Cong X P0 X Q0) : G.Cong X P1 X Q1 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hB hC nABC
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABC
  have line1 : ∀ {Z : P}, G.Col A B Z → G.Cong Z P1 Z Q1 := fun {Z} k =>
    l4_17 h1 h2 h3 h4 h5 h6 h7 k hAB hA1 hB1
  by_cases hXAB : G.Col A B X
  · exact line1 hXAB
  obtain ⟨D, mD⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  have cD : G.Col A B D := Or.inr (Or.inl (bs mD.1))
  have hD0 : G.Cong D P0 D Q0 := l4_17 h1 h2 h3 h4 h5 h6 h7 cD hAB hA hB
  have hD1 : G.Cong D P1 D Q1 := line1 cD
  have hCD : C ≠ D := by intro e; rw [e] at nABC; exact nABC cD
  obtain ⟨C', mC⟩ := reflect_exists h1 h2 h4 D C
  have hDC' : D ≠ C' := by intro e; rw [← e] at mC; exact hCD (h3 C D D mC.2)
  have cC' : G.Col C D C' := Or.inl mC.1
  have hC'0 : G.Cong C' P0 C' Q0 := l4_17 h1 h2 h3 h4 h5 h6 h7 cC' hCD hC hD0
  have hC'1 : G.Cong C' P1 C' Q1 := l4_17 h1 h2 h3 h4 h5 h6 h7 cC' hCD hC1 hD1
  have nC' : ¬ G.Col A B C' := fun k =>
    nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hDC'
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cD k (Or.inr (Or.inl (bet_trivial h3 h4 B A))))
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cD k (Or.inl (bet_trivial h3 h4 A B)))
      (Or.inr (Or.inr mC.1)))
  have fin : ∀ {Z T : P}, G.Cong Z P1 Z Q1 → ¬ G.Col A B Z → G.Col A B T → G.Bet X T Z →
      G.Cong X P1 X Q1 := by
    intro Z T hZ nZ cT hb
    have hZT : Z ≠ T := by intro e; rw [e] at nZ; exact nZ cT
    exact l4_17 h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs hb)) hZT hZ (line1 cT)
  rcases ts_or_os a1 a2 a3 a4 a5 a6 a7 a8 a9 (U := ⟨A, hA⟩) (V := ⟨B, hB⟩) (A := ⟨X, hX⟩)
      (B := ⟨C, hC⟩) hXAB nABC with ⟨-, -, t, ct, hb⟩ | os
  · exact fin (T := t.1) hC1 nABC ct hb
  · have ts2 : (G.planeG P0 Q0).TS ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨C', hC'0⟩ :=
      ⟨nABC, nC', ⟨D, hD0⟩, cD, mC.1⟩
    obtain ⟨-, -, t, ct, hb⟩ := l9_8_2 a1 a2 a3 a4 a5 a6 a7 a8 ts2 (os_symm os)
    exact fin (T := t.1) hC'1 nC' ct hb

/-! ### From a plane to space and back

The notions defined from Bet and Cong — rays, angles, angle comparison, Bolyai's parallel — mean
the same for points of a plane whether read in the plane geometry `planeG` or in space. -/

/-- A point on the ray from a plane point through a plane point is in the plane.
Footprint: A1–A7. -/
theorem in_of_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 O A X : P} (o : G.Out O X A) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) : G.Cong X P0 X Q0 :=
  l4_17 h1 h2 h3 h4 h5 h6 h7 (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o)))
    (Ne.symm o.2.1) hO hA

theorem out_T {P0 Q0 : P} {o a b : {X : P // G.Cong X P0 X Q0}} :
    (G.planeG P0 Q0).Out o a b ↔ G.Out o.1 a.1 b.1 :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext e), h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨fun e => h1 (congrArg Subtype.val e), fun e => h2 (congrArg Subtype.val e), h3⟩⟩

theorem onray_T {P0 Q0 : P} {o a x : {X : P // G.Cong X P0 X Q0}} :
    (G.planeG P0 Q0).OnRay o a x ↔ G.OnRay o.1 a.1 x.1 :=
  ⟨fun h => h.imp (congrArg Subtype.val) out_T.1, fun h => h.imp Subtype.ext out_T.2⟩

/-- Footprint: A1–A7. -/
theorem inangle_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {p a b c : {X : P // G.Cong X P0 X Q0}} :
    (G.planeG P0 Q0).InAngle p a b c ↔ G.InAngle p.1 a.1 b.1 c.1 := by
  constructor
  · rintro ⟨hab, hcb, hpb, X, hX, hx⟩
    exact ⟨fun e => hab (Subtype.ext e), fun e => hcb (Subtype.ext e), fun e => hpb (Subtype.ext e),
      X.1, hX, hx.imp (congrArg Subtype.val) out_T.1⟩
  · rintro ⟨hab, hcb, hpb, X, hX, hx⟩
    exact ⟨fun e => hab (congrArg Subtype.val e), fun e => hcb (congrArg Subtype.val e),
      fun e => hpb (congrArg Subtype.val e), ⟨X, plane_bet h1 h2 h3 h4 h5 h6 h7 hX a.2 c.2⟩, hX,
      hx.imp (fun e => Subtype.ext e) (fun o => out_T.2 o)⟩

/-- Footprint: A1–A7. -/
theorem conga_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {a b c d e f : {X : P // G.Cong X P0 X Q0}} :
    (G.planeG P0 Q0).CongA a b c d e f ↔ G.CongA a.1 b.1 c.1 d.1 e.1 f.1 := by
  constructor
  · rintro ⟨ha, hc, hd, hf, k⟩
    refine ⟨fun x => ha (Subtype.ext x), fun x => hc (Subtype.ext x), fun x => hd (Subtype.ext x),
      fun x => hf (Subtype.ext x), fun A' C' D' F' oA oC oD oF eA eC => ?_⟩
    exact k ⟨A', in_of_out h1 h2 h3 h4 h5 h6 h7 oA b.2 a.2⟩ ⟨C', in_of_out h1 h2 h3 h4 h5 h6 h7 oC b.2 c.2⟩
      ⟨D', in_of_out h1 h2 h3 h4 h5 h6 h7 oD e.2 d.2⟩ ⟨F', in_of_out h1 h2 h3 h4 h5 h6 h7 oF e.2 f.2⟩
      (out_T.2 oA) (out_T.2 oC) (out_T.2 oD) (out_T.2 oF) eA eC
  · rintro ⟨ha, hc, hd, hf, k⟩
    exact ⟨fun x => ha (congrArg Subtype.val x), fun x => hc (congrArg Subtype.val x),
      fun x => hd (congrArg Subtype.val x), fun x => hf (congrArg Subtype.val x),
      fun A' C' D' F' oA oC oD oF eA eC =>
        k A'.1 C'.1 D'.1 F'.1 (out_T.1 oA) (out_T.1 oC) (out_T.1 oD) (out_T.1 oF) eA eC⟩

/-- Footprint: A1–A7. -/
theorem lta_of_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {a b c d e f : {X : P // G.Cong X P0 X Q0}}
    (l : (G.planeG P0 Q0).LtA a b c d e f) : G.LtA a.1 b.1 c.1 d.1 e.1 f.1 := by
  obtain ⟨p, hin, hno, hc⟩ := l
  exact ⟨p.1, (inangle_T h1 h2 h3 h4 h5 h6 h7).1 hin, fun o => hno (out_T.2 o),
    (conga_T h1 h2 h3 h4 h5 h6 h7).1 hc⟩

/-- Bolyai's parallel, read from space into a plane.  Footprint: A1–A7. -/
theorem par_to_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {b n a m : {X : P // G.Cong X P0 X Q0}}
    (h : G.BolyaiPar b.1 n.1 a.1 m.1) : (G.planeG P0 Q0).BolyaiPar b n a m := by
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  refine ⟨nB, fun e => hNB (congrArg Subtype.val e),
    fun ⟨X, r1, r2⟩ => nomeet ⟨X.1, onray_T.1 r1, onray_T.1 r2⟩, fun pp hin hno => ?_⟩
  obtain ⟨Y, r1, r2⟩ := meets pp.1 ((inangle_T h1 h2 h3 h4 h5 h6 h7).1 hin) (fun o => hno (out_T.2 o))
  have hY : G.Cong Y P0 Y Q0 := by
    rcases r2 with e | o
    · rw [e]; exact a.2
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o a.2 m.2
  exact ⟨⟨Y, hY⟩, onray_T.2 r1, onray_T.2 r2⟩

/-- Bolyai's parallel, read from a plane into space.  Footprint: A1–A8 and `Upper3`. -/
theorem par_of_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    {b n a m : {X : P // G.Cong X P0 X Q0}} (h : (G.planeG P0 Q0).BolyaiPar b n a m) :
    G.BolyaiPar b.1 n.1 a.1 m.1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ a.2 m.2 b.2 h.1
  have nN : ¬ G.Col a.1 b.1 n.1 := (bolyai_par_os a1 a2 a3 a4 a5 a6 a7 a8 h).1
  obtain ⟨nB, hNB, nomeet, meets⟩ := h
  refine ⟨nB, fun e => hNB (Subtype.ext e), ?_, fun pp hin hno => ?_⟩
  · rintro ⟨X, r1, r2⟩
    have hX : G.Cong X P0 X Q0 := by
      rcases r2 with e | o
      · rw [e]; exact a.2
      · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o a.2 m.2
    exact nomeet ⟨⟨X, hX⟩, onray_T.2 r1, onray_T.2 r2⟩
  have hpp : G.Cong pp P0 pp Q0 := by
    obtain ⟨-, -, -, X, hX, hx⟩ := hin
    rcases hx with e | o
    · rw [e] at hX; exact (nN (Or.inl hX)).elim
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 (out_symm o) b.2
        (plane_bet h1 h2 h3 h4 h5 h6 h7 hX a.2 n.2)
  obtain ⟨Y, r1, r2⟩ := meets ⟨pp, hpp⟩ ((inangle_T h1 h2 h3 h4 h5 h6 h7).2 hin)
    (fun o => hno (out_T.1 o))
  exact ⟨Y.1, onray_T.1 r1, onray_T.1 r2⟩

/-- The sliding-angle principle of space holds in each of its planes.  Footprint: A1–A7 and
`AngleCont`. -/
theorem anglecont_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (hc : G.AngleCont) {P0 Q0 : P} : (G.planeG P0 Q0).AngleCont := by
  intro a m b d e u v w nC oD hb hED l1 l2
  obtain ⟨C, hACD, hCA, hCD, cc⟩ := hc a.1 m.1 b.1 d.1 e.1 u.1 v.1 w.1 nC (out_T.1 oD) hb
    (fun x => hED (Subtype.ext x)) (lta_of_T h1 h2 h3 h4 h5 h6 h7 l1)
    (lta_of_T h1 h2 h3 h4 h5 h6 h7 l2)
  exact ⟨⟨C, plane_bet h1 h2 h3 h4 h5 h6 h7 hACD a.2 d.2⟩, hACD,
    fun x => hCA (congrArg Subtype.val x), fun x => hCD (congrArg Subtype.val x),
    (conga_T h1 h2 h3 h4 h5 h6 h7).2 cc⟩

/-- **Bolyai §7 for three parallels lying in one plane of space** — the planar theorem, carried
into space through `planeG`.  Footprint: A1–A8, A11 and `Upper3`. -/
theorem bolyai_7_coplanar (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3)
    {P0 Q0 A M B N C Q : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0)
    (hB : G.Cong B P0 B Q0) (hN : G.Cong N P0 N Q0) (hC : G.Cong C P0 C Q0)
    (hQ : G.Cong Q P0 Q Q0) (h : G.BolyaiPar B N A M) (h' : G.BolyaiPar C Q A M)
    (nC : ¬ G.Col B N C) : G.BolyaiPar B N C Q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1
  exact par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨C, hC⟩)
    (m := ⟨Q, hQ⟩)
    (bolyai_7 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h)
      (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC⟩) (n := ⟨Q, hQ⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h')
      nC)

/-- **The hypotenuse is longer than a leg** (Euclid I.19 for a right triangle): if afc is right
at f, then af < ac.  af ≡ ac would make the base angles equal, but acf is smaller than the
exterior right angle at f; and af > ac would give d on af with ad ≡ ac, and then
adc ≡ acd < acf < afc ≡ cfd < cda (exterior angle).  Footprint: A1–A9. -/
theorem per_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A F C : P} (hper : G.Per A F C) (hAF : A ≠ F)
    (hCF : C ≠ F) : G.Lt A F A C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nAFC : ¬ G.Col A F C := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 hper k with e | e
    · exact hAF e
    · exact hCF e
  have nCAF : ¬ G.Col C A F := fun k => nAFC (col_rot k)
  have nFAC : ¬ G.Col F A C := fun k => nAFC (col_swap h3 h4 h6 h7 k)
  have nACF : ¬ G.Col A C F := fun k => nAFC (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have hCA : C ≠ A := by intro e; rw [e] at nAFC; exact nAFC (Or.inr (Or.inl (bet_trivial h3 h4 F A)))
  obtain ⟨C', mC, eC⟩ := hper
  have hC'F : C' ≠ F := by intro e; rw [e] at mC; exact hCF (h3 C F F mC.2)
  have right : G.CongA A F C A F C' :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAF) (out_refl h3 h4 hCF) (out_refl h3 h4 hAF)
      (out_refl h3 h4 hC'F) (cong_refl h1 h2 F A) (cong_left_comm h1 h2 mC.2) eC
  have nFAC' : ¬ G.Col F A C' := fun k =>
    nAFC (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hC'F)
      (Or.inr (Or.inl (bet_trivial h3 h4 C' F))) (Or.inr (Or.inr mC.1))
      (col_rot (col_swap h3 h4 h6 h7 k)))))
  have lC : G.LtA A C F A F C :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFAC' (exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nACF mC.1 hC'F)
      (conga_symm h1 h2 right)
  have noIso : ¬ G.Cong A F A C := fun e =>
    lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nCAF (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFAC lC
      (conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 e (Ne.symm hAF) hCA (Ne.symm hCF)))
  refine ⟨?_, noIso⟩
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 A F A C with l | l
  · exact l
  exfalso
  obtain ⟨D, hADF, eD⟩ := l
  have hDF : D ≠ F := by intro e; rw [e] at eD; exact noIso (cong_symm h1 h2 eD)
  have hDA : D ≠ A := by intro e; rw [e] at eD; exact hCA (h3 A C A eD).symm
  have hCD : C ≠ D := by
    intro e; rw [← e] at hADF; exact nAFC (Or.inr (Or.inl (bs hADF)))
  have nCFD : ¬ G.Col C F D := fun k =>
    nACF (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDF) (Or.inl (bs hADF)) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 D F))))
  have nFCD : ¬ G.Col F C D := fun k => nCFD (col_swap h3 h4 h6 h7 k)
  have nADC : ¬ G.Col A D C := fun k =>
    nAFC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) (Or.inr (Or.inl (bet_trivial h3 h4 D A)))
      (Or.inl hADF) k)
  have nDCA : ¬ G.Col D C A := fun k => nADC (col_rot (col_rot k))
  have nDAC : ¬ G.Col D A C := fun k => nADC (col_swap h3 h4 h6 h7 k)
  have iso2 : G.CongA A C D A D C :=
    conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 eD hCA hDA hCD
  have ext : G.LtA C F D C D A :=
    exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nCFD (bs hADF) (Ne.symm hDA)
  have c1 : G.CongA A F C C F D :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hAF hCF)
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hCF hAF)
        (out_refl h3 h4 hCF) (out_refl h3 h4 hAF) (out_refl h3 h4 hCF) ⟨hDF, hAF, Or.inl (bs hADF)⟩)
  have l2 : G.LtA A C D A C F :=
    lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8
      ⟨Ne.symm hCA, Ne.symm hCF, Ne.symm hCD, D, hADF, Or.inr (out_refl h3 h4 (Ne.symm hCD))⟩
      (fun o => nCFD (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))))
  have k1 := lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 iso2) l2
  have k2 := lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nCAF nFAC k1 lC
  have k3 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFAC k2 c1
  have k4 := lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nFCD nDCA k3 ext
  exact lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nDAC (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDCA k4
    (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hCD (Ne.symm hDA)))

/-- **The perpendicular is the shortest**: if ac ⊥ cy at c, then ac ≤ ay.  Footprint: A1–A9. -/
theorem per_le (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A C Y : P} (hper : G.Per A C Y) : G.Le A C A Y := by
  by_cases hYC : Y = C
  · rw [hYC]; exact le_refl h1 h2 h3 h4 A C
  by_cases hAC : A = C
  · rw [hAC]; exact le_zero h3 h4 h6 h7 C C Y
  exact (per_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 hper hAC hYC).1

/-- An angle equal to a right angle is right (SST 11.17).  Footprint: A1–A8. -/
theorem per_of_conga (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (h : G.CongA A B C D E F) (p : G.Per A B C) :
    G.Per D E F := by
  obtain ⟨hA, hC, hD, hF, k⟩ := h
  obtain ⟨D0, oD0, eD0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hD (Ne.symm hA)
  obtain ⟨F0, oF0, eF0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF (Ne.symm hC)
  have e3 : G.Cong A C D0 F0 :=
    k A C D0 F0 (out_refl h3 h4 hA) (out_refl h3 h4 hC) oD0 oF0 (cong_symm h1 h2 eD0)
      (cong_symm h1 h2 eF0)
  have p0 : G.Per D0 E F0 :=
    per_cong3 h1 h2 h3 h4 h5 p ⟨cong_comm h1 h2 (cong_symm h1 h2 eD0), e3, cong_symm h1 h2 eF0⟩
  have p1 : G.Per D E F0 := per_col h1 h2 h3 h4 h5 h6 h7 p0 oD0.1 (col_of_out h3 h4 h6 h7 oD0)
  exact per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 p1)
    oF0.1 (col_of_out h3 h4 h6 h7 oF0))

/-- x and z are on **opposite sides of the plane** of p₀, q₀: both off it, and the segment xz
meets it. -/
abbrev TSP (G : Tarski P) (P0 Q0 X Z : P) : Prop :=
  ¬ G.Cong X P0 X Q0 ∧ ¬ G.Cong Z P0 Z Q0 ∧ ∃ T, G.Cong T P0 T Q0 ∧ G.Bet X T Z

/-- x and y are on **the same side of the plane** of p₀, q₀. -/
abbrev OSP (G : Tarski P) (P0 Q0 X Y : P) : Prop :=
  ∃ Z, G.TSP P0 Q0 X Z ∧ G.TSP P0 Q0 Y Z

/-- Moving along a ray from a point of the plane keeps the side (SST 9.5 for planes).
Footprint: A1–A8. -/
theorem tsp_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {P0 Q0 X Y Z R : P} (h : G.TSP P0 Q0 X Z) (hR : G.Cong R P0 R Q0)
    (o : G.Out R Y X) : G.TSP P0 Q0 Y Z := by
  obtain ⟨nX, nZ, T, hT, hb⟩ := h
  have nY : ¬ G.Cong Y P0 Y Q0 := fun hY =>
    nX (in_of_out h1 h2 h3 h4 h5 h6 h7 (out_symm o) hR hY)
  refine ⟨nY, nZ, ?_⟩
  by_cases hRT : R = T
  · rw [← hRT] at hb; exact ⟨R, hR, bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm o) hb⟩
  have line : ∀ {W : P}, G.Col R T W → G.Cong W P0 W Q0 := fun {W} k =>
    plane_col h1 h2 h3 h4 h5 h6 h7 k hRT hR hT
  obtain ⟨-, -, T', cT', hb'⟩ := l9_5 h1 h2 h3 h4 h5 h6 h7 h8
    (⟨fun k => nX (line k), fun k => nZ (line k), T, Or.inl (bet_trivial h3 h4 R T), hb⟩ :
      G.TS R T X Z)
    (Or.inr (Or.inl (bet_trivial h3 h4 T R))) (out_symm o)
  exact ⟨T', line cT', hb'⟩

/-- Points on the same side of a line ab (in the sense of `OS`) are in every plane containing
a, b and one of them.  Footprint: A1–A7. -/
theorem os_in_plane (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 U V X Y : P} (hUV : U ≠ V) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hY : G.Cong Y P0 Y Q0) (os : G.OS U V X Y) :
    G.Cong X P0 X Q0 := by
  obtain ⟨C, ⟨-, nC, T, cT, hXTC⟩, ⟨nY, -, T', cT', hYT'C⟩⟩ := os
  have hT : G.Cong T P0 T Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT hUV hU hV
  have hT' : G.Cong T' P0 T' Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT' hUV hU hV
  have hYT' : Y ≠ T' := by intro e; rw [e] at nY; exact nY cT'
  have hC : G.Cong C P0 C Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl hYT'C) hYT' hY hT'
  have hCT : C ≠ T := by intro e; rw [e] at nC; exact nC cT
  exact plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bet_symm h3 h4 h6 h7 hXTC)) hCT hC hT

/-- Right angles, read from space into a plane.  Footprint: A1–A7. -/
theorem per_to_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {a b c : {X : P // G.Cong X P0 X Q0}}
    (p : G.Per a.1 b.1 c.1) : (G.planeG P0 Q0).Per a b c := by
  obtain ⟨C', m, e⟩ := p
  have hC' : G.Cong C' P0 C' Q0 := by
    by_cases hcb : c.1 = b.1
    · have := m.2; rw [hcb] at this
      rw [← h3 b.1 C' b.1 (cong_symm h1 h2 this)]; exact b.2
    · exact plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl m.1) hcb c.2 b.2
  exact ⟨⟨C', hC'⟩, m, e⟩

theorem per_of_T {P0 Q0 : P} {a b c : {X : P // G.Cong X P0 X Q0}}
    (p : (G.planeG P0 Q0).Per a b c) : G.Per a.1 b.1 c.1 := by
  obtain ⟨C', m, e⟩ := p
  exact ⟨C'.1, m, e⟩

theorem lt_of_T {P0 Q0 : P} {a b c d : {X : P // G.Cong X P0 X Q0}}
    (l : (G.planeG P0 Q0).Lt a b c d) : G.Lt a.1 b.1 c.1 d.1 := by
  obtain ⟨⟨y, hy, ey⟩, ne⟩ := l
  exact ⟨⟨y.1, hy, ey⟩, ne⟩

theorem le_of_T {P0 Q0 : P} {a b c d : {X : P // G.Cong X P0 X Q0}}
    (l : (G.planeG P0 Q0).Le a b c d) : G.Le a.1 b.1 c.1 d.1 := by
  obtain ⟨y, hy, ey⟩ := l
  exact ⟨y.1, hy, ey⟩

/-- Angle comparison (with a proper larger angle), read from space into a plane.
Footprint: A1–A7. -/
theorem lta_to_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {a b c d e f : {X : P // G.Cong X P0 X Q0}}
    (nDEF : ¬ G.Col e.1 d.1 f.1) (l : G.LtA a.1 b.1 c.1 d.1 e.1 f.1) :
    (G.planeG P0 Q0).LtA a b c d e f := by
  obtain ⟨Pp, hin, hno, hc⟩ := l
  have hPp : G.Cong Pp P0 Pp Q0 := by
    obtain ⟨-, -, -, X, hX, hx⟩ := hin
    rcases hx with ex | o
    · rw [ex] at hX; exact (nDEF (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 hX)))).elim
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 (out_symm o) e.2 (plane_bet h1 h2 h3 h4 h5 h6 h7 hX d.2 f.2)
  exact ⟨⟨Pp, hPp⟩, (inangle_T h1 h2 h3 h4 h5 h6 h7).2 hin, fun o => hno (out_T.1 o),
    (conga_T h1 h2 h3 h4 h5 h6 h7).2 hc⟩

/-- Same side of a line, read from space into a plane.  Footprint: A1–A7. -/
theorem os_to_T (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 : P} {u v x y : {X : P // G.Cong X P0 X Q0}} (huv : u.1 ≠ v.1)
    (os : G.OS u.1 v.1 x.1 y.1) : (G.planeG P0 Q0).OS u v x y := by
  obtain ⟨C, ⟨nX, nC, T, cT, hXTC⟩, ⟨nY, -, T', cT', hYT'C⟩⟩ := os
  have hT : G.Cong T P0 T Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT huv u.2 v.2
  have hT' : G.Cong T' P0 T' Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT' huv u.2 v.2
  have hYT' : y.1 ≠ T' := by intro e; rw [e] at nY; exact nY cT'
  have hC : G.Cong C P0 C Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl hYT'C) hYT' y.2 hT'
  exact ⟨⟨C, hC⟩, ⟨nX, nC, ⟨T, hT⟩, cT, hXTC⟩, ⟨nY, nC, ⟨T', hT'⟩, cT', hYT'C⟩⟩

/-- `acute_foot` in space: the plane through a, c, e (by `Normal3`) is an absolute plane, a
right angle of it is congruent to any right angle, and the planar theorem applies.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem acute_foot3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A C E : P}
    (nACE : ¬ G.Col A C E) (ac : G.Acute A C E) : ∃ F, G.Out C F E ∧ G.Per A F C := by
  obtain ⟨P1, Q1, hPQ1, hA1, hC1, hE1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A C E
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hC1 hE1 nACE
  have hAC : A ≠ C := ne_of_not_col h3 h4 h6 h7 nACE
  have nCAE : ¬ G.Col C A E := fun k => nACE (col_swap h3 h4 h6 h7 k)
  -- a right angle in the plane: the foot of e on ca
  obtain ⟨F0, cF0, pF0⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nCAE
  have hF0 : G.Cong F0 P1 F0 Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cF0 (Ne.symm hAC) hC1 hA1
  have hEF0 : E ≠ F0 := by intro e; rw [e] at nCAE; exact nCAE cF0
  obtain ⟨U, hU, cU, hUF0⟩ : ∃ U, G.Cong U P1 U Q1 ∧ G.Col C A U ∧ U ≠ F0 := by
    by_cases hC : C = F0
    · exact ⟨A, hA1, Or.inl (bet_trivial h3 h4 C A), by rw [← hC]; exact hAC⟩
    · exact ⟨C, hC1, Or.inr (Or.inl (bet_trivial h3 h4 A C)), hC⟩
  have pU : G.Per U F0 E := pF0 U cU
  have nF0UE : ¬ G.Col F0 U E := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pU (col_swap h3 h4 h6 h7 k) with e | e
    · exact hUF0 e
    · exact hEF0 e
  obtain ⟨X, Y, Z, pXYZ, hXY, hZY, lt⟩ := ac
  have nYXZ : ¬ G.Col Y X Z := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pXYZ (col_swap h3 h4 h6 h7 k) with e | e
    · exact hXY e
    · exact hZY e
  have lt' : G.LtA A C E U F0 E := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nYXZ lt
    (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hXY hZY hUF0 hEF0 pXYZ pU)
  have acT : (G.planeG P1 Q1).Acute ⟨A, hA1⟩ ⟨C, hC1⟩ ⟨E, hE1⟩ :=
    ⟨⟨U, hU⟩, ⟨F0, hF0⟩, ⟨E, hE1⟩,
      per_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨U, hU⟩) (b := ⟨F0, hF0⟩) (c := ⟨E, hE1⟩) pU,
      fun e => hUF0 (congrArg Subtype.val e), fun e => hEF0 (congrArg Subtype.val e),
      lta_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨A, hA1⟩) (b := ⟨C, hC1⟩) (c := ⟨E, hE1⟩)
        (d := ⟨U, hU⟩) (e := ⟨F0, hF0⟩) (f := ⟨E, hE1⟩) nF0UE lt'⟩
  obtain ⟨F, oF, pF⟩ := acute_foot a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA1⟩) (C := ⟨C, hC1⟩)
    (E := ⟨E, hE1⟩) nACE acT
  exact ⟨F.1, out_T.1 oF, per_of_T pF⟩

/-- **Bolyai, Appendix §9** ("Si bn ∥ am, et map ⊥ mab, atque angulus quem nbd cum nba efficit
(ex parte map) < R: secabunt se map et nbd"): let bn ∥ am with mab right, c the foot of the
perpendicular from a to bn, and e a point off the plane mabn with ace acute (for ce ⊥ bn this is
the dihedral angle of the half-plane |nb|e with the plane).  Then the half-plane through am
perpendicular to the plane mab — its points x with bax right — on e's side meets the
half-plane |nb|e.
Bolyai's proof: the perpendicular af to ce falls inside ace; turn abf about ab into the plane
(here: copy the triangle abf to abf' on n's side); since af < ac and ac is the shortest distance
from a to bn, bf' lies inside abn, so it meets am (bn ∥ am) at x'; copy back: the point x of bf
with bx ≡ bx' has bax ≡ bax' right.  (The proof does not use ce ⊥ bn.)
Footprint: A1–A8, `Upper3` and `Normal3` — no continuity. -/
theorem bolyai_9 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P0 Q0 A M B N C E : P}
    (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (hN : G.Cong N P0 N Q0) (h : G.BolyaiPar B N A M) (rA : G.Per B A M)
    (cC : G.Col B N C) (fC : ∀ Y, G.Col B N Y → G.Per A C Y)
    (nE : ¬ G.Cong E P0 E Q0) (ac : G.Acute A C E) :
    ∃ X, G.Per B A X ∧ G.OSP P0 Q0 X E ∧ G.OS B N X E := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have nAMB := h.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hB nAMB
  obtain ⟨nAN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have hBN : B ≠ N := Ne.symm h.2.1
  have hC : G.Cong C P0 C Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cC hBN hB hN
  have hAB : A ≠ B := by intro e; rw [e] at nAMB; exact nAMB (Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hMA : M ≠ A := Ne.symm (ne_of_not_col h3 h4 h6 h7 nAMB)
  have hAC : A ≠ C := by intro e; rw [← e] at cC; exact nAN (col_rot (col_rot cC))
  have hEC : E ≠ C := by intro e; rw [e] at nE; exact nE hC
  have nACE : ¬ G.Col A C E := fun k => nE (plane_col h1 h2 h3 h4 h5 h6 h7 k hAC hA hC)
  -- the perpendicular af to ce falls inside ace
  obtain ⟨F, oF, pF⟩ := acute_foot3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn nACE ac
  have hFC : F ≠ C := oF.1
  have nF : ¬ G.Cong F P0 F Q0 := fun hF => nE (in_of_out h1 h2 h3 h4 h5 h6 h7 (out_symm oF) hC hF)
  have hAF : A ≠ F := by intro e; rw [← e] at nF; exact nF hA
  have hFB : F ≠ B := by intro e; rw [e] at nF; exact nF hB
  -- af < ac
  have nAFC : ¬ G.Col A F C := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pF k with e | e
    · exact hAF e
    · exact hFC e.symm
  obtain ⟨P1, Q1, hPQ1, hA1, hF1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A F C
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hF1 hC1 nAFC
  have ltAF : G.Lt A F A C :=
    lt_of_T (per_lt b1 b2 b3 b4 b5 b6 b7 b8 b9 (A := ⟨A, hA1⟩) (F := ⟨F, hF1⟩) (C := ⟨C, hC1⟩)
      (per_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨A, hA1⟩) (b := ⟨F, hF1⟩) (c := ⟨C, hC1⟩) pF)
      (fun e => hAF (congrArg Subtype.val e)) (fun e => hFC (congrArg Subtype.val e).symm))
  -- turn abf into the plane: f' on n's side with abf' ≡ abf and bf' ≡ bf
  have nBAF : ¬ G.Col B A F := fun k => nF (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hAB) hB hA)
  have nBAN : ¬ G.Col B A N := fun k => nAN (col_swap h3 h4 h6 h7 k)
  obtain ⟨F1, cF1, osF1⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nBAF hAB nBAN
  have hF1 : G.Cong F1 P0 F1 Q0 := os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hAB) hB hA hN osF1
  have hF1B : F1 ≠ B := cF1.2.2.2.1
  obtain ⟨Fp, oFp, eFp⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF1B (Ne.symm hFB)
  have hFp : G.Cong Fp P0 Fp Q0 := in_of_out h1 h2 h3 h4 h5 h6 h7 oFp hB hF1
  have hFpB : Fp ≠ B := oFp.1
  have cFp : G.CongA A B F A B Fp :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 cF1 (out_refl h3 h4 hAB) (out_refl h3 h4 hFB)
      (out_refl h3 h4 hAB) oFp
  have eAFp : G.Cong A F A Fp := by
    obtain ⟨-, -, -, -, k⟩ := cFp
    exact k A F A Fp (out_refl h3 h4 hAB) (out_refl h3 h4 hFB) (out_refl h3 h4 hAB)
      (out_refl h3 h4 hFpB) (cong_refl h1 h2 B A) (cong_symm h1 h2 eFp)
  -- no point of bn is as close to a as f'
  have far : ∀ Y, G.Col B N Y → G.Le A Y A Fp → False := by
    intro Y cY l
    have hY : G.Cong Y P0 Y Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cY hBN hB hN
    have l1 : G.Le A C A Y :=
      le_of_T (per_le a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (C := ⟨C, hC⟩) (Y := ⟨Y, hY⟩)
        (per_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨A, hA⟩) (b := ⟨C, hC⟩) (c := ⟨Y, hY⟩) (fC Y cY)))
    have l2 : G.Le A C A F :=
      le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 l1 l)
        (cong_refl h1 h2 A C) (cong_symm h1 h2 eAFp)
    exact ltAF.2 (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 ltAF.1 l2)
  -- so bf' lies inside abn
  have osFp : G.OS B A Fp N :=
    os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osF1) (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
      (out_symm oFp))
  have nBAFp : ¬ G.Col B A Fp := by obtain ⟨_, t1, -⟩ := osFp; exact t1.1
  have noOut : ¬ G.Out B Fp N := fun o =>
    far Fp (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))) (le_refl h1 h2 h3 h4 A Fp)
  have inFp : G.InAngle Fp A B N := by
    rcases os_inangle a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (N := ⟨Fp, hFp⟩)
        (N' := ⟨N, hN⟩) nBAFp nBAN
        (os_to_T h1 h2 h3 h4 h5 h6 h7 (u := ⟨B, hB⟩) (v := ⟨A, hA⟩) (x := ⟨Fp, hFp⟩)
          (y := ⟨N, hN⟩) (Ne.symm hAB) osFp) with o | i | i
    · exact (noOut (out_T.1 o)).elim
    · exact (inangle_T h1 h2 h3 h4 h5 h6 h7).1 i
    · exfalso
      obtain ⟨-, -, -, Y, hAYFp, hY⟩ := (inangle_T h1 h2 h3 h4 h5 h6 h7).1 i
      rcases hY with eY | oY
      · rw [eY] at hAYFp; exact nBAFp (Or.inr (Or.inr (bs hAYFp)))
      · exact far Y (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oY)))
          (le_of_bet h1 h2 hAYFp)
  -- bf' meets am at x'
  obtain ⟨X', rB', rA'⟩ := h.2.2.2 Fp inFp noOut
  have hX'B : X' ≠ B := by intro e; rw [e] at rA'; exact nAMB (colray rA')
  have oX' : G.Out B X' Fp := by
    rcases rB' with e | o
    · exact (hX'B e).elim
    · exact o
  have hX'A : X' ≠ A := by intro e; rw [e] at oX'; exact nBAFp (col_of_out h3 h4 h6 h7 oX')
  have oAX' : G.Out A X' M := by
    rcases rA' with e | o
    · exact (hX'A e).elim
    · exact o
  -- copy back: x on bf with bx ≡ bx'
  obtain ⟨X, oX, eX⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hFB (Ne.symm hX'B)
  have hXB : X ≠ B := oX.1
  have cX : G.CongA A B X A B X' :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 cFp (out_refl h3 h4 hAB) oX (out_refl h3 h4 hAB) oX'
  have eAX : G.Cong A X A X' := by
    obtain ⟨-, -, -, -, k⟩ := cX
    exact k A X A X' (out_refl h3 h4 hAB) (out_refl h3 h4 hXB) (out_refl h3 h4 hAB)
      (out_refl h3 h4 hX'B) (cong_refl h1 h2 B A) eX
  have pX' : G.Per B A X' :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 rA)
      hMA (col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oAX'))))
  have pX : G.Per B A X :=
    per_cong3 h1 h2 h3 h4 h5 pX' ⟨cong_refl h1 h2 B A, cong_symm h1 h2 eX, cong_symm h1 h2 eAX⟩
  -- x is in the half-plane |nb|e
  have nBNE : ¬ G.Col B N E := fun k => nE (plane_col h1 h2 h3 h4 h5 h6 h7 k hBN hB hN)
  have osEX : G.OS B N E X :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBNE)
      cC (out_symm oF)) (Or.inr (Or.inl (bet_trivial h3 h4 N B))) (out_symm oX)
  -- and on e's side of the plane
  obtain ⟨Z, mZ⟩ := reflect_exists h1 h2 h4 C E
  have hZC : Z ≠ C := by intro e; rw [e] at mZ; exact hEC (h3 E C C mZ.2)
  have nZ : ¬ G.Cong Z P0 Z Q0 := fun hZ =>
    nE (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs mZ.1)) hZC hZ hC)
  have tsEZ : G.TSP P0 Q0 E Z := ⟨nE, nZ, C, hC, mZ.1⟩
  have tsX : G.TSP P0 Q0 X Z :=
    tsp_out h1 h2 h3 h4 h5 h6 h7 h8 (tsp_out h1 h2 h3 h4 h5 h6 h7 h8 tsEZ hC oF) hB oX
  exact ⟨X, pX, ⟨Z, tsX, tsEZ⟩, os_symm osEX⟩


/-! ### Bolyai §7 in space

Bolyai proves §7 for three lines not in one plane by turning the plane of bn and c about bc.
Here two facts of space take the place of the turning: two planes with a common point have a
second one (`planes_meet`, from `Normal3`), and a plane has two sides (`tsp_parity`). -/

/-- Through any point b of a plane go two points of it making a triangle with b.
Footprint: A1–A8. -/
theorem triple_at (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {P0 Q0 U V W B : P} (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0) (nUVW : ¬ G.Col U V W) :
    ∃ X Y, G.Cong X P0 X Q0 ∧ G.Cong Y P0 Y Q0 ∧ ¬ G.Col B X Y := by
  by_cases c1 : G.Col B U V
  · by_cases c2 : G.Col B U W
    · by_cases hBU : B = U
      · rw [hBU]; exact ⟨V, W, hV, hW, nUVW⟩
      · exact (nUVW (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBU (Or.inl (bet_trivial h3 h4 B U)) c1 c2)).elim
    · exact ⟨U, W, hU, hW, c2⟩
  · exact ⟨U, V, hU, hV, c1⟩

/-- **Two planes with a common point b have a second common point.**  By `Normal3` each plane
is the mirror plane of a point k ⊥ to it at b and the reflection of k in b (`plane_eq`); a
common perpendicular bx to bk₁ and bk₂ (`Normal3` again) lies in both.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem planes_meet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 U V W U' V' W' B : P} (_hPQ : P0 ≠ Q0) (_hPQ' : P1 ≠ Q1)
    (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) (hU' : G.Cong U' P1 U' Q1) (hV' : G.Cong V' P1 V' Q1)
    (hW' : G.Cong W' P1 W' Q1) (nUVW' : ¬ G.Col U' V' W') (hB : G.Cong B P0 B Q0)
    (hB' : G.Cong B P1 B Q1) : ∃ X, X ≠ B ∧ G.Cong X P0 X Q0 ∧ G.Cong X P1 X Q1 := by
  have normal : ∀ {P2 Q2 : P}, ∀ {U V W : P}, G.Cong U P2 U Q2 → G.Cong V P2 V Q2 →
      G.Cong W P2 W Q2 → ¬ G.Col U V W → G.Cong B P2 B Q2 →
      ∃ K, K ≠ B ∧ ∀ X, G.Per X B K → G.Cong X P2 X Q2 := by
    intro P2 Q2 U V W hU hV hW n hB2
    obtain ⟨X1, Y1, hX1, hY1, n1⟩ := triple_at h1 h2 h3 h4 h5 h6 h7 h8 (B := B) hU hV hW n
    obtain ⟨K, hKB, pX, pY⟩ := hn B X1 Y1
    obtain ⟨K', m⟩ := reflect_exists h1 h2 h4 B K
    have hKK' : K ≠ K' := by intro e; rw [← e] at m; exact hKB (h6 K B m.1)
    have onK : ∀ {X : P}, G.Per X B K → G.Cong X K X K' := fun {X} p => by
      obtain ⟨K2, m2, e2⟩ := p
      rw [reflect_unique h1 h2 h3 h5 m2 m] at e2; exact e2
    exact ⟨K, hKB, fun X pX' => plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hKK' (cong_left_comm h1 h2 m.2)
      (onK pX) (onK pY) hB2 hX1 hY1 n1 (onK pX')⟩
  obtain ⟨K1, -, f1⟩ := normal hU hV hW nUVW hB
  obtain ⟨K2, -, f2⟩ := normal hU' hV' hW' nUVW' hB'
  obtain ⟨X, hXB, p1, p2⟩ := hn B K1 K2
  exact ⟨X, hXB, f1 X (per_symm h1 h2 h3 h4 h5 h6 h7 p1), f2 X (per_symm h1 h2 h3 h4 h5 h6 h7 p2)⟩

/-- Two different planes share at most a line: a point x of both is on the line uv of two
common points, if some point z of the second plane is off the first.
Footprint: A1–A8 and `Upper3`. -/
theorem plane_meet_col (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 P1 Q1 U V X Z : P}
    (hPQ' : P1 ≠ Q1) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hX : G.Cong X P0 X Q0)
    (hU' : G.Cong U P1 U Q1) (hV' : G.Cong V P1 V Q1) (hX' : G.Cong X P1 X Q1)
    (hZ' : G.Cong Z P1 Z Q1) (nZ : ¬ G.Cong Z P0 Z Q0) : G.Col U V X := by
  by_contra n
  exact nZ (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ' hU' hV' hX' hU hV hX n hZ')

/-- "Opposite sides of a plane" is symmetric.  Footprint: A3, A4, A6, A7. -/
theorem tsp_symm (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {P0 Q0 X Y : P}
    (h : G.TSP P0 Q0 X Y) : G.TSP P0 Q0 Y X := by
  obtain ⟨nX, nY, T, hT, hb⟩ := h
  exact ⟨nY, nX, T, hT, bet_symm h3 h4 h6 h7 hb⟩

/-- The sides of a line uv of a plane, for points off the plane, are sides of the plane.
Footprint: A1–A7. -/
theorem ts_tsp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 U V X Y : P} (hUV : U ≠ V) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (nX : ¬ G.Cong X P0 X Q0) (nY : ¬ G.Cong Y P0 Y Q0)
    (ts : G.TS U V X Y) : G.TSP P0 Q0 X Y := by
  obtain ⟨-, -, T, cT, hb⟩ := ts
  exact ⟨nX, nY, T, plane_col h1 h2 h3 h4 h5 h6 h7 cT hUV hU hV, hb⟩

/-- Same side of a line uv of a plane, for points off the plane, is same side of the plane.
Footprint: A1–A7. -/
theorem os_osp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {P0 Q0 U V X Y : P} (hUV : U ≠ V) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (nX : ¬ G.Cong X P0 X Q0) (nY : ¬ G.Cong Y P0 Y Q0)
    (os : G.OS U V X Y) : G.OSP P0 Q0 X Y := by
  obtain ⟨C, ⟨-, nC, T, cT, hXTC⟩, ⟨-, -, T', cT', hYT'C⟩⟩ := os
  have hT : G.Cong T P0 T Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT hUV hU hV
  have hT' : G.Cong T' P0 T' Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cT' hUV hU hV
  have hCT : C ≠ T := by intro e; rw [e] at nC; exact nC cT
  have nCp : ¬ G.Cong C P0 C Q0 := fun hC =>
    nX (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bet_symm h3 h4 h6 h7 hXTC)) hCT hC hT)
  exact ⟨C, ⟨nX, nCp, T, hT, hXTC⟩, ⟨nY, nCp, T', hT', hYT'C⟩⟩

/-- Same side of uv is same side of vu.  Footprint: A3, A4, A6, A7. -/
theorem os_swap (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {U V A B : P}
    (h : G.OS U V A B) : G.OS V U A B := by
  obtain ⟨C, ⟨nA, nC, T, cT, hb⟩, ⟨nB, -, T', cT', hb'⟩⟩ := h
  have sw : ∀ {X : P}, G.Col V U X → G.Col U V X := fun k => col_swap h3 h4 h6 h7 k
  exact ⟨C, ⟨fun k => nA (sw k), fun k => nC (sw k), T, col_swap h3 h4 h6 h7 cT, hb⟩,
    ⟨fun k => nB (sw k), fun k => nC (sw k), T', col_swap h3 h4 h6 h7 cT', hb'⟩⟩

/-- **A plane has two sides** (SST 9.8 for planes): of three points off a plane, with x and y on
opposite sides, z is opposite to exactly one of them.  The plane σ through x, y, z meets the
plane in a line (`planes_meet`, `plane_eq`), and in σ this is SST chapter 9.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem tsp_parity (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P0 Q0 U V W X Y Z : P}
    (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) (nZ : ¬ G.Cong Z P0 Z Q0) (hXY : G.TSP P0 Q0 X Y) :
    (G.TSP P0 Q0 Y Z → ¬ G.TSP P0 Q0 X Z) ∧ (¬ G.TSP P0 Q0 Y Z → G.TSP P0 Q0 X Z) := by
  obtain ⟨nX, nY, T, hT, hXTY⟩ := hXY
  have hXT : X ≠ T := by intro e; rw [e] at nX; exact nX hT
  have hXY' : X ≠ Y := by intro e; rw [← e] at hXTY; exact hXT (h6 X T hXTY)
  -- the plane σ through x, y, z
  obtain ⟨P2, Q2, hPQ2, hX2, hY2, hZ2, K, hK2, nK⟩ : ∃ P2 Q2, P2 ≠ Q2 ∧ G.Cong X P2 X Q2 ∧
      G.Cong Y P2 Y Q2 ∧ G.Cong Z P2 Z Q2 ∧ ∃ K, G.Cong K P2 K Q2 ∧ ¬ G.Col X Y K := by
    by_cases c : G.Col X Y Z
    · obtain ⟨K, nK⟩ := not_col_exists h1 h2 h3 h4 h5 h6 h7 h8 hXY'
      obtain ⟨P2, Q2, hPQ2, hX2, hY2, hK2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn X Y K
      exact ⟨P2, Q2, hPQ2, hX2, hY2, plane_col h1 h2 h3 h4 h5 h6 h7 c hXY' hX2 hY2, K, hK2, nK⟩
    · obtain ⟨P2, Q2, hPQ2, hX2, hY2, hZ2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn X Y Z
      exact ⟨P2, Q2, hPQ2, hX2, hY2, hZ2, Z, hZ2, c⟩
  have hTs : G.Cong T P2 T Q2 := plane_bet h1 h2 h3 h4 h5 h6 h7 hXTY hX2 hY2
  -- σ meets the plane in the line t t₂
  obtain ⟨T2, hT2T, hT2s, hT2p⟩ :=
    planes_meet h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ2 hPQ hX2 hY2 hK2 nK hU hV hW nUVW hTs hT
  have off : ∀ {R : P}, ¬ G.Cong R P0 R Q0 → ¬ G.Col T T2 R := fun nR k =>
    nR (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hT2T) hT hT2p)
  have onl : ∀ {R : P}, G.Cong R P2 R Q2 → G.Cong R P0 R Q0 → G.Col T T2 R := fun hRs hRp =>
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hT hT2p hRp hTs hT2s hRs hX2 nX
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hX2 hY2 hK2 nK
  have toT : ∀ {R S : P} (hR : G.Cong R P2 R Q2) (hS : G.Cong S P2 S Q2), G.TSP P0 Q0 R S →
      (G.planeG P2 Q2).TS ⟨T, hTs⟩ ⟨T2, hT2s⟩ ⟨R, hR⟩ ⟨S, hS⟩ := by
    rintro R S hR hS ⟨nR, nS, Sx, hSx, hb⟩
    have hSxs : G.Cong Sx P2 Sx Q2 := plane_bet h1 h2 h3 h4 h5 h6 h7 hb hR hS
    exact ⟨off nR, off nS, ⟨Sx, hSxs⟩, onl hSxs hSx, hb⟩
  have ofT : ∀ {R S : P} (hR : G.Cong R P2 R Q2) (hS : G.Cong S P2 S Q2),
      (G.planeG P2 Q2).TS ⟨T, hTs⟩ ⟨T2, hT2s⟩ ⟨R, hR⟩ ⟨S, hS⟩ → ¬ G.Cong R P0 R Q0 →
      ¬ G.Cong S P0 S Q0 → G.TSP P0 Q0 R S := by
    rintro R S hR hS ⟨-, -, Sx, cS, hb⟩ nR nS
    exact ⟨nR, nS, Sx.1, plane_col h1 h2 h3 h4 h5 h6 h7 cS (Ne.symm hT2T) hT hT2p, hb⟩
  have tXY := toT hX2 hY2 ⟨nX, nY, T, hT, hXTY⟩
  constructor
  · intro hYZ hXZ
    exact l9_9 a1 a2 a3 a4 a5 a6 a7 a8 (toT hX2 hZ2 hXZ)
      (l9_8_1 tXY (ts_symm a3 a4 a6 a7 (toT hY2 hZ2 hYZ)))
  · intro nYZ
    rcases ts_or_os a1 a2 a3 a4 a5 a6 a7 a8 a9 (U := ⟨T, hTs⟩) (V := ⟨T2, hT2s⟩) (A := ⟨Y, hY2⟩)
        (B := ⟨Z, hZ2⟩) (off nY) (off nZ) with t | o
    · exact (nYZ (ofT hY2 hZ2 t nY nZ)).elim
    · exact ofT hX2 hZ2 (ts_symm a3 a4 a6 a7
        (l9_8_2 a1 a2 a3 a4 a5 a6 a7 a8 (ts_symm a3 a4 a6 a7 tXY) o)) nX nZ

/-- SST 9.8.2 for planes: opposite to x and on y's side means opposite.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem tsp_osp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P0 Q0 U V W X Y Z : P}
    (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) (hXY : G.TSP P0 Q0 X Y) (hYZ : G.OSP P0 Q0 Y Z) :
    G.TSP P0 Q0 X Z := by
  obtain ⟨R, hYR, hZR⟩ := hYZ
  have n1 : ¬ G.TSP P0 Q0 X R :=
    (tsp_parity h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hU hV hW nUVW hYR.2.1 hXY).1 hYR
  exact tsp_symm h3 h4 h6 h7 ((tsp_parity h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hU hV hW nUVW hXY.1 hZR).2
    (fun t => n1 (tsp_symm h3 h4 h6 h7 t)))

/-- SST 9.9 for planes: the two sides of a plane are disjoint.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem osp_not_tsp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P0 Q0 U V W X Y : P}
    (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) (h : G.OSP P0 Q0 X Y) : ¬ G.TSP P0 Q0 X Y := by
  obtain ⟨R, hXR, hYR⟩ := h
  exact (tsp_parity h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hU hV hW nUVW hYR.1 hXR).1 (tsp_symm h3 h4 h6 h7 hYR)

/-- "Same side of a plane" is transitive.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem osp_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P0 Q0 U V W X Y Z : P}
    (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0)
    (nUVW : ¬ G.Col U V W) (h : G.OSP P0 Q0 X Y) (h' : G.OSP P0 Q0 Y Z) : G.OSP P0 Q0 X Z := by
  obtain ⟨R, hXR, hYR⟩ := h
  exact ⟨R, hXR, tsp_symm h3 h4 h6 h7
    (tsp_osp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hU hV hW nUVW (tsp_symm h3 h4 h6 h7 hYR) h')⟩

/-- `ts_or_os` for points of a plane of space.  Footprint: A1–A8 and `Upper3`. -/
theorem ts_or_os3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 U V X Y : P} (hPQ : P0 ≠ Q0)
    (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hX : G.Cong X P0 X Q0)
    (hY : G.Cong Y P0 Y Q0) (nX : ¬ G.Col U V X) (nY : ¬ G.Col U V Y) :
    G.TS U V X Y ∨ G.OS U V X Y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hU hV hX nX
  rcases ts_or_os a1 a2 a3 a4 a5 a6 a7 a8 a9 (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) (A := ⟨X, hX⟩)
      (B := ⟨Y, hY⟩) nX nY with ⟨-, -, T, cT, hb⟩ | ⟨C, ⟨-, nC, T, cT, hb⟩, ⟨-, -, T', cT', hb'⟩⟩
  · exact Or.inl ⟨nX, nY, T.1, cT, hb⟩
  · exact Or.inr ⟨C.1, ⟨nX, nC, T.1, cT, hb⟩, ⟨nY, nC, T'.1, cT', hb'⟩⟩

/-- `os_inangle` for points of a plane of space.  Footprint: A1–A8 and `Upper3`. -/
theorem os_inangle3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 A B N N' : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hN : G.Cong N P0 N Q0)
    (hN' : G.Cong N' P0 N' Q0) (nN : ¬ G.Col B A N) (nN' : ¬ G.Col B A N')
    (os : G.OS B A N N') : G.Out B N N' ∨ G.InAngle N A B N' ∨ G.InAngle N' A B N := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hB hA hN nN
  have hBA : B ≠ A := ne_of_not_col h3 h4 h6 h7 nN
  rcases os_inangle a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (N := ⟨N, hN⟩)
      (N' := ⟨N', hN'⟩) nN nN' (os_to_T h1 h2 h3 h4 h5 h6 h7 (u := ⟨B, hB⟩) (v := ⟨A, hA⟩) (x := ⟨N, hN⟩)
        (y := ⟨N', hN'⟩) hBA os) with o | i | i
  · exact Or.inl (out_T.1 o)
  · exact Or.inr (Or.inl ((inangle_T h1 h2 h3 h4 h5 h6 h7).1 i))
  · exact Or.inr (Or.inr ((inangle_T h1 h2 h3 h4 h5 h6 h7).1 i))

/-- The parallel bn to am lies in every plane through a, m and b.  Footprint: A1–A8. -/
theorem par_in_plane (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {P0 Q0 A M B N : P} (hA : G.Cong A P0 A Q0)
    (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0) (h : G.BolyaiPar B N A M) :
    G.Cong N P0 N Q0 := by
  obtain ⟨nN, os⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  exact os_in_plane h1 h2 h3 h4 h5 h6 h7 (ne_of_not_col h3 h4 h6 h7 nN) hA hB hM os

/-- Parallel lines do not meet (`bolyai_par_line`) in space.  Footprint: A1–A8 and `Upper3`. -/
theorem par_line3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 A M B N Z : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (h : G.BolyaiPar B N A M) (hZ : G.Col B N Z) (hZ' : G.Col A M Z) : False := by
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h
  have hZp : G.Cong Z P0 Z Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 hZ' (ne_of_not_col h3 h4 h6 h7 h.1) hA hM
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hB h.1
  exact bolyai_par_line a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (M := ⟨M, hM⟩)
    (N := ⟨N, hN⟩) (Z := ⟨Z, hZp⟩)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h) hZ hZ'

/-- Parallelism is symmetric (`bolyai_par_symm`) in space.
Footprint: A1–A8, A11 and `Upper3`. -/
theorem par_symm3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3)
    {P0 Q0 A M C Q : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0)
    (hC : G.Cong C P0 C Q0) (h : G.BolyaiPar C Q A M) : G.BolyaiPar A M C Q := by
  have hQ := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hC h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hC h.1
  exact par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨A, hA⟩) (n := ⟨M, hM⟩) (a := ⟨C, hC⟩) (m := ⟨Q, hQ⟩)
    (bolyai_par_symm a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC⟩) (n := ⟨Q, hQ⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h))

/-- **Bolyai, Appendix §7, in space** ("Si bn ∥ am, et cp ∥ am: erit etiam bn ∥ cp"), also
when the three lines are not in one plane.  If c is in the plane α of am and bn, this is the
planar §7 (`bolyai_7_coplanar`).  Otherwise let β be the plane of am and c, γ that of bn and c,
δ that of a, b, c.
(1) cq lies in γ.  If not, the plane γ' of b, c, q meets α in a line through b
(`planes_meet`).  Its ray bt on n's side of ab does not run inside abn (it would meet am at a
point of γ' ∩ β off the line cq), so bn runs inside abt, and γ separates a from t.  t and q are
on one side of γ, since they are on one side of bc in γ' (both on n's side of δ).  So the segment
aq crosses γ at z; the ray cz runs inside acq, so it meets am, at a point of γ ∩ α — the line
bn, which does not meet am.
(2) A ray from b inside cbn crosses cn at x.  The plane η of a, b, x separates c from n, hence
from m, so cm crosses η at y.  The ray ay runs inside cam, so it meets cq (am ∥ cq, §5–§6) at z,
a point of η ∩ γ — the line bx — on n's side of bc: the ray bx meets cq.
Bolyai turns the plane of bn and c about bc until it leaves am; here `planes_meet` and the two
sides of a plane (`tsp_parity`) take the place of the turning.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_7_space (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C Q : P} (h : G.BolyaiPar B N A M) (h' : G.BolyaiPar C Q A M)
    (nC : ¬ G.Col B N C) : G.BolyaiPar B N C Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  -- α: the plane of am and bn
  obtain ⟨P0, Q0, hPQ0, hA0, hM0, hB0⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 h
  by_cases hC0 : G.Cong C P0 C Q0
  · exact bolyai_7_coplanar h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ0 hA0 hM0 hB0 hN0 hC0
      (par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hC0 h') h h' nC
  obtain ⟨nABN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  obtain ⟨nACQ, osQM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h'
  have nAMB := h.1
  have nAMC := h'.1
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABN
  have hAC : A ≠ C := ne_of_not_col h3 h4 h6 h7 nACQ
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMB
  have hCQ : C ≠ Q := Ne.symm h'.2.1
  have hBC : B ≠ C := by
    intro e; rw [e] at nC; exact nC (Or.inr (Or.inl (bet_trivial h3 h4 N C)))
  have nABC : ¬ G.Col A B C := fun k => hC0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAB hA0 hB0)
  have nBCN : ¬ G.Col B C N := fun k => nC (swap23 k)
  -- β: am and c; γ: bn and c; δ: a, b, c
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  have hQ1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hC1 h'
  obtain ⟨P2, Q2, hPQ2, hB2, hN2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn B N C
  obtain ⟨P3, Q3, hPQ3, hA3, hB3, hC3⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A B C
  have nB1 : ¬ G.Cong B P1 B Q1 := fun hB1 =>
    hC0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hB1 hA0 hM0 hB0 nAMB hC1)
  have nA2 : ¬ G.Cong A P2 A Q2 := fun hA2 =>
    hC0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hA2 hB2 hN2 hA0 hB0 hN0 nABN hC2)
  -- the planes meet in the lines
  have cAG : ∀ {X : P}, G.Cong X P0 X Q0 → G.Cong X P2 X Q2 → G.Col B N X := fun hX0 hX2 =>
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ0 hB2 hN2 hX2 hB0 hN0 hX0 hA0 nA2
  have cAB : ∀ {X : P}, G.Cong X P0 X Q0 → G.Cong X P1 X Q1 → G.Col A M X := fun hX0 hX1 =>
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hX0 hA1 hM1 hX1 hC1 hC0
  have cAD : ∀ {X : P}, G.Cong X P0 X Q0 → G.Cong X P3 X Q3 → G.Col A B X := fun hX0 hX3 =>
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ3 hA0 hB0 hX0 hA3 hB3 hX3 hC3 hC0
  have cBD : ∀ {X : P}, G.Cong X P1 X Q1 → G.Cong X P3 X Q3 → G.Col A C X := fun hX1 hX3 =>
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ3 hA1 hC1 hX1 hA3 hC3 hX3 hB3 nB1
  have LD1 : ∀ {Y : P}, G.Col B N Y → G.Col A M Y → False := fun k k' =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ0 hA0 hM0 hB0 h k k'
  have LD2 : ∀ {Y : P}, G.Col C Q Y → G.Col A M Y → False := fun k k' =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hC1 h' k k'
  have nBCQ : ¬ G.Col B C Q := fun k => nB1 (plane_col h1 h2 h3 h4 h5 h6 h7 (col_rot k) hCQ hC1 hQ1)
  -- n, m, q on one side of δ
  have nN3 : ¬ G.Cong N P3 N Q3 := fun hN3 => nABN (cAD hN0 hN3)
  have nM3 : ¬ G.Cong M P3 M Q3 := fun hM3 => nAMB (swap23 (cAD hM0 hM3))
  have nQ3 : ¬ G.Cong Q P3 Q Q3 := fun hQ3 => nACQ (cBD hQ1 hQ3)
  have ospNQ : G.OSP P3 Q3 N Q :=
    osp_trans h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ3 hA3 hB3 hC3 nABC (os_osp h1 h2 h3 h4 h5 h6 h7 hAB hA3 hB3 nN3 nM3 osNM)
      (os_osp h1 h2 h3 h4 h5 h6 h7 hAC hA3 hC3 nM3 nQ3 (os_symm osQM))
  -- (1) cq lies in γ
  have hQ2 : G.Cong Q P2 Q Q2 := by
    by_contra nQ2
    obtain ⟨P4, Q4, hPQ4, hB4, hC4, hQ4⟩ := plane_through h1 h2 h3 h4 h5 h6 hn B C Q
    have nN4 : ¬ G.Cong N P4 N Q4 := fun hN4 =>
      nQ2 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ4 hB4 hC4 hN4 hB2 hC2 hN2 nBCN hQ4)
    obtain ⟨T0, hT0B, hT04, hT00⟩ :=
      planes_meet h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ4 hPQ0 hB4 hC4 hQ4 nBCQ hA0 hM0 hB0 nAMB hB4 hB0
    have line4 : ∀ {X : P}, G.Col B T0 X → G.Cong X P4 X Q4 := fun k =>
      plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hT0B) hB4 hT04
    have line0 : ∀ {X : P}, G.Col B T0 X → G.Cong X P0 X Q0 := fun k =>
      plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hT0B) hB0 hT00
    have nABT0 : ¬ G.Col A B T0 := fun k =>
      nB1 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ4 (line4 (col_rot k)) hC4 hQ4 hA1 hC1 hQ1 nACQ hB4)
    -- the ray bt of γ' ∩ α on n's side of ab
    obtain ⟨T, hT4, hT0', hTB, osTN⟩ : ∃ T, G.Cong T P4 T Q4 ∧ G.Cong T P0 T Q0 ∧ T ≠ B ∧
        G.OS A B T N := by
      rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ0 hA0 hB0 hT00 hN0 nABT0 nABN with ts | os
      · obtain ⟨T, mT⟩ := reflect_exists h1 h2 h4 B T0
        have hTB : T ≠ B := by intro e; rw [e] at mT; exact hT0B (h3 T0 B B mT.2)
        have cT : G.Col B T0 T := Or.inr (Or.inr (bs mT.1))
        have nABT : ¬ G.Col A B T := fun k =>
          nABT0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hTB) (col_rot k) (Or.inr (Or.inl (bet_trivial h3 h4 T B)))
            (Or.inr (Or.inr mT.1)))
        exact ⟨T, line4 cT, line0 cT, hTB, l9_8_1
          ⟨nABT, nABT0, B, Or.inl (bet_trivial h3 h4 A B), bs mT.1⟩ (ts_symm h3 h4 h6 h7 ts)⟩
      · exact ⟨T0, hT04, hT00, hT0B, os⟩
    have nABT : ¬ G.Col A B T := by obtain ⟨_, t, -⟩ := osTN; exact t.1
    have nBNT : ¬ G.Col B N T := fun k =>
      nN4 (plane_col h1 h2 h3 h4 h5 h6 h7 (swap23 k) (Ne.symm hTB) hB4 hT4)
    rcases os_inangle3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ0 hA0 hB0 hT0' hN0 (fun k => nABT (col_swap h3 h4 h6 h7 k))
        (fun k => nABN (col_swap h3 h4 h6 h7 k)) (os_swap h3 h4 h6 h7 osTN) with o | i | i
    · exact nBNT (swap23 (col_of_out h3 h4 h6 h7 o))
    · -- bt inside abn would meet am, at a point of γ' ∩ β
      have noOut : ¬ G.Out B T N := fun o => nBNT (swap23 (col_of_out h3 h4 h6 h7 o))
      obtain ⟨Y, rB, rA⟩ := h.2.2.2 T i noOut
      have hY4 : G.Cong Y P4 Y Q4 := by
        rcases rB with e | o
        · rw [e]; exact hB4
        · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hB4 hT4
      have hY1 : G.Cong Y P1 Y Q1 := by
        rcases rA with e | o
        · rw [e]; exact hA1
        · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hA1 hM1
      exact LD2 (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ4 hC1 hQ1 hY1 hC4 hQ4 hY4 hB4 nB1) (colray rA)
    · -- bn runs inside abt: γ separates a from t
      obtain ⟨-, -, -, N', hAN'T, hN'⟩ := i
      have hN'B : N' ≠ B := by intro e; rw [e] at hAN'T; exact nABT (Or.inl hAN'T)
      have oN' : G.Out B N' N := by
        rcases hN' with e | o
        · exact (hN'B e).elim
        · exact o
      have hN'2 : G.Cong N' P2 N' Q2 := in_of_out h1 h2 h3 h4 h5 h6 h7 oN' hB2 hN2
      have nT2 : ¬ G.Cong T P2 T Q2 := fun hT2 => nBNT (cAG hT0' hT2)
      have tsAT : G.TSP P2 Q2 A T := ⟨nA2, nT2, N', hN'2, hAN'T⟩
      -- t and q are on one side of γ
      have nT3 : ¬ G.Cong T P3 T Q3 := fun hT3 => nABT (cAD hT0' hT3)
      have ospTQ : G.OSP P3 Q3 T Q :=
        osp_trans h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ3 hA3 hB3 hC3 nABC (os_osp h1 h2 h3 h4 h5 h6 h7 hAB hA3 hB3 nT3 nN3 osTN) ospNQ
      have nBCT : ¬ G.Col B C T := fun k =>
        hC0 (plane_col h1 h2 h3 h4 h5 h6 h7 (swap23 k) (Ne.symm hTB) hB0 hT0')
      have osBC : G.OS B C T Q := by
        rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ4 hB4 hC4 hT4 hQ4 nBCT nBCQ with t | o
        · exact (osp_not_tsp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ3 hA3 hB3 hC3 nABC ospTQ
            (ts_tsp h1 h2 h3 h4 h5 h6 h7 hBC hB3 hC3 nT3 nQ3 t)).elim
        · exact o
      -- so aq crosses γ at z
      obtain ⟨-, -, Z, hZ2, hAZQ⟩ := tsp_osp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ2 hB2 hN2 hC2 nC tsAT
        (os_osp h1 h2 h3 h4 h5 h6 h7 hBC hB2 hC2 nT2 nQ2 osBC)
      have hZ1 : G.Cong Z P1 Z Q1 := plane_bet h1 h2 h3 h4 h5 h6 h7 hAZQ hA1 hQ1
      have hZQ : Z ≠ Q := by intro e; rw [e] at hZ2; exact nQ2 hZ2
      have hZC : Z ≠ C := by intro e; rw [e] at hAZQ; exact nACQ (Or.inl hAZQ)
      have nOut : ¬ G.Out C Z Q := fun o =>
        nACQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hZQ (Or.inr (Or.inr hAZQ)) (col_rot (col_of_out h3 h4 h6 h7 o))
          (Or.inl (bet_trivial h3 h4 Z Q)))
      have inZ : G.InAngle Z A C Q :=
        ⟨hAC, Ne.symm hCQ, hZC, Z, hAZQ, Or.inr (out_refl h3 h4 hZC)⟩
      -- the ray cz meets am, on the line bn
      obtain ⟨Y, rC, rA⟩ := h'.2.2.2 Z inZ nOut
      have hY2 : G.Cong Y P2 Y Q2 := by
        rcases rC with e | o
        · rw [e]; exact hC2
        · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hC2 hZ2
      have hY0 : G.Cong Y P0 Y Q0 := by
        rcases rA with e | o
        · rw [e]; exact hA0
        · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hA0 hM0
      exact LD1 (cAG hY0 hY2) (colray rA)
  -- q is on n's side of bc
  have osNQ : G.OS B C N Q := by
    rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hB2 hC2 hN2 hQ2 nBCN nBCQ with t | o
    · exact (osp_not_tsp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ3 hA3 hB3 hC3 nABC ospNQ
        (ts_tsp h1 h2 h3 h4 h5 h6 h7 hBC hB3 hC3 nN3 nQ3 t)).elim
    · exact o
  refine ⟨fun k => nB1 (plane_col h1 h2 h3 h4 h5 h6 h7 k hCQ hC1 hQ1), h.2.1, ?_, ?_⟩
  · -- the rays do not meet: a common point would be on am
    rintro ⟨X, rB, rC⟩
    have hX0 : G.Cong X P0 X Q0 := by
      rcases rB with e | o
      · rw [e]; exact hB0
      · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hB0 hN0
    have hX1 : G.Cong X P1 X Q1 := by
      rcases rC with e | o
      · rw [e]; exact hC1
      · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hC1 hQ1
    exact LD1 (colray rB) (cAB hX0 hX1)
  -- (2) a ray bx inside cbn meets cq
  rintro Pp ⟨-, -, -, X', hCX'N, hx⟩ hno
  have hX'B : X' ≠ B := by intro e; rw [e] at hCX'N; exact nC (Or.inr (Or.inr hCX'N))
  have oX' : G.Out B X' Pp := by
    rcases hx with e | o
    · exact (hX'B e).elim
    · exact o
  by_cases hX'C : X' = C
  · rw [hX'C] at oX'; exact ⟨C, Or.inr oX', Or.inl rfl⟩
  have hX'N : X' ≠ N := by intro e; rw [e] at oX'; exact hno (out_symm oX')
  have hNC : N ≠ C := by intro e; rw [e] at nC; exact nC (Or.inl (bet_trivial h3 h4 B C))
  have hX'2 : G.Cong X' P2 X' Q2 := plane_bet h1 h2 h3 h4 h5 h6 h7 hCX'N hC2 hN2
  have nX'0 : ¬ G.Cong X' P0 X' Q0 := fun hX'0 =>
    nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX'N) (col_rot (cAG hX'0 hX'2))
      (Or.inr (Or.inl (bet_trivial h3 h4 X' N))) (Or.inl (bs hCX'N)))
  have nABX' : ¬ G.Col A B X' := fun k => nX'0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAB hA0 hB0)
  have nBCX' : ¬ G.Col B C X' := fun k =>
    nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX'C) (col_rot k) (Or.inl hCX'N)
      (Or.inr (Or.inl (bet_trivial h3 h4 X' C))))
  -- η: the plane of a, b, x separates c from n, hence from m
  obtain ⟨P5, Q5, hPQ5, hA5, hB5, hX'5⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A B X'
  have nC5 : ¬ G.Cong C P5 C Q5 := fun hC5 =>
    nA2 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ5 hB5 hC5 hX'5 hB2 hC2 hX'2 nBCX' hA5)
  have nN5 : ¬ G.Cong N P5 N Q5 := fun hN5 =>
    nX'0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ5 hA5 hB5 hN5 hA0 hB0 hN0 nABN hX'5)
  have nM5 : ¬ G.Cong M P5 M Q5 := fun hM5 =>
    nX'0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ5 hA5 hM5 hB5 hA0 hM0 hB0 nAMB hX'5)
  obtain ⟨-, -, Y1, hY15, hCY1M⟩ := tsp_osp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ5 hA5 hB5 hX'5 nABX'
    (⟨nC5, nN5, X', hX'5, hCX'N⟩ : G.TSP P5 Q5 C N) (os_osp h1 h2 h3 h4 h5 h6 h7 hAB hA5 hB5 nN5 nM5 osNM)
  have hY1A : Y1 ≠ A := by intro e; rw [e] at hCY1M; exact nAMC (Or.inr (Or.inr hCY1M))
  have hY1M : Y1 ≠ M := by intro e; rw [e] at hY15; exact nM5 hY15
  have nOutY : ¬ G.Out A Y1 M := fun o =>
    nAMC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hY1M (col_rot (col_of_out h3 h4 h6 h7 o)) (Or.inl (bet_trivial h3 h4 Y1 M))
      (Or.inr (Or.inr hCY1M)))
  have inY : G.InAngle Y1 C A M :=
    ⟨Ne.symm hAC, Ne.symm hAM, hY1A, Y1, hCY1M, Or.inr (out_refl h3 h4 hY1A)⟩
  -- the ray ay meets cq (am ∥ cq) at z, a point of η ∩ γ
  obtain ⟨Z, rA, rC⟩ := (par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hC1 h').2.2.2 Y1 inY nOutY
  have hZ5 : G.Cong Z P5 Z Q5 := by
    rcases rA with e | o
    · rw [e]; exact hA5
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hA5 hY15
  have hZ2 : G.Cong Z P2 Z Q2 := by
    rcases rC with e | o
    · rw [e]; exact hC2
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hC2 hQ2
  have hZ1 : G.Cong Z P1 Z Q1 := by
    rcases rC with e | o
    · rw [e]; exact hC1
    · exact in_of_out h1 h2 h3 h4 h5 h6 h7 o hC1 hQ1
  have hZC : Z ≠ C := by intro e; rw [e] at hZ5; exact nC5 hZ5
  have hZB : Z ≠ B := by intro e; rw [e] at hZ1; exact nB1 hZ1
  have oZ : G.Out C Z Q := by
    rcases rC with e | o
    · exact (hZC e).elim
    · exact o
  have cZ : G.Col B X' Z := plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ5 hB2 hX'2 hZ2 hB5 hX'5 hZ5 hA5 nA2
  -- on n's side of bc, so on the ray bx
  have nBCZ : ¬ G.Col B C Z := fun k => nB1 (plane_col h1 h2 h3 h4 h5 h6 h7 (col_rot k) (Ne.symm hZC) hC1 hZ1)
  have cBCC : G.Col B C C := Or.inl (bet_trivial h3 h4 B C)
  have osX'Z : G.OS B C X' Z :=
    os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBCN) cBCC
      ⟨hNC, hX'C, Or.inr hCX'N⟩)) osNQ) (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nBCQ) cBCC (out_symm oZ))
  have oZX' : G.Out B Z X' := by
    rcases bet_or_out h3 h4 h6 h7 hZB hX'B (col_rot (col_rot cZ)) with hb | o
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nBCZ, nBCX', B, Or.inr (Or.inl (bet_trivial h3 h4 C B)), hb⟩
        (os_symm osX'Z)).elim
    · exact o
  exact ⟨Z, Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oZX' oX'), rC⟩


/-! ### Bolyai §10: corresponding points in space -/

/-- **Corresponding parallels** (Bolyai's bn ≏ am, from §5–§6): bn ∥ am, and the segment ab makes
equal angles with them, abn ≡ bam. -/
abbrev Corr (G : Tarski P) (B N A M : P) : Prop :=
  G.BolyaiPar B N A M ∧ G.CongA A B N B A M

/-- **The two bisecting planes meet** — the step of Bolyai's §10 that he refers to §9 without
stating the angle condition §9 needs: if b and c correspond to a (bn ≏ am, cq ≏ am), with c off
the plane of am and b, some point f is equidistant from a, b and c (the planes bisecting ab and
ac at right angles meet).  It holds in Euclidean and in hyperbolic space.  `bisectMeet_of_right`
derives it through §9 except when one of two dihedral angles is right; that case
(`BisectMeetRight`) is proved separately, by moving to other points of F
(`bisectMeetRight_holds`). -/
def BisectMeet (G : Tarski P) : Prop :=
  ∀ A M B N C Q P0 Q0 : P, P0 ≠ Q0 → G.Cong A P0 A Q0 → G.Cong M P0 M Q0 → G.Cong B P0 B Q0 →
    ¬ G.Cong C P0 C Q0 → G.Corr B N A M → G.Corr C Q A M → ∃ F, G.Cong F A F B ∧ G.Cong F A F C

/-- **The angle of a parallel depends only on the figure** (the converse direction of §8):
if bn and cq are both parallel to ot, ob ≡ oc and bot ≡ cot, then obn ≡ ocq.  Copy obn at c on
t's side; that ray is parallel to ot — a point x of ot seen from b and from c gives congruent
triangles obx, ocx (SAS) — so it is cq (§1, uniqueness).  Footprint: A1–A9. -/
theorem par_cong_angle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {B N C Q O T : P} (h : G.BolyaiPar B N O T)
    (h' : G.BolyaiPar C Q O T) (e : G.Cong O B O C) (c : G.CongA B O T C O T) :
    G.CongA O B N O C Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have colray : ∀ {O R Z : P}, G.OnRay O R Z → G.Col O R Z := fun {O R Z} r => by
    rcases r with e | o
    · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R O))
    · exact col_rot (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 o))
  obtain ⟨nOBN, osNT⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nOTB := h.1
  have nOTC := h'.1
  have hBN : N ≠ B := h.2.1
  have hOB : O ≠ B := fun e' => nOTB (by rw [e']; exact Or.inr (Or.inl (bet_trivial h3 h4 T B)))
  have hOC : O ≠ C := fun e' => nOTC (by rw [e']; exact Or.inr (Or.inl (bet_trivial h3 h4 T C)))
  -- SAS for the points of the ray ot
  have sas : ∀ {X : P}, G.Out O X T → G.CongA O B X O C X := fun {X} oX => by
    have hXB : X ≠ B := fun e' => nOTB (by rw [← e']; exact col_of_out h3 h4 h6 h7 (out_symm oX))
    have hXC : X ≠ C := fun e' => nOTC (by rw [← e']; exact col_of_out h3 h4 h6 h7 (out_symm oX))
    have hXO : X ≠ O := oX.1
    have cX : G.CongA B O X C O X := conga_out h1 h2 h3 h4 h5 h6 h7 h8 c (out_refl h3 h4 (Ne.symm hOB)) oX
      (out_refl h3 h4 (Ne.symm hOC)) oX
    obtain ⟨-, -, -, -, k⟩ := cX
    have eX : G.Cong B X C X := k B X C X (out_refl h3 h4 (Ne.symm hOB)) (out_refl h3 h4 hXO)
      (out_refl h3 h4 (Ne.symm hOC)) (out_refl h3 h4 hXO) e (cong_refl h1 h2 O X)
    exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hOB) (out_refl h3 h4 hXB) (out_refl h3 h4 hOC)
      (out_refl h3 h4 hXC) (cong_comm h1 h2 e) eX (cong_refl h1 h2 O X)
  -- copy obn at c, on t's side of co
  have nBON : ¬ G.Col B O N := fun k => nOBN (col_swap h3 h4 h6 h7 k)
  have nCOT : ¬ G.Col C O T := fun k => nOTC (col_rot k)
  obtain ⟨N1, c1, osN1⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nBON hOC nCOT
  have nCON1 : ¬ G.Col C O N1 := by obtain ⟨_, t, -⟩ := osN1; exact t.1
  have hN1C : N1 ≠ C := c1.2.2.2.1
  have hN1O : N1 ≠ O := fun e' => nCON1 (by rw [e']; exact Or.inl (bet_trivial h3 h4 C O))
  have p1 : G.BolyaiPar C N1 O T := by
    refine ⟨nOTC, hN1C, ?_, ?_⟩
    · rintro ⟨X, rC, rO⟩
      have hXC : X ≠ C := by intro e'; rw [e'] at rO; exact nOTC (colray rO)
      have oCX : G.Out C X N1 := by
        rcases rC with e' | o
        · exact (hXC e').elim
        · exact o
      have hXO : X ≠ O := by
        intro e'; rw [e'] at oCX
        exact nBON (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 c1 oCX))
      have oOX : G.Out O X T := by
        rcases rO with e' | o
        · exact (hXO e').elim
        · exact o
      have cX : G.CongA O B X O B N := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (sas oOX) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
        (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hOC hN1C) (out_refl h3 h4 hOC) oCX (out_refl h3 h4 hOC)
          (out_refl h3 h4 hN1C)) (conga_symm h1 h2 c1))
      have osXN : G.OS B O X N := os_swap h3 h4 h6 h7 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 osNT
        (Or.inr (Or.inl (bet_trivial h3 h4 B O))) (out_symm oOX)))
      exact h.2.2.1 ⟨X, Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cX osXN), rO⟩
    · intro Pp hin hno
      by_cases oG : G.Out C O Pp
      · exact ⟨O, Or.inr oG, Or.inl rfl⟩
      have osP : G.OS C O N1 Pp := by
        obtain ⟨-, -, -, X0, hOX0N1, hX0⟩ := hin
        rcases hX0 with e' | o
        · rw [e'] at hOX0N1; exact (nCON1 (Or.inr (Or.inr (bs hOX0N1)))).elim
        have hX0O : X0 ≠ O := by intro e'; rw [e'] at o; exact oG o
        exact os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nCON1) (Or.inl (bet_trivial h3 h4 C O))
          ⟨hN1O, hX0O, Or.inr hOX0N1⟩) (Or.inr (Or.inl (bet_trivial h3 h4 O C))) o
      obtain ⟨P', inP', noP', cP'⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nCON1 (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 hin hno)
        (conga_symm h1 h2 c1)
      have hP'B : P' ≠ B := inP'.2.2.1
      obtain ⟨X, rB, rO⟩ := h.2.2.2 P' inP' noP'
      by_cases hXO : X = O
      · rw [hXO] at rB
        rcases rB with e' | o
        · exact (hOB e').elim
        · exact ⟨O, Or.inr (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cP' o), Or.inl rfl⟩
      have oOX : G.Out O X T := by
        rcases rO with e' | o
        · exact (hXO e').elim
        · exact o
      have hXB : X ≠ B := fun e' => nOTB (by rw [← e']; exact col_of_out h3 h4 h6 h7 (out_symm oOX))
      have oBX : G.Out B X P' := by
        rcases rB with e' | o
        · exact (hXB e').elim
        · exact o
      have cX : G.CongA O C X O C Pp := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 (sas oOX))
        (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hOB hP'B) (out_refl h3 h4 hOB) oBX
          (out_refl h3 h4 hOB) (out_refl h3 h4 hP'B)) (conga_symm h1 h2 cP'))
      have osXP : G.OS C O X Pp :=
        os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nCOT)
          (Or.inl (bet_trivial h3 h4 C O)) (out_symm oOX))) (os_symm osN1)) osP
      exact ⟨X, Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cX osXP), rO⟩
  exact conga_out h1 h2 h3 h4 h5 h6 h7 h8 c1 (out_refl h3 h4 hOB) (out_refl h3 h4 hBN) (out_refl h3 h4 hOC)
    (out_symm (bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 h'))

/-- `par_cong_angle` for points of a plane of space.  Footprint: A1–A8 and `Upper3`. -/
theorem par_cong_angle3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 B N C Q O T : P} (hPQ : P0 ≠ Q0)
    (hB : G.Cong B P0 B Q0) (hN : G.Cong N P0 N Q0) (hC : G.Cong C P0 C Q0)
    (hQ : G.Cong Q P0 Q Q0) (hO : G.Cong O P0 O Q0) (hT : G.Cong T P0 T Q0)
    (h : G.BolyaiPar B N O T) (h' : G.BolyaiPar C Q O T) (e : G.Cong O B O C)
    (c : G.CongA B O T C O T) : G.CongA O B N O C Q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hO hT hB h.1
  exact (conga_T h1 h2 h3 h4 h5 h6 h7).1 (par_cong_angle a1 a2 a3 a4 a5 a6 a7 a8 a9 (B := ⟨B, hB⟩)
    (N := ⟨N, hN⟩) (C := ⟨C, hC⟩) (Q := ⟨Q, hQ⟩) (O := ⟨O, hO⟩) (T := ⟨T, hT⟩)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨O, hO⟩) (m := ⟨T, hT⟩) h)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC⟩) (n := ⟨Q, hQ⟩) (a := ⟨O, hO⟩) (m := ⟨T, hT⟩) h') e
    ((conga_T h1 h2 h3 h4 h5 h6 h7).2 c))

/-- **The parallel from a point is unique in space**: two rays from f parallel to am coincide
(both lie in the plane of am and f).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem omega_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A M F S S' : P}
    (h : G.BolyaiPar F S A M) (h' : G.BolyaiPar F S' A M) : G.Out F S S' := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hF⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M F
  have hS := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hF h
  have hS' := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hF h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hF h.1
  exact out_T.1 (bolyai_par_unique a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨F, hF⟩)
    (M := ⟨M, hM⟩) (N := ⟨S, hS⟩) (N' := ⟨S', hS'⟩)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨F, hF⟩) (n := ⟨S, hS⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨F, hF⟩) (n := ⟨S', hS'⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h'))

/-- **A plane holding one parallel to am holds the parallel from each of its points**: if dx ∥ am
lies in a plane, the parallel to am from a point f of the plane (off the line am) lies in it too —
on the line dx by §2, elsewhere as the parallel to dx in the plane, which is ∥ am by §7.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem omega_in_plane (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M D X F : P} (hPQ : P0 ≠ Q0) (hD : G.Cong D P0 D Q0)
    (hX : G.Cong X P0 X Q0) (hF : G.Cong F P0 F Q0) (h : G.BolyaiPar D X A M)
    (nF : ¬ G.Col A M F) : ∃ S, G.Cong S P0 S Q0 ∧ G.BolyaiPar F S A M := by
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hD1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M D
  have hX1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hD1 h
  have hDX : D ≠ X := Ne.symm h.2.1
  by_cases cF : G.Col D X F
  · have hF1 : G.Cong F P1 F Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cF hDX hD1 hX1
    by_cases hFD : F = D
    · rw [hFD]; exact ⟨X, hX, h⟩
    rcases bet_or_out h3 h4 h6 h7 hFD (Ne.symm hDX) (col_rot (col_rot cF)) with hb | o
    · have hFX : F ≠ X := by intro e; rw [e] at hb; exact hDX (h6 X D hb).symm
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
        plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hD1 h.1
      exact ⟨X, hX, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 (b := ⟨F, hF1⟩) (n := ⟨X, hX1⟩) (a := ⟨A, hA1⟩)
        (m := ⟨M, hM1⟩) (bolyai_par_src a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (X := ⟨D, hD1⟩)
          (Y := ⟨F, hF1⟩) (R := ⟨X, hX1⟩) (C := ⟨A, hA1⟩) (Q := ⟨M, hM1⟩)
          (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨D, hD1⟩) (n := ⟨X, hX1⟩) (a := ⟨A, hA1⟩) (m := ⟨M, hM1⟩) h)
          (Or.inr hb) (fun e => hFX (congrArg Subtype.val e)))⟩
    · obtain ⟨R', p, -, cR'⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 h (Or.inr o)
      exact ⟨R', plane_col h1 h2 h3 h4 h5 h6 h7 cR' hDX hD hX, p⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
      plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hD hX hF cF
    obtain ⟨S, pS⟩ := bolyai_par_exists a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨D, hD⟩)
      (B := ⟨F, hF⟩) (M := ⟨X, hX⟩) cF
    have p' : G.BolyaiPar F S.1 D X :=
      par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨F, hF⟩) (n := S) (a := ⟨D, hD⟩) (m := ⟨X, hX⟩) pS
    have q : G.BolyaiPar A M F S.1 := bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
      (par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hD1 h) p' nF
    obtain ⟨P2, Q2, hPQ2, hF2, hS2, hA2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn F S.1 A
    exact ⟨S.1, S.2, par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ2 hF2 hS2 hA2 q⟩

/-- **§8 gives a parallel in the plane bisecting ab**: if bn ≏ am, the perpendicular dx to ab at
its midpoint d (in the plane of am and b) is parallel to am, and all of it is equidistant from a
and b.  Footprint: A1–A8, A11 and `Upper3`. -/
theorem corr_bisector (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3)
    {P0 Q0 A M B N : P} (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0)
    (hB : G.Cong B P0 B Q0) (h : G.Corr B N A M) :
    ∃ D X, G.Cong D P0 D Q0 ∧ G.Cong X P0 X Q0 ∧ G.Cong D A D B ∧ G.Cong X A X B ∧
      G.BolyaiPar D X A M ∧ G.Midpoint D A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h.1
  have sA : G.BolyaiPar A M B N := par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1
  have nAMB := h.1.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨D, mD⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  have hDA : D ≠ A := by
    intro e; rw [e] at mD; exact hAB (h3 A B A (cong_symm h1 h2 mD.2))
  have cD : G.Col A B D := Or.inr (Or.inl (bs mD.1))
  have nDAM : ¬ G.Col D A M := fun k =>
    nAMB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hDA (Or.inl (bet_trivial h3 h4 D A)) k (col_rot (col_rot cD)))
  obtain ⟨X, pX, osX⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nDAM
  have hD : G.Cong D P0 D Q0 := plane_bet h1 h2 h3 h4 h5 h6 h7 mD.1 hA hB
  have hX : G.Cong X P0 X Q0 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hDA hD hA hM (os_symm osX)
  have nDAX : ¬ G.Col D A X := by obtain ⟨_, -, t⟩ := osX; exact t.1
  have hXD : X ≠ D := fun e => nDAX (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 A D)))
  have per2 : G.Per X D A := per_symm h1 h2 h3 h4 h5 h6 h7 pX
  have os2 : G.OS A B X M := os_sub h1 h2 h3 h4 h5 h6 h7 h8 hAB cD (Or.inr (Or.inl (bet_trivial h3 h4 B A))) hDA
    (os_symm osX)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB nAMB
  have r : G.BolyaiPar A M D X := par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨A, hA⟩) (n := ⟨M, hM⟩)
    (a := ⟨D, hD⟩) (m := ⟨X, hX⟩) (bolyai_8 a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨D, hD⟩)
      (B := ⟨A, hA⟩) (C := ⟨B, hB⟩) (M := ⟨X, hX⟩) (N := ⟨M, hM⟩) (Q := ⟨N, hN⟩)
      (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨A, hA⟩) (n := ⟨M, hM⟩) (a := ⟨B, hB⟩) (m := ⟨N, hN⟩) sA)
      ((conga_T h1 h2 h3 h4 h5 h6 h7).2 (conga_symm h1 h2 h.2)) mD
      (per_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨X, hX⟩) (b := ⟨D, hD⟩) (c := ⟨A, hA⟩) per2)
      (fun e => hXD (congrArg Subtype.val e))
      (os_to_T h1 h2 h3 h4 h5 h6 h7 (u := ⟨A, hA⟩) (v := ⟨B, hB⟩) (x := ⟨X, hX⟩) (y := ⟨M, hM⟩) hAB os2))
  have eX : G.Cong X A X B := by
    obtain ⟨A', mA', e⟩ := per2
    rw [reflect_unique h1 h2 h3 h5 mA' mD] at e; exact e
  exact ⟨D, X, hD, hX, cong_left_comm h1 h2 mD.2, eX, par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hD hX hA r, mD⟩

/-- An angle equal to cba, with c' on c's side of ba, has the same arm (`conga_os_out`, carried
into the plane of a, b, c).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem conga_os_out3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A B C C' : P}
    (h : G.CongA A B C A B C') (os : G.OS B A C C') : G.Out B C C' := by
  have nBAC : ¬ G.Col B A C := by obtain ⟨_, t, -⟩ := os; exact t.1
  have hBA : B ≠ A := ne_of_not_col h3 h4 h6 h7 nBAC
  obtain ⟨P1, Q1, hPQ1, hB1, hA1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn B A C
  have hC'1 : G.Cong C' P1 C' Q1 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hBA hB1 hA1 hC1 (os_symm os)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hB1 hA1 hC1 nBAC
  exact out_T.1 (conga_os_out a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA1⟩) (B := ⟨B, hB1⟩)
    (C := ⟨C, hC1⟩) (C' := ⟨C', hC'1⟩) ((conga_T h1 h2 h3 h4 h5 h6 h7).2 h)
    (os_to_T h1 h2 h3 h4 h5 h6 h7 (u := ⟨B, hB1⟩) (v := ⟨A, hA1⟩) (x := ⟨C, hC1⟩) (y := ⟨C', hC'1⟩) hBA os))

/-- **§20, the angle of two planes through am** ("quivis ∠ L linearum in F, ∠lo planorum ad F
per crura ⊥rium, = est"): the angle between the perpendiculars to the line ao in two half-planes
is the same at a and at o — so the angle of two planes along their common line, and with it the
angle of two L-lines at a (their tangents are perpendicular to the axis, §19), is well defined.
Reflect in the midpoint k of ao and then in o: a goes to o, each perpendicular at a to the
perpendicular at o on the same side, and distances are kept (`l7_13`), so the two angles are
congruent by SSS.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem dihedral_const (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A O T1 T2 U1 U2 : P}
    (hAO : A ≠ O) (p1 : G.Per T1 A O) (p2 : G.Per T2 A O) (q1 : G.Per U1 O A)
    (q2 : G.Per U2 O A) (hT1 : T1 ≠ A) (hT2 : T2 ≠ A) (hU1 : U1 ≠ O) (hU2 : U2 ≠ O)
    (s1 : G.OS A O T1 U1) (s2 : G.OS A O T2 U2) : G.CongA T1 A T2 U1 O U2 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨K, mKA⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A O
  have mKO : G.Midpoint K O A := midpoint_symm h1 h2 h3 h4 h6 h7 mKA
  have cK : G.Col A O K := Or.inr (Or.inl (bs mKA.1))
  have step : ∀ {T : P}, G.Per T A O → T ≠ A → ∃ T' T'', G.Midpoint K T T' ∧
      G.Midpoint O T' T'' ∧ G.Per A O T'' ∧ T'' ≠ O ∧ G.OS A O T T'' := fun {T} pT hTA => by
    obtain ⟨T', mK⟩ := reflect_exists h1 h2 h4 K T
    obtain ⟨T'', mO⟩ := reflect_exists h1 h2 h4 O T'
    obtain ⟨S, mS, eS⟩ := per_symm h1 h2 h3 h4 h5 h6 h7 pT
    obtain ⟨S', mS'⟩ := reflect_exists h1 h2 h4 K S
    have pT' : G.Per A O T' :=
      ⟨S', midpoint_reflect h1 h2 h3 h4 h5 h6 h7 h8 mK mKA mS' mS, l7_16 h1 h2 h3 h4 h5 h6 h7 mKO mK mKO mS' eS⟩
    have hT'O : T' ≠ O := fun e => by
      rw [e] at mK
      exact hTA (reflect_unique h1 h2 h3 h5 (midpoint_symm h1 h2 h3 h4 h6 h7 mK) mKO)
    have pT'' : G.Per A O T'' := per_reflect h1 h2 h3 h4 h5 h6 h7 pT' mO
    have hT''O : T'' ≠ O := fun e => by rw [e] at mO; exact hT'O (h3 T' O O mO.2)
    have nT : ¬ G.Col A O T := fun k => by
      rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pT (col_rot (col_rot k)) with e | e
      · exact hTA e
      · exact hAO e.symm
    have nT' : ¬ G.Col A O T' := fun k => by
      rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pT' k with e | e
      · exact hAO e
      · exact hT'O e
    have nT'' : ¬ G.Col A O T'' := fun k => by
      rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pT'' k with e | e
      · exact hAO e
      · exact hT''O e
    have ts1 : G.TS A O T T' := ⟨nT, nT', K, cK, mK.1⟩
    have ts2 : G.TS A O T'' T' := ⟨nT'', nT', O, Or.inl (bet_trivial h3 h4 A O), bs mO.1⟩
    exact ⟨T', T'', mK, mO, pT'', hT''O, l9_8_1 ts1 ts2⟩
  obtain ⟨T1', T1'', mK1, mO1, pp1, hn1, os1⟩ := step p1 hT1
  obtain ⟨T2', T2'', mK2, mO2, pp2, hn2, os2⟩ := step p2 hT2
  have o1 : G.Out O T1'' U1 := conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn
    (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hAO hn1 hAO hU1 pp1 (per_symm h1 h2 h3 h4 h5 h6 h7 q1))
    (os_swap h3 h4 h6 h7 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm os1) s1))
  have o2 : G.Out O T2'' U2 := conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn
    (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hAO hn2 hAO hU2 pp2 (per_symm h1 h2 h3 h4 h5 h6 h7 q2))
    (os_swap h3 h4 h6 h7 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm os2) s2))
  have e1 : G.Cong A T1 O T1'' :=
    cong_trans h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 mKA mK1) (cong_left_comm h1 h2 mO1.2)
  have e2 : G.Cong A T2 O T2'' :=
    cong_trans h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 mKA mK2) (cong_left_comm h1 h2 mO2.2)
  have e3 : G.Cong T1 T2 T1'' T2'' :=
    cong_trans h1 h2 (l7_13 h1 h2 h3 h4 h5 h6 h7 mK1 mK2) (l7_13 h1 h2 h3 h4 h5 h6 h7 mO1 mO2)
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hT1) (out_refl h3 h4 hT2) o1 o2 e1 e2 e3

/-! ### Continuity: the Archimedean property from Dedekind's axiom A11 -/

/-- **Graduation** of the ray ab: b, and each point obtained from one by laying off ab once more
beyond it (b, 2b, 3b, … measured from a). -/
inductive Grad (G : Tarski P) : P → P → P → Prop where
  | base {A B : P} : Grad G A B B
  | step {A B C C' : P} : Grad G A B C → G.Bet A C C' → G.Cong A B C C' → Grad G A B C'

/-- Every graduation point of ab lies on the ray ab beyond b.  Footprint: A1–A7. -/
theorem grad_bet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) {A B E : P} (g : G.Grad A B E) : G.Bet A B E := by
  induction g with
  | base => exact bet_trivial h3 h4 _ _
  | @step _ _ _ hb _ ih => exact bet_exch3 h1 h2 h3 h4 h5 h6 h7 ih hb

/-- **The Archimedean property, from Dedekind's axiom** (A11): for a ≠ b and d beyond b on the
ray ab, some multiple of ab laid off from a reaches beyond d.  Otherwise all graduation points lie
before d; Dedekind's axiom cuts them from the points beyond all of them at a point b₀.  Step back
from b₀ by ab to q: some graduation point e lies beyond q (else q would be past the cut), and the
next one e + ab lies beyond b₀ — but every graduation point lies before b₀.
Footprint: A1–A8 and A11. -/
theorem archimedes (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) {A B D : P} (hAB : A ≠ B) (hD : G.Bet A B D) :
    ∃ E, G.Grad A B E ∧ G.Bet A D E := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  by_contra hne
  have below : ∀ E, G.Grad A B E → G.Bet A E D := fun E g =>
    (l5_1 h1 h2 h3 h4 h5 h6 h7 hAB (grad_bet h1 h2 h3 h4 h5 h6 h7 g) hD).resolve_right (fun b => hne ⟨E, g, b⟩)
  obtain ⟨B0, hB0⟩ := h11 {x | G.Grad A B x} {y | ∀ E, G.Grad A B E → G.Bet A E y}
    ⟨A, fun x hx y hy => hy x hx⟩
  have cut : ∀ E, G.Grad A B E → ∀ y, (∀ E', G.Grad A B E' → G.Bet A E' y) → G.Bet E B0 y :=
    fun E g y hy => hB0 E g y hy
  have B0Y : ∀ E, G.Grad A B E → G.Bet A E B0 := fun E g =>
    bet_inner_trans h3 h4 h6 h7 (below E g) (cut E g D below)
  have bAB0 : G.Bet A B B0 := B0Y B Grad.base
  have hB0A : B0 ≠ A := by intro e; rw [e] at bAB0; exact hAB (h6 A B bAB0)
  -- step back from b₀ by ab
  obtain ⟨Q, oQ, eQ⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hB0A) hAB
  have hQ : G.Bet B0 Q A := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 oQ
    (le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 bAB0) (cong_symm h1 h2 eQ)
      (cong_right_comm h1 h2 (cong_refl h1 h2 A B0)))
  -- some graduation point lies beyond q
  have nQY : ¬ ∀ E, G.Grad A B E → G.Bet A E Q := fun hQY => by
    have b1 : G.Bet B B0 Q := cut B Grad.base Q hQY
    have b2 : G.Bet B Q B0 := bet_trans_right h3 h4 h6 h7 (hQY B Grad.base) (bs hQ)
    have e : B0 = Q := bet_antisymm h6 h7 (bs b2) (bs b1)
    rw [← e] at eQ
    exact hAB (h3 A B B0 (cong_symm h1 h2 eQ))
  obtain ⟨E, gE, nEQ⟩ : ∃ E, G.Grad A B E ∧ ¬ G.Bet A E Q := by
    by_contra hc
    exact nQY (fun E g => by
      by_contra hb
      exact hc ⟨E, g, hb⟩)
  have bQE : G.Bet A Q E := (l5_3 h1 h2 h3 h4 h5 h6 h7 h8 (bs hQ) (B0Y E gE)).resolve_right nEQ
  have hQE : Q ≠ E := fun e => nEQ (by rw [e]; exact bet_trivial h3 h4 A E)
  -- the next graduation point
  obtain ⟨E', bE', eE'⟩ := h4 A E A B
  have gE' : G.Grad A B E' := Grad.step gE bE' (cong_symm h1 h2 eE')
  have bE'B0 : G.Bet A E' B0 := B0Y E' gE'
  have bQEE' : G.Bet Q E E' := bet_trans_right h3 h4 h6 h7 bQE bE'
  have bQE' : G.Bet A Q E' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bQE bE'
  have bQE'B0 : G.Bet Q E' B0 := bet_trans_right h3 h4 h6 h7 bQE' bE'B0
  have bEE'B0 : G.Bet E E' B0 := bet_trans_right h3 h4 h6 h7 bE' bE'B0
  have bQEB0 : G.Bet Q E B0 := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bQEE' bQE'B0
  have l1 : G.Le B0 E B0 Q := le_of_bet h1 h2 (bs bQEB0)
  have l2 : G.Le B0 Q B0 E :=
    le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 bEE'B0) (cong_trans h1 h2 eE' (cong_symm h1 h2 eQ))
      (cong_right_comm h1 h2 (cong_refl h1 h2 E B0))
  exact hQE (between_cong h1 h2 h3 h4 h5 h6 h7 (bs bQEB0) (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 l1 l2)).symm

/-- **Archimedes for any two segments**: for a ≠ b, some multiple ae of ab is at least cd.
Footprint: A1–A8 and A11. -/
theorem archimedes_le (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) {A B C D : P} (hAB : A ≠ B) :
    ∃ E, G.Grad A B E ∧ G.Le C D A E := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨D', bD', eD'⟩ := h4 A B C D
  obtain ⟨E, gE, bE⟩ := archimedes h1 h2 h3 h4 h5 h6 h7 h8 h11 hAB bD'
  have l1 : G.Le C D B D' := le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_refl h1 h2 h3 h4 B D') eD' (cong_refl h1 h2 B D')
  have l2 : G.Le B D' A D' := le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs bD'))
    (cong_right_comm h1 h2 (cong_refl h1 h2 D' B)) (cong_right_comm h1 h2 (cong_refl h1 h2 D' A))
  exact ⟨E, gE, le_trans h1 h2 h3 h4 h5 h6 h7 h8 l1 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 l2 (le_of_bet h1 h2 bE))⟩

/-! ### Deriving `BisectMeet` from §9 (all but the right-angle cases) -/

/-- **One of two supplementary angles is acute**: if dce is not right (d off the line ce), then
dce or dce' (e' the reflection of e in c) is acute — compare dce, in its plane, with a right
angle dcq: if dce > dcq, the supplements reverse the order, and dce' (vertical to the supplement
d'ce) is acute.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem acute_or_supp3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {D C E E' : P}
    (nCDE : ¬ G.Col C D E) (mE : G.Midpoint C E E') (np : ¬ G.Per D C E) :
    G.Acute D C E ∨ G.Acute D C E' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hCD : C ≠ D := ne_of_not_col h3 h4 h6 h7 nCDE
  have hDC : D ≠ C := Ne.symm hCD
  have hEC : E ≠ C := by
    intro e; rw [e] at nCDE; exact nCDE (Or.inr (Or.inl (bet_trivial h3 h4 D C)))
  have hE'C : E' ≠ C := by
    intro e; rw [e] at mE; exact hEC (h3 E C C mE.2)
  obtain ⟨Q, pQ, os⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nCDE
  have nCDQ : ¬ G.Col C D Q := by obtain ⟨_, -, nQ, -⟩ := os; exact nQ
  have hQC : Q ≠ C := by
    intro e; rw [e] at nCDQ; exact nCDQ (Or.inr (Or.inl (bet_trivial h3 h4 D C)))
  obtain ⟨P1, Q1, hPQ1, hD1, hC1, hE1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D C E
  have nDCE : ¬ G.Col D C E := fun k => nCDE (col_swap h3 h4 h6 h7 k)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hD1 hC1 hE1 nDCE
  have hQ1 : G.Cong Q P1 Q Q1 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hCD hC1 hD1 hE1 (os_symm os)
  rcases lta_trichotomy a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨D, hD1⟩) (B := ⟨C, hC1⟩)
      (C := ⟨E, hE1⟩) (D := ⟨D, hD1⟩) (E := ⟨C, hC1⟩) (F := ⟨Q, hQ1⟩) nCDE nCDQ with l | c | l
  · exact Or.inl ⟨D, C, Q, pQ, hDC, hQC, lta_of_T h1 h2 h3 h4 h5 h6 h7 l⟩
  · exact absurd (per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 ((conga_T h1 h2 h3 h4 h5 h6 h7).1 c)) pQ) np
  · right
    have l' : G.LtA D C Q D C E := lta_of_T h1 h2 h3 h4 h5 h6 h7 l
    obtain ⟨D', mD'⟩ := reflect_exists h1 h2 h4 C D
    have hD'C : D' ≠ C := by intro e; rw [e] at mD'; exact hDC (h3 D C C mD'.2)
    have l2 : G.LtA D' C E D' C Q := lta_supp h1 h2 h3 h4 h5 h6 h7 h8 nCDQ l' mD'.1 hD'C mD'.1 hD'C
    have pD' : G.Per D' C Q := per_col h1 h2 h3 h4 h5 h6 h7 pQ hDC (Or.inr (Or.inr (bs mD'.1)))
    have v : G.CongA D C E' D' C E := l11_14 h1 h2 h3 h4 h5 h6 h7 h8 mD'.1 (bs mE.1) hDC hE'C hD'C hEC
    exact ⟨D', C, Q, pD', hD'C, hQC, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 v l2⟩

/-- If a, m, b span one plane and c is off it, a point d ≠ a of the line ab is off every plane
through a, m and c.  Footprint: A1–A8 and `Upper3`. -/
theorem mid_off_plane (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 P1 Q1 A M B C D : P} (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nAMB : ¬ G.Col A M B) (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1)
    (hM1 : G.Cong M P1 M Q1) (hC1 : G.Cong C P1 C Q1) (cD : G.Col A D B) (hDA : D ≠ A) :
    ¬ G.Cong D P1 D Q1 := by
  intro hD1
  have hB1 : G.Cong B P1 B Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cD (Ne.symm hDA) hA1 hD1
  exact nC (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hB1 hA hM hB nAMB hC1)

/-- **The plane p₀q₀ holds a line zy perpendicular to the plane p₁q₁**: y lies in both planes,
z in the first, and zy is perpendicular to two lines yu, yv of the second (Euclid XI.4: then to
all of it).  Used only to name the right-angle cases below. -/
abbrev PlanePerp (G : Tarski P) (P0 Q0 P1 Q1 : P) : Prop :=
  ∃ Z Y U V, G.Cong Z P0 Z Q0 ∧ G.Cong Y P0 Y Q0 ∧ G.Cong Y P1 Y Q1 ∧ G.Cong U P1 U Q1 ∧
    G.Cong V P1 V Q1 ∧ Z ≠ Y ∧ ¬ G.Col U Y V ∧ G.Per Z Y U ∧ G.Per Z Y V

/-- **`BisectMeet` in the right-angle case only** — the part of §10's gap that the derivation
from §9 below does not cover.  With α the plane of a, m, b and β a plane of a, m, c: if α holds
a perpendicular to β (the dihedral angle of α and β at am is right — on F, a right angle at a),
then the planes bisecting ab and ac meet.  (The other case in which §9 fails, β perpendicular to
the plane bisecting ab, cannot occur: `no_perp_bisect`.)  On F this is Euclid's axiom: the plane
bisecting ab is F-parallel to β, the plane bisecting ac F-perpendicular to β.  It cannot be taken
from §21, where Bolyai proves Euclid's axiom on F: §21 speaks of L-lines through any point of F
and of their angles, so it rests on §12 and §20 — hence on §10 itself.  It is nevertheless a
theorem of absolute space, `bisectMeetRight_holds`: the right angle at a is avoided by arguing
from other points of F. -/
def BisectMeetRight (G : Tarski P) : Prop :=
  ∀ A M B N C Q P0 Q0 P1 Q1 : P, P0 ≠ Q0 → P1 ≠ Q1 → G.Cong A P0 A Q0 → G.Cong M P0 M Q0 →
    G.Cong B P0 B Q0 → ¬ G.Cong C P0 C Q0 → G.Cong A P1 A Q1 → G.Cong M P1 M Q1 →
    G.Cong C P1 C Q1 → G.Corr B N A M → G.Corr C Q A M →
    G.PlanePerp P0 Q0 P1 Q1 → ∃ F, G.Cong F A F B ∧ G.Cong F A F C

/-- **Step 1: the plane bisecting ab meets β off α.**  Let d be the midpoint of ab and dx the
parallel to am in the plane bisecting ab (§8, `corr_bisector`); c₀ the foot of d on am, and e
the perpendicular to am at c₀ in β.  Unless dc₀e is right, dc₀e or its supplement is acute, and
§9 (base plane α, parallels am ∥ dx, the right angle adx) gives a point x₁ with adx₁ right —
so in the plane bisecting ab — on the half-plane of β through am and e.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bisect_step1 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C P0 Q0 P1 Q1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (hC1 : G.Cong C P1 C Q1) (h : G.Corr B N A M) :
    (∃ X1, G.Cong X1 A X1 B ∧ G.Cong X1 P1 X1 Q1 ∧ ¬ G.Cong X1 P0 X1 Q0) ∨
      G.PlanePerp P0 Q0 P1 Q1 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nAMB := h.1.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMB
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨D, X, hD, hX, -, eX, p, mD⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h
  have hDA : D ≠ A := by intro e; rw [e] at mD; exact hAB (h3 A B A (cong_symm h1 h2 mD.2))
  have nD1 : ¬ G.Cong D P1 D Q1 :=
    mid_off_plane h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA hM hB nAMB nC hA1 hM1 hC1 (Or.inl mD.1) hDA
  have nAMD : ¬ G.Col A M D := fun k => nD1 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA1 hM1)
  have r : G.BolyaiPar A M D X := par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hD p
  have rA : G.Per A D X := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨B, mD, eX⟩
  obtain ⟨C0, cC0, fC0⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nAMD
  have fC : ∀ Y, G.Col A M Y → G.Per D C0 Y := fun Y k => per_symm h1 h2 h3 h4 h5 h6 h7 (fC0 Y k)
  have hC0 : G.Cong C0 P0 C0 Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cC0 hAM hA hM
  have hC01 : G.Cong C0 P1 C0 Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cC0 hAM hA1 hM1
  obtain ⟨U, hU, hU1, cU, hUC0⟩ :
      ∃ U, G.Cong U P0 U Q0 ∧ G.Cong U P1 U Q1 ∧ G.Col A M U ∧ U ≠ C0 := by
    by_cases e : C0 = A
    · exact ⟨M, hM, hM1, Or.inl (bet_trivial h3 h4 A M), by rw [e]; exact Ne.symm hAM⟩
    · exact ⟨A, hA, hA1, Or.inr (Or.inl (bet_trivial h3 h4 M A)), Ne.symm e⟩
  have nC0UC : ¬ G.Col C0 U C := fun k => nC (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hUC0) hC0 hU)
  obtain ⟨E, -, osE⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nC0UC
  have hE1 : G.Cong E P1 E Q1 := os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hUC0) hC01 hU1 hC1 (os_symm osE)
  have nE : ¬ G.Cong E P0 E Q0 := fun hE0 =>
    nC (os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hUC0) hC0 hU hE0 osE)
  have hEC0 : E ≠ C0 := fun e => nE (by rw [e]; exact hC0)
  obtain ⟨E', mE⟩ := reflect_exists h1 h2 h4 C0 E
  have hE'1 : G.Cong E' P1 E' Q1 :=
    plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr (bs mE.1))) (Ne.symm hEC0) hC01 hE1
  have hE'C0 : E' ≠ C0 := by intro e; rw [e] at mE; exact hEC0 (h3 E C0 C0 mE.2)
  have nE' : ¬ G.Cong E' P0 E' Q0 := fun hE'0 =>
    nE (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr mE.1)) (Ne.symm hE'C0) hC0 hE'0)
  have hDC0 : D ≠ C0 := fun e => nD1 (by rw [e]; exact hC01)
  have nC0DE : ¬ G.Col C0 D E := fun k =>
    nD1 (plane_col h1 h2 h3 h4 h5 h6 h7 (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (Ne.symm hEC0) hC01 hE1)
  have fin : ∀ E2, G.Cong E2 P1 E2 Q1 → ¬ G.Cong E2 P0 E2 Q0 → G.Acute D C0 E2 →
      ∃ X1, G.Cong X1 A X1 B ∧ G.Cong X1 P1 X1 Q1 ∧ ¬ G.Cong X1 P0 X1 Q0 := by
    intro E2 hE2 nE2 ac
    obtain ⟨X1, pX1, osp, os⟩ := bolyai_9 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hD hX hA hM r rA cC0 fC nE2 ac
    refine ⟨X1, ?_, os_in_plane h1 h2 h3 h4 h5 h6 h7 hAM hA1 hM1 hE2 os, ?_⟩
    · obtain ⟨A', mA', e⟩ := per_symm h1 h2 h3 h4 h5 h6 h7 pX1
      rw [reflect_unique h1 h2 h3 h5 mA' mD] at e; exact e
    · obtain ⟨_, ⟨nX1, -⟩, -⟩ := osp; exact nX1
  by_cases pr : G.Per D C0 E
  · right
    exact ⟨D, C0, U, E, hD, hC0, hC01, hU1, hE1, hDC0,
      fun k => nE (plane_col h1 h2 h3 h4 h5 h6 h7 k hUC0 hU hC0), fC U cU, pr⟩
  · rcases acute_or_supp3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn nC0DE mE pr with ac | ac
    · exact Or.inl (fin E hE1 nE ac)
    · exact Or.inl (fin E' hE'1 nE' ac)

/-- **Step 2: the planes bisecting ab and ac meet.**  Given x₁ in β and in the plane bisecting
ab, off α: the parallel x₁s to am lies in both (`omega_in_plane`, `par_in_plane`), and β holds
the parallel d'x' to am in the plane bisecting ac (§8).  Let a₂ be the foot of x₁ on d'x' and
a₂m₂ the parallel there; c₂ the foot of a₂ on x₁s, and e the perpendicular to x₁s at c₂ in the
plane bisecting ab.  Unless a₂c₂e is right, §9 (base plane β, parallels x₁s ∥ a₂m₂) gives a
point f with x₁a₂f right, on the half-plane of x₁s and e.  The points y with x₁a₂y right form
the plane bisecting ac: both hold the line d'x' and the normal to β at a₂ (`Normal3`, made a
normal to all of β by `plane_eq`).  So f is in both bisecting planes.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bisect_step2 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C Q P0 Q0 P1 Q1 X1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (hC1 : G.Cong C P1 C Q1) (h : G.Corr B N A M) (h' : G.Corr C Q A M)
    (e1 : G.Cong X1 A X1 B) (hX1 : G.Cong X1 P1 X1 Q1) (nX1 : ¬ G.Cong X1 P0 X1 Q0) :
    (∃ F, G.Cong F A F B ∧ G.Cong F A F C) ∨ G.PlanePerp P1 Q1 A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nAMB := h.1.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMB
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hAC : A ≠ C := fun e => h'.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M C)))
  by_cases eX1 : G.Cong X1 A X1 C
  · exact Or.inl ⟨X1, e1, eX1⟩
  obtain ⟨D, X, -, -, eD, eX, p, mD⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h
  obtain ⟨D', X', hD'1, hX'1, eD', eX', p', -⟩ :=
    corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hC1 h'
  have hDA : D ≠ A := by intro e; rw [e] at mD; exact hAB (h3 A B A (cong_symm h1 h2 mD.2))
  have nD1 : ¬ G.Cong D P1 D Q1 :=
    mid_off_plane h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA hM hB nAMB nC hA1 hM1 hC1 (Or.inl mD.1) hDA
  -- the parallel x₁s, in both β and the plane bisecting ab
  have nAMX1 : ¬ G.Col A M X1 := fun k => nX1 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA hM)
  obtain ⟨S, hS, pS⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAB eD eX e1 p nAMX1
  have hS1 : G.Cong S P1 S Q1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hX1 pS
  have hX1S : X1 ≠ S := Ne.symm pS.2.1
  -- a₂, the foot of x₁ on d'x', and the parallel a₂m₂ along d'x'
  have hD'X' : D' ≠ X' := Ne.symm p'.2.1
  have nD'X'X1 : ¬ G.Col D' X' X1 := fun k => eX1 (plane_col h1 h2 h3 h4 h5 h6 h7 k hD'X' eD' eX')
  obtain ⟨A2, cA2, fA2⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nD'X'X1
  have hA2ac : G.Cong A2 A A2 C := plane_col h1 h2 h3 h4 h5 h6 h7 cA2 hD'X' eD' eX'
  have hA21 : G.Cong A2 P1 A2 Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cA2 hD'X' hD'1 hX'1
  by_cases eA2 : G.Cong A2 A A2 B
  · exact Or.inl ⟨A2, eA2, hA2ac⟩
  have nX1SA2 : ¬ G.Col X1 S A2 := fun k => eA2 (plane_col h1 h2 h3 h4 h5 h6 h7 k hX1S e1 hS)
  have nAMA2 : ¬ G.Col A M A2 := fun k => par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hD'1 p' cA2 k
  obtain ⟨M2, hM2ac, pM2⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAC eD' eX' hA2ac p' nAMA2
  have hM21 : G.Cong M2 P1 M2 Q1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hA21 pM2
  have nAAC : ¬ G.Cong A A A C := fun e => hAC (h3 A C A (cong_symm h1 h2 e))
  have cM2 : G.Col D' X' M2 :=
    plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 eD' eX' hM2ac hD'1 hX'1 hM21 hA1 nAAC
  have rA : G.Per X1 A2 M2 := per_symm h1 h2 h3 h4 h5 h6 h7 (fA2 M2 cM2)
  have q : G.BolyaiPar X1 S A2 M2 := bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pS pM2 nX1SA2
  -- c₂, the foot of a₂ on x₁s
  obtain ⟨C2, cC2, fC2⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nX1SA2
  have fC : ∀ Y, G.Col X1 S Y → G.Per A2 C2 Y := fun Y k => per_symm h1 h2 h3 h4 h5 h6 h7 (fC2 Y k)
  have hC2ab : G.Cong C2 A C2 B := plane_col h1 h2 h3 h4 h5 h6 h7 cC2 hX1S e1 hS
  have hC21 : G.Cong C2 P1 C2 Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cC2 hX1S hX1 hS1
  have hA2C2 : A2 ≠ C2 := fun e => nX1SA2 (by rw [e]; exact cC2)
  -- the points y with x₁a₂y right are the plane bisecting ac
  have hA2X1 : A2 ≠ X1 := fun e => nD'X'X1 (by rw [← e]; exact cA2)
  obtain ⟨X1', mX1'⟩ := reflect_exists h1 h2 h4 A2 X1
  have toR : ∀ {Y}, G.Per Y A2 X1 → G.Cong Y X1 Y X1' := fun {Y} pY => by
    obtain ⟨X1'', m'', e''⟩ := pY
    rw [reflect_unique h1 h2 h3 h5 m'' mX1'] at e''; exact e''
  have hX1X1' : X1 ≠ X1' := by
    intro e; rw [← e] at mX1'; exact hA2X1 (h6 X1 A2 mX1'.1).symm
  obtain ⟨W, hWac, hW1, cW, hWA2⟩ :
      ∃ W, G.Cong W A W C ∧ G.Cong W P1 W Q1 ∧ G.Col D' X' W ∧ W ≠ A2 := by
    by_cases e : A2 = D'
    · exact ⟨X', eX', hX'1, Or.inl (bet_trivial h3 h4 D' X'), by rw [e]; exact Ne.symm hD'X'⟩
    · exact ⟨D', eD', hD'1, Or.inr (Or.inl (bet_trivial h3 h4 X' D')), Ne.symm e⟩
  have nA2X1W : ¬ G.Col A2 X1 W := fun k =>
    eX1 (plane_col h1 h2 h3 h4 h5 h6 h7 (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (Ne.symm hWA2) hA2ac hWac)
  obtain ⟨Z, hZA2, pX1Z, pWZ⟩ := hn A2 X1 W
  obtain ⟨Z', mZ⟩ := reflect_exists h1 h2 h4 A2 Z
  have toZ : ∀ {Y}, G.Per Y A2 Z → G.Cong Y Z Y Z' := fun {Y} pY => by
    obtain ⟨Z'', m'', e''⟩ := pY
    rw [reflect_unique h1 h2 h3 h5 m'' mZ] at e''; exact e''
  have inZ : ∀ {Y}, G.Cong Y P1 Y Q1 → G.Cong Y Z Y Z' := fun {Y} hY =>
    plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA21 hX1 hW1 (cong_left_comm h1 h2 mZ.2) (toZ pX1Z) (toZ pWZ)
      nA2X1W hY
  have nZ1 : ¬ G.Cong Z P1 Z Q1 := fun hZ1 => by
    have e := h3 Z Z' Z (cong_symm h1 h2 (inZ hZ1))
    rw [← e] at mZ; exact hZA2 (h6 Z A2 mZ.1)
  have eZ : G.Cong Z A Z C :=
    l10_12 h1 h2 h3 h4 h5 h6 h7 h8 (per_symm h1 h2 h3 h4 h5 h6 h7 ⟨Z', mZ, inZ hA1⟩) (per_symm h1 h2 h3 h4 h5 h6 h7 ⟨Z', mZ, inZ hC1⟩)
      (cong_refl h1 h2 Z A2) hA2ac
  have nA2WZ : ¬ G.Col A2 W Z := fun k => nZ1 (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hWA2) hA21 hW1)
  have toAC : ∀ {Y}, G.Per X1 A2 Y → G.Cong Y A Y C := fun {Y} pY =>
    plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hX1X1' (cong_left_comm h1 h2 mX1'.2) (toR (fA2 W cW))
      (toR (per_symm h1 h2 h3 h4 h5 h6 h7 pX1Z)) hA2ac hWac eZ nA2WZ (toR (per_symm h1 h2 h3 h4 h5 h6 h7 pY))
  -- e, the perpendicular to x₁s at c₂ in the plane bisecting ab
  obtain ⟨U, hUab, hU1, cU, hUC2⟩ :
      ∃ U, G.Cong U A U B ∧ G.Cong U P1 U Q1 ∧ G.Col X1 S U ∧ U ≠ C2 := by
    by_cases e : C2 = X1
    · exact ⟨S, hS, hS1, Or.inl (bet_trivial h3 h4 X1 S), by rw [e]; exact Ne.symm hX1S⟩
    · exact ⟨X1, e1, hX1, Or.inr (Or.inl (bet_trivial h3 h4 S X1)), Ne.symm e⟩
  have nC2UD : ¬ G.Col C2 U D := fun k => nD1 (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hUC2) hC21 hU1)
  obtain ⟨E, -, osE⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nC2UD
  have hEab : G.Cong E A E B := os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hUC2) hC2ab hUab eD (os_symm osE)
  have nE : ¬ G.Cong E P1 E Q1 := fun hE1 =>
    nD1 (os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hUC2) hC21 hU1 hE1 osE)
  have hEC2 : E ≠ C2 := fun e => nE (by rw [e]; exact hC21)
  obtain ⟨E', mE⟩ := reflect_exists h1 h2 h4 C2 E
  have hE'ab : G.Cong E' A E' B :=
    plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr (bs mE.1))) (Ne.symm hEC2) hC2ab hEab
  have hE'C2 : E' ≠ C2 := by intro e; rw [e] at mE; exact hEC2 (h3 E C2 C2 mE.2)
  have nE' : ¬ G.Cong E' P1 E' Q1 := fun hE'1 =>
    nE (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr mE.1)) (Ne.symm hE'C2) hC21 hE'1)
  have nC2A2E : ¬ G.Col C2 A2 E := fun k => nE (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hA2C2) hC21 hA21)
  have fin : ∀ E2, G.Cong E2 A E2 B → ¬ G.Cong E2 P1 E2 Q1 → G.Acute A2 C2 E2 →
      ∃ F, G.Cong F A F B ∧ G.Cong F A F C := by
    intro E2 hE2 nE2 ac
    obtain ⟨F, pF, -, os⟩ := bolyai_9 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ1 hA21 hM21 hX1 hS1 q rA cC2 fC nE2 ac
    exact ⟨F, os_in_plane h1 h2 h3 h4 h5 h6 h7 hX1S e1 hS hE2 os, toAC pF⟩
  by_cases pr : G.Per A2 C2 E
  · right
    exact ⟨A2, C2, U, E, hA21, hC21, hC2ab, hUab, hEab, hA2C2,
      fun k => nE (plane_col h1 h2 h3 h4 h5 h6 h7 k hUC2 hU1 hC21), fC U cU, pr⟩
  · rcases acute_or_supp3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn nC2A2E mE pr with ac | ac
    · exact Or.inl (fin E hEab nE ac)
    · exact Or.inl (fin E' hE'ab nE' ac)

/-- **A line perpendicular to two lines of a plane is perpendicular to all of it** (Euclid XI.4):
if zy ⊥ yu and zy ⊥ yv, with u, y, v of a plane not on a line, then zy ⊥ yw for every w of the
plane — the plane is the plane bisecting zz' (z' the reflection of z in y), by `plane_eq`.
Footprint: A1–A8 and `Upper3`. -/
theorem normal_all (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 Z Y U V : P} (hPQ : P0 ≠ Q0)
    (hY : G.Cong Y P0 Y Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (nUYV : ¬ G.Col U Y V) (_hZY : Z ≠ Y) (pU : G.Per Z Y U) (pV : G.Per Z Y V) :
    ∀ W, G.Cong W P0 W Q0 → G.Per Z Y W := by
  obtain ⟨Z', mZ⟩ := reflect_exists h1 h2 h4 Y Z
  have toZ : ∀ {W : P}, G.Per W Y Z → G.Cong W Z W Z' := fun {W} pW => by
    obtain ⟨Z'', m'', e''⟩ := pW
    rw [reflect_unique h1 h2 h3 h5 m'' mZ] at e''; exact e''
  have nYUV : ¬ G.Col Y U V := fun k => nUYV (col_swap h3 h4 h6 h7 k)
  intro W hW
  exact per_symm h1 h2 h3 h4 h5 h6 h7 ⟨Z', mZ, plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hY hU hV (cong_left_comm h1 h2 mZ.2)
    (toZ (per_symm h1 h2 h3 h4 h5 h6 h7 pU)) (toZ (per_symm h1 h2 h3 h4 h5 h6 h7 pV)) nYUV hW⟩

/-- **Moving a normal along a line of the plane**: let π and β be planes meeting along the line
ya', with zy ⊥ π (z in β).  Then the perpendicular a a' to ya' in β at a' is ⊥ π too.  The
angle between the perpendiculars to ya' in β and in π is the same at y and at a'
(`dihedral_const`); at y it is right.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem normal_transport (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 Z Y A' A W0 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hY0 : G.Cong Y P0 Y Q0) (hA'0 : G.Cong A' P0 A' Q0) (hW0 : G.Cong W0 P0 W0 Q0)
    (hY1 : G.Cong Y P1 Y Q1) (hA'1 : G.Cong A' P1 A' Q1) (hZ1 : G.Cong Z P1 Z Q1)
    (hA1 : G.Cong A P1 A Q1) (hYA' : Y ≠ A') (nW0 : ¬ G.Col Y A' W0) (hZY : Z ≠ Y)
    (nZ : ∀ W, G.Cong W P0 W Q0 → G.Per Z Y W) (hAA' : A ≠ A') (pA : G.Per A A' Y) :
    ∀ W, G.Cong W P0 W Q0 → G.Per A A' W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have nZY : ¬ G.Col Y A' Z := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 (nZ Z (plane_col h1 h2 h3 h4 h5 h6 h7 k hYA' hY0 hA'0))
      (Or.inr (Or.inl (bet_trivial h3 h4 Y Z))) with e | e
    · exact hZY e
    · exact hZY e
  have nA : ¬ G.Col Y A' A := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pA (col_swap h3 h4 h6 h7 (col_rot k)) with e | e
    · exact hAA' e
    · exact hYA' e
  -- the perpendiculars to ya' in π at y and at a'
  obtain ⟨T2, pT2, osT2⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nW0
  have hT20 : G.Cong T2 P0 T2 Q0 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hYA' hY0 hA'0 hW0 (os_symm osT2)
  have nT2 : ¬ G.Col Y A' T2 := by obtain ⟨_, -, t⟩ := osT2; exact t.1
  have hT2Y : T2 ≠ Y := fun e => nT2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 A' Y)))
  obtain ⟨U2, pU2, osU2⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nT2 (col_swap h3 h4 h6 h7 k))
  have hU20 : G.Cong U2 P0 U2 Q0 := os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hYA') hA'0 hY0 hT20 (os_symm osU2)
  have nU2 : ¬ G.Col A' Y U2 := by obtain ⟨_, -, t⟩ := osU2; exact t.1
  have hU2A' : U2 ≠ A' := fun e => nU2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y A')))
  -- a, or its reflection in a', on z's side of ya'
  obtain ⟨A2, pA2, hA2A', sA2, back⟩ : ∃ A2, G.Per A2 A' Y ∧ A2 ≠ A' ∧ G.OS Y A' Z A2 ∧
      ∀ W, G.Per A2 A' W → G.Per A A' W := by
    rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hY1 hA'1 hZ1 hA1 nZY nA with ts | os
    · obtain ⟨A2, mA⟩ := reflect_exists h1 h2 h4 A' A
      have hA2A' : A2 ≠ A' := by intro e; rw [e] at mA; exact hAA' (h3 A A' A' mA.2)
      have pA2 : G.Per A2 A' Y := per_col h1 h2 h3 h4 h5 h6 h7 pA hAA' (Or.inr (Or.inr (bs mA.1)))
      have nA2 : ¬ G.Col Y A' A2 := fun k => by
        rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pA2 (col_swap h3 h4 h6 h7 (col_rot k)) with e | e
        · exact hA2A' e
        · exact hYA' e
      have ts2 : G.TS Y A' A A2 := ⟨nA, nA2, A', Or.inl (bet_trivial h3 h4 Y A'), mA.1⟩
      exact ⟨A2, pA2, hA2A', l9_8_1 ts (ts_symm h3 h4 h6 h7 ts2),
        fun W p => per_col h1 h2 h3 h4 h5 h6 h7 p hA2A' (Or.inr (Or.inr mA.1))⟩
    · exact ⟨A, pA, hAA', os, fun W p => p⟩
  have c : G.CongA Z Y T2 A2 A' U2 :=
    dihedral_const h1 h2 h3 h4 h5 h6 h7 h8 hup hn hYA' (nZ A' hA'0) (per_symm h1 h2 h3 h4 h5 h6 h7 pT2) pA2 (per_symm h1 h2 h3 h4 h5 h6 h7 pU2)
      hZY hT2Y hA2A' hU2A' sA2 (os_swap h3 h4 h6 h7 osU2)
  have pr : G.Per A2 A' U2 := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 c (nZ T2 hT20)
  have nn := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA'0 hY0 hU20 (fun k => nU2 (col_swap h3 h4 h6 h7 k))
    hA2A' pA2 pr
  exact fun W hW => back W (nn W hW)

/-- **The second right-angle case of §10 cannot occur**: β (the plane of a, m, c) never holds a
perpendicular to the plane bisecting ab.  If zy were such a perpendicular, β and the bisecting
plane would meet along the parallel ys to am through y; the perpendicular from a to ys in β would
then be perpendicular to the bisecting plane (`normal_transport`), like ad (d the midpoint of
ab) — two perpendiculars from a to one plane, so their feet coincide and d would lie in β, which
would put b in β.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem no_perp_bisect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C P0 Q0 P1 Q1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (hC1 : G.Cong C P1 C Q1) (h : G.Corr B N A M) (pp : G.PlanePerp P1 Q1 A B) : False := by
  obtain ⟨Z, Y, U, V, hZ1, hY1, hYab, hUab, hVab, hZY, nUYV, pU, pV⟩ := pp
  have nAMB := h.1.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMB
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have nAAB : ¬ G.Cong A A A B := fun e => hAB (h3 A B A (cong_symm h1 h2 e))
  obtain ⟨D, X, hD, hX, eD, eX, p, mD⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h
  have hDA : D ≠ A := by intro e; rw [e] at mD; exact hAB (h3 A B A (cong_symm h1 h2 mD.2))
  have nD1 : ¬ G.Cong D P1 D Q1 :=
    mid_off_plane h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA hM hB nAMB nC hA1 hM1 hC1 (Or.inl mD.1) hDA
  have offD : ∀ {X1 X2 : P}, X1 ≠ X2 → G.Cong X1 P1 X1 Q1 → G.Cong X2 P1 X2 Q1 →
      ¬ G.Col X1 X2 D := fun {X1 X2} hne h1' h2' k => nD1 (plane_col h1 h2 h3 h4 h5 h6 h7 k hne h1' h2')
  have nZ := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hAB hYab hUab hVab nUYV hZY pU pV
  -- y is off am, and the parallel ys lies in β and in the bisecting plane
  have nAMY : ¬ G.Col A M Y := fun k =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hD p
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ eD eX hYab hD hX (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA hM) hA nAAB) k
  obtain ⟨S, hSab, pS⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAB eD eX hYab p nAMY
  have hS1 : G.Cong S P1 S Q1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hY1 pS
  have hYS : Y ≠ S := Ne.symm pS.2.1
  -- a', the foot of a on ys
  have nYSA : ¬ G.Col Y S A := fun k => nAAB (plane_col h1 h2 h3 h4 h5 h6 h7 k hYS hYab hSab)
  obtain ⟨A', cA', fA'⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nYSA
  have hA'ab : G.Cong A' A A' B := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hYS hYab hSab
  have hA'1 : G.Cong A' P1 A' Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hYS hY1 hS1
  have hAA' : A ≠ A' := fun e => nYSA (by rw [e]; exact cA')
  -- a a' is perpendicular to the bisecting plane
  have nA : ∀ W, G.Cong W A W B → G.Per A A' W := by
    by_cases hYA' : Y = A'
    · have hSA' : S ≠ A' := by rw [← hYA']; exact Ne.symm hYS
      obtain ⟨Z2, pZ2, osZ2⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nYSA (col_swap h3 h4 h6 h7 k))
      have hZ21 : G.Cong Z2 P1 Z2 Q1 := os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hYS) hS1 hY1 hA1 (os_symm osZ2)
      have nZ2 : ¬ G.Col S Y Z2 := by obtain ⟨_, -, t⟩ := osZ2; exact t.1
      have hZ2S : Z2 ≠ S := fun e => nZ2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y S)))
      have nS := normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hAB hPQ1 hYab hSab eD hY1 hS1 hZ1 hZ21 hYS
        (offD hYS hY1 hS1) hZY nZ hZ2S (per_symm h1 h2 h3 h4 h5 h6 h7 pZ2)
      exact normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hAB hPQ1 hSab hA'ab eD hS1 hA'1 hZ21 hA1 hSA'
        (offD hSA' hS1 hA'1) hZ2S nS hAA' (per_symm h1 h2 h3 h4 h5 h6 h7 (fA' S (Or.inl (bet_trivial h3 h4 Y S))))
    · exact normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hAB hPQ1 hYab hA'ab eD hY1 hA'1 hZ1 hA1 hYA'
        (offD hYA' hY1 hA'1) hZY nZ hAA'
        (per_symm h1 h2 h3 h4 h5 h6 h7 (fA' Y (Or.inr (Or.inl (bet_trivial h3 h4 S Y)))))
  -- two perpendiculars from a: a a' and a d
  have e : A' = D := per_per_eq h1 h2 h3 h4 h5 h6 h7 (nA D eD) (per_symm h1 h2 h3 h4 h5 h6 h7 ⟨B, mD, hA'ab⟩)
  exact nD1 (by rw [← e]; exact hA'1)

/-! ### Perpendicular planes (towards §10's right angle)

Three facts of absolute space about a plane π and planes σ, τ perpendicular to it (`PlanePerp σ π`:
σ holds a line perpendicular to π): perpendicularity of two planes through a common line is
symmetric; through a line of π there is only one plane perpendicular to π; and two planes
perpendicular to π along two lines of π have no common point off π unless those lines meet.
They let §10 move away from a right dihedral angle at am. -/

/-- **The normal at a point is unique**: two lines yz, yz' perpendicular to a plane at its point
y coincide (u, y₀, v three points of the plane off a line).  Put r on yz with yr ≡ yz': every point of the plane is equally far from r and z'
(`l10_12`), so if r ≠ z' the plane is the plane bisecting rz' (`plane_eq`); its midpoint k is
then a foot of r besides y (`per_per_eq`), so k = y and z' is on the line yr.
Footprint: A1–A8 and `Upper3`. -/
theorem normal_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 U V Y0 Y Z Z' : P}
    (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0) (hY0 : G.Cong Y0 P0 Y0 Q0)
    (nUYV : ¬ G.Col U Y0 V) (nZ : ∀ W, G.Cong W P0 W Q0 → G.Per Z Y W)
    (nZ' : ∀ W, G.Cong W P0 W Q0 → G.Per Z' Y W) (hZY : Z ≠ Y) (hZ'Y : Z' ≠ Y) :
    G.Col Y Z Z' := by
  obtain ⟨R, oR, eR⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hZY (Ne.symm hZ'Y)
  have cYRZ : G.Col Y R Z := col_of_out h3 h4 h6 h7 oR
  have hRY : R ≠ Y := oR.1
  have cYZR : G.Col Y Z R := col_swap h3 h4 h6 h7 (col_rot (col_rot cYRZ))
  have nR : ∀ W, G.Cong W P0 W Q0 → G.Per R Y W := fun W hW =>
    per_col h1 h2 h3 h4 h5 h6 h7 (nZ W hW) hZY cYZR
  have eW : ∀ W, G.Cong W P0 W Q0 → G.Cong W R W Z' := fun W hW =>
    cong_comm h1 h2 (l10_12 h1 h2 h3 h4 h5 h6 h7 h8 (nR W hW) (nZ' W hW) (cong_comm h1 h2 eR)
      (cong_refl h1 h2 Y W))
  by_cases hRZ : R = Z'
  · rw [← hRZ]; exact cYZR
  · obtain ⟨K, mK⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 R Z'
    have hK : G.Cong K P0 K Q0 :=
      plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hRZ (eW U hU) (eW Y0 hY0) (eW V hV) hU hY0 hV nUYV
        (cong_left_comm h1 h2 mK.2)
    have pY : G.Per Y K R := ⟨Z', mK, eR⟩
    have e : Y = K := per_per_eq h1 h2 h3 h4 h5 h6 h7 (nR K hK) (per_symm h1 h2 h3 h4 h5 h6 h7 pY)
    rw [← e] at mK
    exact col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hRY) (Or.inr (Or.inl (bet_trivial h3 h4 R Y)))
      cYRZ (Or.inr (Or.inr (bet_symm h3 h4 h6 h7 mK.1)))

/-- **The foot of a point of σ on π lies on their common line** (σ ⊥ π along yy₂, zy its normal):
for x in σ off the line yy₂, the perpendicular xa' to yy₂ in σ is perpendicular to π
(`normal_transport`, through y₂ when a' = y).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem normal_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 Z Y Y2 W0 X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hY0 : G.Cong Y P0 Y Q0) (hY20 : G.Cong Y2 P0 Y2 Q0) (hW0 : G.Cong W0 P0 W0 Q0)
    (hY1 : G.Cong Y P1 Y Q1) (hY21 : G.Cong Y2 P1 Y2 Q1) (hZ1 : G.Cong Z P1 Z Q1)
    (hX1 : G.Cong X P1 X Q1) (hYY2 : Y ≠ Y2) (nW0 : ¬ G.Col Y Y2 W0) (hZY : Z ≠ Y)
    (nZ : ∀ W, G.Cong W P0 W Q0 → G.Per Z Y W) (nX : ¬ G.Col Y Y2 X) :
    ∃ A', G.Col Y Y2 A' ∧ ∀ W, G.Cong W P0 W Q0 → G.Per X A' W := by
  obtain ⟨A', cA', fA'⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nX
  have hA'0 : G.Cong A' P0 A' Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hYY2 hY0 hY20
  have hA'1 : G.Cong A' P1 A' Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hYY2 hY1 hY21
  have hXA' : X ≠ A' := by intro e; apply nX; rw [e]; exact cA'
  refine ⟨A', cA', ?_⟩
  by_cases hYA : Y = A'
  · have nY2YX : ¬ G.Col Y2 Y X := fun k => nX (col_swap h3 h4 h6 h7 k)
    obtain ⟨Qp, pQ, osQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nY2YX
    have hQ1 : G.Cong Qp P1 Qp Q1 :=
      os_in_plane h1 h2 h3 h4 h5 h6 h7 (Ne.symm hYY2) hY21 hY1 hX1 (os_symm osQ)
    have nQ : ¬ G.Col Y2 Y Qp := by obtain ⟨_, -, t⟩ := osQ; exact t.1
    have hQY2 : Qp ≠ Y2 := by
      intro e; apply nQ; rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y Y2))
    have nQ2 := normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hY0 hY20 hW0 hY1 hY21
      hZ1 hQ1 hYY2 nW0 hZY nZ hQY2 (per_symm h1 h2 h3 h4 h5 h6 h7 pQ)
    have p := fA' Y2 (Or.inl (bet_trivial h3 h4 Y Y2))
    rw [← hYA] at p
    rw [← hYA]
    exact normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hY20 hY0 hW0 hY21 hY1 hQ1 hX1
      (Ne.symm hYY2) (fun k => nW0 (col_swap h3 h4 h6 h7 k)) hQY2 nQ2
      (fun e => hXA' (e.trans hYA)) (per_symm h1 h2 h3 h4 h5 h6 h7 p)
  · exact normal_transport h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hY0 hA'0 hW0 hY1 hA'1 hZ1 hX1
      hYA (fun k => nW0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYA (Or.inr (Or.inl (bet_trivial h3 h4 A' Y)))
        (col_swap h3 h4 h6 h7 (col_rot (col_rot cA'))) k)) hZY nZ hXA'
      (per_symm h1 h2 h3 h4 h5 h6 h7 (fA' Y (Or.inr (Or.inl (bet_trivial h3 h4 Y2 Y)))))

/-- `normal_foot` for σ ⊥ π given by `PlanePerp` and a common line am: a point x of σ off π
has its foot on π on the line am.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem plane_perp_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 A M X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (pp : G.PlanePerp P1 Q1 P0 Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hA1 : G.Cong A P1 A Q1)
    (hM1 : G.Cong M P1 M Q1) (hAM : A ≠ M) (hX1 : G.Cong X P1 X Q1)
    (nX0 : ¬ G.Cong X P0 X Q0) :
    ∃ A', G.Col A M A' ∧ ∀ W, G.Cong W P0 W Q0 → G.Per X A' W := by
  obtain ⟨Z, Y, U, V, hZ1, hY1, hY0, hU0, hV0, hZY, nUYV, pU, pV⟩ := pp
  have nZ := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hY0 hU0 hV0 nUYV hZY pU pV
  have nZ0 : ¬ G.Cong Z P0 Z Q0 := fun hZ => hZY (per_self h1 h2 h3 h4 h5 h6 h7 (nZ Z hZ))
  have cY : G.Col A M Y := plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hY0 hA1 hM1 hY1 hZ1 nZ0
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  obtain ⟨Y2, cY2, hY2⟩ : ∃ Y2, G.Col A M Y2 ∧ Y2 ≠ Y := by
    by_cases e : A = Y
    · exact ⟨M, cAMM, fun e' => hAM (e.trans e'.symm)⟩
    · exact ⟨A, cAMA, e⟩
  have hYY2 : Y ≠ Y2 := Ne.symm hY2
  have hY20 := plane_col h1 h2 h3 h4 h5 h6 h7 cY2 hAM hA0 hM0
  have hY21 := plane_col h1 h2 h3 h4 h5 h6 h7 cY2 hAM hA1 hM1
  have lA : G.Col Y Y2 A := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cY cY2 cAMA
  have lM : G.Col Y Y2 M := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cY cY2 cAMM
  have nX : ¬ G.Col Y Y2 X := fun k => nX0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hYY2 hY0 hY20)
  have key : ∀ W0, G.Cong W0 P0 W0 Q0 → ¬ G.Col Y Y2 W0 →
      ∃ A', G.Col A M A' ∧ ∀ W, G.Cong W P0 W Q0 → G.Per X A' W := fun W0 hW0 nW0 => by
    obtain ⟨A', c, f⟩ := normal_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hY0 hY20 hW0 hY1 hY21
      hZ1 hX1 hYY2 nW0 hZY nZ nX
    exact ⟨A', col3 h1 h2 h3 h4 h5 h6 h7 h8 hYY2 lA lM c, f⟩
  by_cases cu : G.Col Y Y2 U
  · exact key V hV0 (fun cv => nUYV (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYY2 cu
      (Or.inr (Or.inl (bet_trivial h3 h4 Y2 Y))) cv))
  · exact key U hU0 cu

/-- **Perpendicular planes, symmetric**: if σ holds a perpendicular zy to τ, and σ, τ share the
line am, then τ holds a perpendicular to σ — the perpendicular qy to am in τ, which is
perpendicular to am and to zy, two lines of σ (`normal_all`).
Footprint: A1–A8 and `Upper3`. -/
theorem planePerp_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 P1 Q1 A M : P}
    (hPQ1 : P1 ≠ Q1) (pp : G.PlanePerp P0 Q0 P1 Q1)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hA1 : G.Cong A P1 A Q1)
    (hM1 : G.Cong M P1 M Q1) (hAM : A ≠ M) : G.PlanePerp P1 Q1 P0 Q0 := by
  obtain ⟨Z, Y, U, V, hZ0, hY0, hY1, hU1, hV1, hZY, nUYV, pU, pV⟩ := pp
  have nZ := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hY1 hU1 hV1 nUYV hZY pU pV
  have nZ1 : ¬ G.Cong Z P1 Z Q1 := fun hZ => hZY (per_self h1 h2 h3 h4 h5 h6 h7 (nZ Z hZ))
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  obtain ⟨Y2, cY2, hY2⟩ : ∃ Y2, G.Col A M Y2 ∧ Y2 ≠ Y := by
    by_cases e : A = Y
    · exact ⟨M, cAMM, fun e' => hAM (e.trans e'.symm)⟩
    · exact ⟨A, cAMA, e⟩
  have hYY2 : Y ≠ Y2 := Ne.symm hY2
  have hY20 := plane_col h1 h2 h3 h4 h5 h6 h7 cY2 hAM hA0 hM0
  have hY21 := plane_col h1 h2 h3 h4 h5 h6 h7 cY2 hAM hA1 hM1
  have nY2YZ : ¬ G.Col Y2 Y Z := fun k =>
    nZ1 (plane_col h1 h2 h3 h4 h5 h6 h7 (col_swap h3 h4 h6 h7 k) hYY2 hY1 hY21)
  have key : ∀ C, G.Cong C P1 C Q1 → ¬ G.Col Y Y2 C → G.PlanePerp P1 Q1 P0 Q0 := fun C hC nC => by
    obtain ⟨Qp, pQ, osQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nC
    have hQ1 : G.Cong Qp P1 Qp Q1 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hYY2 hY1 hY21 hC (os_symm osQ)
    have nQ : ¬ G.Col Y Y2 Qp := by obtain ⟨_, -, t⟩ := osQ; exact t.1
    have hQY : Qp ≠ Y := by
      intro e; apply nQ; rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y2 Y))
    exact ⟨Qp, Y, Y2, Z, hQ1, hY1, hY0, hY20, hZ0, hQY, nY2YZ, per_symm h1 h2 h3 h4 h5 h6 h7 pQ,
      per_symm h1 h2 h3 h4 h5 h6 h7 (nZ Qp hQ1)⟩
  by_cases cu : G.Col Y Y2 U
  · exact key V hV1 (fun cv => nUYV (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYY2 cu
      (Or.inr (Or.inl (bet_trivial h3 h4 Y2 Y))) cv))
  · exact key U hU1 cu

/-- **Two planes perpendicular to π meet off π only over a common point of their lines**: if
σ ⊥ π along am and τ ⊥ π along bn, a point x of σ and τ off π has its foot on π on am and on bn
(`plane_perp_foot`), one foot (`per_per_eq`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem planePerp_apart (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 P2 Q2 A M B N X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (hPQ2 : P2 ≠ Q2)
    (p1 : G.PlanePerp P1 Q1 P0 Q0) (p2 : G.PlanePerp P2 Q2 P0 Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hA1 : G.Cong A P1 A Q1)
    (hM1 : G.Cong M P1 M Q1) (hAM : A ≠ M)
    (hB0 : G.Cong B P0 B Q0) (hN0 : G.Cong N P0 N Q0) (hB2 : G.Cong B P2 B Q2)
    (hN2 : G.Cong N P2 N Q2) (hBN : B ≠ N)
    (hX1 : G.Cong X P1 X Q1) (hX2 : G.Cong X P2 X Q2) (nX0 : ¬ G.Cong X P0 X Q0) :
    ∃ K, G.Col A M K ∧ G.Col B N K := by
  obtain ⟨A1, c1, f1⟩ :=
    plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 p1 hA0 hM0 hA1 hM1 hAM hX1 nX0
  obtain ⟨A2, c2, f2⟩ :=
    plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ2 p2 hB0 hN0 hB2 hN2 hBN hX2 nX0
  have e : A1 = A2 := per_per_eq h1 h2 h3 h4 h5 h6 h7
    (f1 A2 (plane_col h1 h2 h3 h4 h5 h6 h7 c2 hBN hB0 hN0))
    (f2 A1 (plane_col h1 h2 h3 h4 h5 h6 h7 c1 hAM hA0 hM0))
  refine ⟨A1, c1, ?_⟩
  rw [e]; exact c2

/-- **Only one plane through a line of π is perpendicular to π**: if σ and τ are both
perpendicular to π and both hold the line am of π, every point x of σ is in τ.  Off π, the foot
a' of x is on am (`plane_perp_foot`); the perpendicular qa' to am in τ is perpendicular to π too,
and the normal at a' is unique (`normal_unique`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem planePerp_same (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 P2 Q2 A M X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (hPQ2 : P2 ≠ Q2)
    (p1 : G.PlanePerp P1 Q1 P0 Q0) (p2 : G.PlanePerp P2 Q2 P0 Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hA1 : G.Cong A P1 A Q1)
    (hM1 : G.Cong M P1 M Q1) (hA2 : G.Cong A P2 A Q2) (hM2 : G.Cong M P2 M Q2) (hAM : A ≠ M)
    (hX1 : G.Cong X P1 X Q1) : G.Cong X P2 X Q2 := by
  have p1' := p1
  obtain ⟨Z1, Y1, U, V, hZ11, -, hY10, hU0, hV0, hZY1, nUYV, pU1, pV1⟩ := p1'
  have nZ1 := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hY10 hU0 hV0 nUYV hZY1 pU1 pV1
  have nZ10 : ¬ G.Cong Z1 P0 Z1 Q0 := fun hZ => hZY1 (per_self h1 h2 h3 h4 h5 h6 h7 (nZ1 Z1 hZ))
  have p2' := p2
  obtain ⟨Z2, Y2, U2, V2, hZ22, -, hY20, hU20, hV20, hZY2, nUYV2, pU2, pV2⟩ := p2'
  have nZ2 := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hY20 hU20 hV20 nUYV2 hZY2 pU2 pV2
  have nZ20 : ¬ G.Cong Z2 P0 Z2 Q0 := fun hZ => hZY2 (per_self h1 h2 h3 h4 h5 h6 h7 (nZ2 Z2 hZ))
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  by_cases hX0 : G.Cong X P0 X Q0
  · exact plane_col h1 h2 h3 h4 h5 h6 h7
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hX0 hA1 hM1 hX1 hZ11 nZ10) hAM hA2 hM2
  · obtain ⟨A', cA', fA'⟩ :=
      plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 p1 hA0 hM0 hA1 hM1 hAM hX1 hX0
    have hA'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA0 hM0
    have hA'2 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA2 hM2
    obtain ⟨B', cB', hB'⟩ : ∃ B', G.Col A M B' ∧ B' ≠ A' := by
      by_cases e : A = A'
      · exact ⟨M, cAMM, fun e' => hAM (e.trans e'.symm)⟩
      · exact ⟨A, cAMA, e⟩
    have hB'2 := plane_col h1 h2 h3 h4 h5 h6 h7 cB' hAM hA2 hM2
    have hA'B' : A' ≠ B' := Ne.symm hB'
    have lA : G.Col A' B' A := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cB' cAMA
    have lM : G.Col A' B' M := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cB' cAMM
    have nZ2l : ¬ G.Col A' B' Z2 := fun k =>
      nZ20 (plane_col h1 h2 h3 h4 h5 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hA'B' lA lM k) hAM hA0 hM0)
    obtain ⟨Qp, pQ, osQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nZ2l
    have hQ2 : G.Cong Qp P2 Qp Q2 :=
      os_in_plane h1 h2 h3 h4 h5 h6 h7 hA'B' hA'2 hB'2 hZ22 (os_symm osQ)
    have nQ : ¬ G.Col A' B' Qp := by obtain ⟨_, -, t⟩ := osQ; exact t.1
    have hQA' : Qp ≠ A' := by
      intro e; apply nQ; rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 B' A'))
    have nQ0 : ¬ G.Cong Qp P0 Qp Q0 := fun h0 =>
      nQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cB'
        (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hA0 hM0 h0 hA2 hM2 hQ2 hZ22 nZ20))
    obtain ⟨A'', cA'', fA''⟩ :=
      plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ2 p2 hA0 hM0 hA2 hM2 hAM hQ2 nQ0
    have e : A'' = A' := per_per_eq h1 h2 h3 h4 h5 h6 h7 (fA'' A' hA'0)
      (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pQ hB'
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cB' cA'')))
    rw [e] at fA''
    have hXA' : X ≠ A' := by intro e'; apply hX0; rw [e']; exact hA'0
    have c := normal_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hU0 hV0 hY10 nUYV fA' fA'' hXA' hQA'
    exact plane_col h1 h2 h3 h4 h5 h6 h7 (col_swap h3 h4 h6 h7 (col_rot (col_rot c))) (Ne.symm hQA')
      hA'2 hQ2

/-- **`BisectMeet` from §9 and its right-angle case**: step 1 and step 2 give the common point
of the planes bisecting ab and ac unless one of the two dihedral angles they meet is right; the
second of those cannot occur (`no_perp_bisect`), and only the first is left to `BisectMeetRight`.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and `BisectMeetRight`. -/
theorem bisectMeet_of_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hr : G.BisectMeetRight) : G.BisectMeet := by
  intro A M B N C Q P0 Q0 hPQ hA hM hB nC h h'
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  rcases bisect_step1 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h with
    ⟨X1, e1, hX1, nX1⟩ | pp
  · rcases bisect_step2 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h h' e1 hX1 nX1 with
      r | pp
    · exact r
    · exact (no_perp_bisect h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h pp).elim
  · exact hr A M B N C Q P0 Q0 P1 Q1 hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h h' pp


/-- **§10 when c is off the plane of am and b.**  By §8 each of the planes bisecting ab and ac
holds a parallel to am; they meet at f (given here as `hF`; from §9 by `bisectMeet_nr` unless
the dihedral angle at am is right), and the parallel from f lies in both
(`omega_in_plane`, `omega_unique`), so in the plane bisecting bc.  Hence so does the parallel gt
from the midpoint g of bc: gt ⊥ bc, and gt ∥ bn, gt ∥ cq (§7).  Seen from b and from c the
figure is the same (`par_cong_angle`): cbn ≡ bcq.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_10_meet (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M B N C Q : P} (h : G.Corr B N A M)
    (h' : G.Corr C Q A M) (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0)
    (hB : G.Cong B P0 B Q0) (nC : ¬ G.Cong C P0 C Q0)
    (hF : ∃ F, G.Cong F A F B ∧ G.Cong F A F C) : G.Corr B N C Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h.1
  have nC' : ¬ G.Col B N C := fun k => nC (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm h.1.2.1) hB hN)
  have pBC := bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h.1 h'.1 nC'
  obtain ⟨F, eFB, eFC⟩ := hF
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1.1
  have hAB : A ≠ B := fun e => h.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hAC : A ≠ C := fun e => h'.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M C)))
  have hBC : B ≠ C := fun e => nC' (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 N C)))
  -- the planes bisecting ab and ac each hold a parallel to am (§8)
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  obtain ⟨D, X, hD0, hX0, hDab, hXab, pDX, -⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h
  obtain ⟨E, Y, -, -, hEac, hYac, pEY, -⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hC1 h'
  -- f is off the line am
  have nAAB : ¬ G.Cong A A A B := fun e => hAB (h3 A B A (cong_symm h1 h2 e))
  have nF : ¬ G.Col A M F := fun k =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hD0 pDX
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hDab hXab eFB hD0 hX0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA hM) hA nAAB) k
  -- the parallel from f lies in both bisecting planes
  obtain ⟨S1, hS1ab, p1⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAB hDab hXab eFB pDX nF
  obtain ⟨S2, hS2ac, p2⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAC hEac hYac eFC pEY nF
  have hS1ac : G.Cong S1 A S1 C :=
    in_of_out h1 h2 h3 h4 h5 h6 h7 (omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn p1 p2) eFC hS2ac
  have hFbc : G.Cong F B F C := cong_trans h1 h2 (cong_symm h1 h2 eFB) eFC
  have hS1bc : G.Cong S1 B S1 C := cong_trans h1 h2 (cong_symm h1 h2 hS1ab) hS1ac
  -- the midpoint g of bc, and its parallel in the plane bisecting bc
  obtain ⟨Gm, mG⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 B C
  have hGbc : G.Cong Gm B Gm C := cong_left_comm h1 h2 mG.2
  have hGB : Gm ≠ B := by
    intro e; rw [e] at hGbc; exact hBC (h3 B C B (cong_symm h1 h2 hGbc))
  have hGC : Gm ≠ C := by intro e; rw [e] at hGbc; exact hBC (h3 C B C hGbc).symm
  have cG : G.Col B Gm C := Or.inl mG.1
  have nG : ¬ G.Col A M Gm := fun k =>
    nC (plane_col h1 h2 h3 h4 h5 h6 h7 cG (Ne.symm hGB) hB (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA hM))
  obtain ⟨T, hTbc, pGT⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hBC hFbc hS1bc hGbc p1 nG
  -- gt ∥ bn and gt ∥ cq (§7)
  have nBB : ¬ G.Cong B B B C := fun e => hBC (h3 B C B (cong_symm h1 h2 e))
  have nCC : ¬ G.Cong C B C C := fun e => hBC (h3 C B C e).symm
  have hTG : T ≠ Gm := pGT.2.1
  have nGTB : ¬ G.Col Gm T B := fun k => nBB (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hTG) hGbc hTbc)
  have nGTC : ¬ G.Col Gm T C := fun k => nCC (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hTG) hGbc hTbc)
  have q1 := bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pGT h.1 nGTB
  have q2 := bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pGT h'.1 nGTC
  -- all in the plane of bn and g
  obtain ⟨P2, Q2, hPQ2, hB2, hN2, hG2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn B N Gm
  have hC2 : G.Cong C P2 C Q2 := plane_col h1 h2 h3 h4 h5 h6 h7 cG (Ne.symm hGB) hB2 hG2
  have hT2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hB2 hN2 hG2 q1
  have r1 : G.BolyaiPar B N Gm T := par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ2 hB2 hN2 hG2 q1
  obtain ⟨P3, Q3, hPQ3, hC3, hQ3, hG3⟩ := plane_through h1 h2 h3 h4 h5 h6 hn C Q Gm
  have r2 : G.BolyaiPar C Q Gm T := par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ3 hC3 hQ3 hG3 q2
  have hQ2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hG2 hT2 hC2 r2
  -- gt ⊥ bc, and the figure seen from b and from c
  have pB : G.Per B Gm T := per_symm h1 h2 h3 h4 h5 h6 h7 ⟨C, mG, hTbc⟩
  have pC : G.Per C Gm T :=
    per_symm h1 h2 h3 h4 h5 h6 h7 ⟨B, midpoint_symm h1 h2 h3 h4 h6 h7 mG, cong_symm h1 h2 hTbc⟩
  have ang := par_cong_angle3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hB2 hN2 hC2 hQ2 hG2 hT2 r1 r2 hGbc
    (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGB) hTG (Ne.symm hGC) hTG pB pC)
  exact ⟨pBC, conga_out h1 h2 h3 h4 h5 h6 h7 h8 ang ⟨Ne.symm hBC, hGB, Or.inr mG.1⟩ (out_refl h3 h4 h.1.2.1)
    ⟨hBC, hGC, Or.inr (bs mG.1)⟩ (out_refl h3 h4 h'.1.2.1)⟩

/-- **§10's bisecting planes meet unless the dihedral angle at am is right**: with α the plane
of a, m, b and β a plane of a, m, c (c off α), the planes bisecting ab and ac meet whenever α
holds no perpendicular to β (§9: `bisect_step1`, `bisect_step2`, `no_perp_bisect`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bisectMeet_nr (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C Q P0 Q0 P1 Q1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (hC1 : G.Cong C P1 C Q1) (h : G.Corr B N A M) (h' : G.Corr C Q A M)
    (nr : ¬ G.PlanePerp P0 Q0 P1 Q1) : ∃ F, G.Cong F A F B ∧ G.Cong F A F C := by
  rcases bisect_step1 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h with
    ⟨X1, e1, hX1, nX1⟩ | pp
  · rcases bisect_step2 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h h' e1 hX1 nX1 with
      r | pp
    · exact r
    · exact (no_perp_bisect h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h pp).elim
  · exact (nr pp).elim

/-- **§10 away from the right angle**: b ≏ a and c ≏ a give b ≏ c when c is off the plane α of
a, m, b and α holds no perpendicular to a plane β of a, m, c.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_10_nr (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C Q P0 Q0 P1 Q1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (nC : ¬ G.Cong C P0 C Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (hC1 : G.Cong C P1 C Q1) (h : G.Corr B N A M) (h' : G.Corr C Q A M)
    (nr : ¬ G.PlanePerp P0 Q0 P1 Q1) : G.Corr B N C Q :=
  bolyai_10_meet h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h h' hPQ hA hM hB nC
    (bisectMeet_nr h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA hM hB nC hA1 hM1 hC1 h h' nr)

/-! ### Bolyai §11–§12: the surface F and the line L -/

/-- **Bolyai's F** (§11) for the axis am: the point a and every point x whose parallel to am
corresponds to a (x ≏ a); today's horosphere. -/
abbrev FSurf (G : Tarski P) (A M X : P) : Prop := X = A ∨ ∃ N, G.Corr X N A M

/-- **Bolyai's L** (§11) of am in a plane through am: its section with F. -/
abbrev LCurve (G : Tarski P) (A M P0 Q0 X : P) : Prop := G.FSurf A M X ∧ G.Cong X P0 X Q0

/-- On one parallel to am, a point corresponding to a cannot lie ahead of another: if b ≏ a and
b' ≏ a with b' on the ray bn, then (e beyond b') ab'e ≡ b'am < bam ≡ abn < ab'e, the last by
the exterior-angle theorem.  Footprint: A1–A9 and A11. -/
theorem corr_ahead (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N B' N' : P} (h : G.Corr B N A M)
    (h' : G.Corr B' N' A M) (o : G.Out B B' N) : False := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨nABN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h.1
  have nAMB := h.1.1
  have nABM : ¬ G.Col A B M := fun k => nAMB (swap23 k)
  have hB'B : B' ≠ B := o.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMB
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABN
  have cB' : G.Col B N B' := col_of_out h3 h4 h6 h7 (out_symm o)
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have lineBN : ∀ {Z : P}, G.Col B N Z → ¬ G.Col A M Z := fun k =>
    bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h.1 k
  have nABB' : ¬ G.Col A B B' := fun k =>
    lineBN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hB'B) (Or.inr (Or.inl (bet_trivial h3 h4 B' B))) (swap23 cB')
      (col_rot k)) cAMA
  have hAB' : A ≠ B' := fun e => nABB' (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 B B')))
  -- e beyond b'; b'e is the parallel from b'
  obtain ⟨E, hBB'E, eE⟩ := h4 B B' B B'
  have hEB' : E ≠ B' := by
    intro e; rw [e] at eE; exact hB'B (h3 B B' B' (cong_symm h1 h2 eE)).symm
  have hEB : E ≠ B := by intro e; rw [e] at hBB'E; exact hB'B (h6 B B' hBB'E).symm
  have oE : G.Out B E N := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hEB, hB'B, Or.inr hBB'E⟩ o
  have p1 : G.BolyaiPar B' E A M := bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
    (bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 h.1 (out_symm oE)) (Or.inl hBB'E) (Ne.symm hEB')
  have oN' : G.Out B' E N' := bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 h'.1
  have angle1 : G.CongA A B' E B' A M := conga_out h1 h2 h3 h4 h5 h6 h7 h8 h'.2 (out_refl h3 h4 hAB') oN'
    (out_refl h3 h4 (Ne.symm hAB')) (out_refl h3 h4 (Ne.symm hAM))
  have angle2 : G.CongA A B E B A M := conga_out h1 h2 h3 h4 h5 h6 h7 h8 h.2 (out_refl h3 h4 hAB) oE
    (out_refl h3 h4 (Ne.symm hAB)) (out_refl h3 h4 (Ne.symm hAM))
  have u := u_increasing h1 h2 h3 h4 h5 h6 h7 h8 nABB' hBB'E hEB'
  -- b'am < bam: the ray ab' runs inside bam
  have osB'M : G.OS A B B' M := os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osNM)
    (Or.inl (bet_trivial h3 h4 A B)) (out_symm o))
  have inner : G.LtA B' A M B A M := by
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 (A := B) (B := A) (N := B') (N' := M) nABB' nABM osB'M with
      oo | i | i
    · exact (h.1.2.2.1 ⟨B', Or.inr o, Or.inr oo⟩).elim
    · have hno : ¬ G.Out A B' B := fun oo => nABB' (swap23 (col_of_out h3 h4 h6 h7 oo))
      exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nAMB
        (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB') (Ne.symm hAM))
          (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_symm h3 h4 h6 h7 i) hno))
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) (Ne.symm hAB))
    · exfalso
      obtain ⟨-, -, -, X, hBXB', hX⟩ := i
      rcases hX with e | oX
      · rw [e] at hBXB'; exact nABB' (Or.inr (Or.inr (bs hBXB')))
      · have rB : G.OnRay B N X := by
          by_cases hXB : X = B
          · exact Or.inl hXB
          · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXB, hB'B, Or.inl hBXB'⟩ o)
        exact h.1.2.2.1 ⟨X, rB, Or.inr oX⟩
  have nBAE : ¬ G.Col B A E := fun k =>
    lineBN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEB) (Or.inr (Or.inl (bet_trivial h3 h4 E B)))
      (swap23 (col_of_out h3 h4 h6 h7 (out_symm oE))) (swap23 k)) cAMA
  have nB'AE : ¬ G.Col B' A E := fun k =>
    nABB' (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEB') (swap23 k) (Or.inr (Or.inr hBB'E))
      (Or.inr (Or.inl (bet_trivial h3 h4 E B'))))
  have l1 := lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 angle1 inner
  have l2 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nABM l1
    (conga_symm h1 h2 angle2)
  exact lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nB'AE (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nBAE nB'AE l2 u)

/-- **§11, uniqueness, in the plane**: two points of one parallel to am that both correspond
to a coincide.  Footprint: A1–A9 and A11. -/
theorem corr_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N B' N' : P}
    (h : G.Corr B N A M) (h' : G.Corr B' N' A M) (c : G.Col B N B') : B = B' := by
  by_contra hne
  have hNB := h.1.2.1
  rcases bet_or_out h3 h4 h6 h7 (Ne.symm hne) hNB (col_rot (col_rot c)) with hb | o
  · have hB'N : B' ≠ N := by intro e; rw [e] at hb; exact hNB (h6 N B hb)
    have p : G.BolyaiPar B' N A M := bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h.1 (Or.inr hb) hB'N
    have oN : G.Out B' N N' := bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 p h'.1
    exact corr_ahead h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h' h (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hne, Ne.symm hB'N, Or.inl hb⟩ oN)
  · exact corr_ahead h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h h' o

/-- `corr_unique` in space.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_unique3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N B' N' : P} (h : G.Corr B N A M) (h' : G.Corr B' N' A M) (c : G.Col B N B') :
    B = B' := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h.1
  have hB' : G.Cong B' P0 B' Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 c (Ne.symm h.1.2.1) hB hN
  have hN' := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB' h'.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1.1
  exact congrArg Subtype.val (corr_unique a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨A, hA⟩)
    (M := ⟨M, hM⟩) (B := ⟨B, hB⟩) (N := ⟨N, hN⟩) (B' := ⟨B', hB'⟩) (N' := ⟨N', hN'⟩)
    ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h.1,
      (conga_T h1 h2 h3 h4 h5 h6 h7).2 h.2⟩
    ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B', hB'⟩) (n := ⟨N', hN'⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h'.1,
      (conga_T h1 h2 h3 h4 h5 h6 h7).2 h'.2⟩ c)

/-- The parallel to am from a point of a parallel dx runs along dx (§2).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_on_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3) {A M D X F : P}
    (h : G.BolyaiPar D X A M) (cF : G.Col D X F) :
    ∃ S, G.Col D X S ∧ G.BolyaiPar F S A M := by
  have cXX : G.Col D X X := Or.inl (bet_trivial h3 h4 D X)
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hD1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M D
  have hX1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hD1 h
  have hDX : D ≠ X := Ne.symm h.2.1
  have hF1 : G.Cong F P1 F Q1 := plane_col h1 h2 h3 h4 h5 h6 h7 cF hDX hD1 hX1
  by_cases hFD : F = D
  · rw [hFD]; exact ⟨X, cXX, h⟩
  rcases bet_or_out h3 h4 h6 h7 hFD (Ne.symm hDX) (col_rot (col_rot cF)) with hb | o
  · have hFX : F ≠ X := by intro e; rw [e] at hb; exact hDX (h6 X D hb).symm
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
      plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hD1 h.1
    exact ⟨X, cXX, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 (b := ⟨F, hF1⟩) (n := ⟨X, hX1⟩) (a := ⟨A, hA1⟩)
      (m := ⟨M, hM1⟩) (bolyai_par_src a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (X := ⟨D, hD1⟩)
        (Y := ⟨F, hF1⟩) (R := ⟨X, hX1⟩) (C := ⟨A, hA1⟩) (Q := ⟨M, hM1⟩)
        (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨D, hD1⟩) (n := ⟨X, hX1⟩) (a := ⟨A, hA1⟩) (m := ⟨M, hM1⟩) h)
        (Or.inr hb) (fun e => hFX (congrArg Subtype.val e)))⟩
  · obtain ⟨R', p, -, cR'⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 h (Or.inr o)
    exact ⟨R', cR', p⟩

/-- The parallel to am from a point of a parallel cq lies on the line cq.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem omega_on_line (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M C Q F W : P} (h : G.BolyaiPar C Q A M) (cF : G.Col C Q F)
    (p : G.BolyaiPar F W A M) : G.Col C Q W := by
  obtain ⟨S, cS, pS⟩ := par_on_line h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h cF
  have hCQ : C ≠ Q := Ne.symm h.2.1
  have hFS : F ≠ S := Ne.symm pS.2.1
  have cC : G.Col C Q C := Or.inr (Or.inl (bet_trivial h3 h4 Q C))
  have cQ : G.Col C Q Q := Or.inl (bet_trivial h3 h4 C Q)
  exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hFS (col3 h1 h2 h3 h4 h5 h6 h7 h8 hCQ cF cS cC) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hCQ cF cS cQ)
    (col_of_out h3 h4 h6 h7 (omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn pS p))

/-- A parallel cq to am carries a point corresponding to a (§5, §6).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M C Q : P} (h : G.BolyaiPar C Q A M) :
    ∃ F W, G.Col C Q F ∧ G.Corr F W A M := by
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  have hQ1 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 hC1 h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hC1 h.1
  obtain ⟨F, W, cF, pF, cc⟩ := corr_point a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (bolyai_par_symm a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC1⟩) (n := ⟨Q, hQ1⟩) (a := ⟨A, hA1⟩) (m := ⟨M, hM1⟩) h))
  exact ⟨F.1, W.1, cF, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 (bolyai_6 a1 a2 a3 a4 a5 a6 a7 a8 a9 pF cc),
    (conga_T h1 h2 h3 h4 h5 h6 h7).1 cc⟩

/-! ### Points of F off given planes (towards §10's right angle)

A plane that holds am, or a parallel to am, holds the parallel to am from each of its points.  A
line parallel to am meets such a plane only if it lies in it; so the point of F on the parallel
from a point e is off every such plane that misses e. -/

/-- A parallel to am from any point e off the line am, in space.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_exists3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M E : P} (nE : ¬ G.Col A M E) : ∃ S, G.BolyaiPar E S A M := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hE⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M E
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hE nE
  obtain ⟨S, pS⟩ := bolyai_par_exists a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨A, hA⟩)
    (B := ⟨E, hE⟩) (M := ⟨M, hM⟩) nE
  exact ⟨S.1, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨E, hE⟩) (n := S) (a := ⟨A, hA⟩)
    (m := ⟨M, hM⟩) pS⟩

/-- §2 in space, along the whole line: from any point h of the line of a parallel es to am a
parallel to am runs along that line.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_line_from (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M E S H : P} (p : G.BolyaiPar E S A M) (c : G.Col E S H) :
    ∃ S', G.BolyaiPar H S' A M ∧ G.Col E S S' := by
  by_cases o : G.OnRay E S H
  · obtain ⟨R', p', -, c'⟩ := bolyai_par_through h1 h2 h3 h4 h5 h6 h7 h8 p o
    exact ⟨R', p', c'⟩
  · have hSE : S ≠ E := p.2.1
    have hHE : H ≠ E := fun e => o (Or.inl e)
    have bH : G.Bet H E S := by
      rcases c with b | b | b
      · exact (o (Or.inr ⟨hHE, hSE, Or.inr b⟩)).elim
      · exact (o (Or.inr ⟨hHE, hSE, Or.inl (bet_symm h3 h4 h6 h7 b)⟩)).elim
      · exact b
    have hHS : H ≠ S := by intro e; rw [e] at bH; exact hSE (h6 S E bH)
    obtain ⟨P0, Q0, hPQ, hA, hM, hE⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M E
    have hS := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hE p
    have hH : G.Cong H P0 H Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 c (Ne.symm hSE) hE hS
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
      plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hE p.1
    exact ⟨S, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨H, hH⟩) (n := ⟨S, hS⟩)
      (a := ⟨A, hA⟩) (m := ⟨M, hM⟩)
      (bolyai_par_src a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (X := ⟨E, hE⟩) (Y := ⟨H, hH⟩)
        (R := ⟨S, hS⟩) (C := ⟨A, hA⟩) (Q := ⟨M, hM⟩)
        (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨E, hE⟩) (n := ⟨S, hS⟩) (a := ⟨A, hA⟩)
          (m := ⟨M, hM⟩) p)
        (Or.inr bH) (fun e => hHS (congrArg Subtype.val e))),
      Or.inl (bet_trivial h3 h4 E S)⟩

/-- A plane holding am holds the parallel to am from each of its points.  Footprint: A1–A8. -/
theorem par_closed_am (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {P0 Q0 A M : P} (hA : G.Cong A P0 A Q0)
    (hM : G.Cong M P0 M Q0) :
    ∀ X Y, G.Cong X P0 X Q0 → G.BolyaiPar X Y A M → G.Cong Y P0 Y Q0 := fun _ _ hX p =>
  par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hX p

/-- A plane holding a parallel uv to am holds the parallel to am from each of its points
(`omega_in_plane`, `omega_unique`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_closed_par (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M U V : P} (hPQ : P0 ≠ Q0) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (pUV : G.BolyaiPar U V A M) :
    ∀ X Y, G.Cong X P0 X Q0 → G.BolyaiPar X Y A M → G.Cong Y P0 Y Q0 := fun _ _ hX p => by
  obtain ⟨S1, hS1, p1⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hU hV hX pUV p.1
  exact in_of_out h1 h2 h3 h4 h5 h6 h7 (out_symm (omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn p1 p))
    hX hS1

/-- **A parallel to am meets a plane holding parallels to am only if it lies in it**: if such a
plane holds a point h of the line of the parallel es, it holds e.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_off3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M E S H : P}
    (hσ : ∀ X Y, G.Cong X P0 X Q0 → G.BolyaiPar X Y A M → G.Cong Y P0 Y Q0)
    (p : G.BolyaiPar E S A M) (c : G.Col E S H) (hH : G.Cong H P0 H Q0) :
    G.Cong E P0 E Q0 := by
  obtain ⟨S', p', c'⟩ := par_line_from h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p c
  exact plane_col h1 h2 h3 h4 h5 h6 h7
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm p.2.1) c c' (Or.inr (Or.inl (bet_trivial h3 h4 S E))))
    (Ne.symm p'.2.1) hH (hσ H S' hH p')

/-- A point of F on the parallel to am from a point e off am (§5, §6: `corr_exists`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_off3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M E : P} (nE : ¬ G.Col A M E) :
    ∃ S D R, G.BolyaiPar E S A M ∧ G.Col E S D ∧ G.Corr D R A M := by
  obtain ⟨S, p⟩ := par_exists3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn nE
  obtain ⟨D, R, c, h⟩ := corr_exists h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p
  exact ⟨S, D, R, p, c, h⟩

/-- Correspondence is symmetric in space (§6 in the plane of am and b).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_symm3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N : P} (h : G.Corr B N A M) : G.Corr A M B N := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  exact ⟨par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1, conga_symm h1 h2 h.2⟩

/-! ### §10's right angle is a theorem

`BisectMeetRight` holds in every absolute space.  At a right dihedral angle at am (α ⊥ β) the
argument of §9 fails at a, but the conclusion does not depend on a: move to another point d of F
where the angle is not right, show b ≏ c there (§10 away from the right angle), and then find the
common point of the bisecting planes from b, where the angle is not right either. -/

/-- **§10 from a, for a point d of F off α and β**, even when α ⊥ β: the plane of am and d is
perpendicular to α only if it is β (`planePerp_same`), so the angle at am is not right and
`bolyai_10_nr` gives b ≏ d.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_via_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N D R P0 Q0 P1 Q1 : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0)
    (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1) (rt : G.PlanePerp P0 Q0 P1 Q1)
    (hB : G.Corr B N A M) (hD : G.Corr D R A M) (nD0 : ¬ G.Cong D P0 D Q0)
    (nD1 : ¬ G.Cong D P1 D Q1) : G.Corr B N D R := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 hB.1.1
  obtain ⟨P2, Q2, hPQ2, hA2, hM2, hD2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M D
  refine bolyai_10_nr h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ2 hA0 hM0 hB0 nD0 hA2 hM2 hD2 hB hD ?_
  intro pp
  exact nD1 (planePerp_same h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ2 hPQ1
    (planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 pp hA0 hM0 hA2 hM2 hAM)
    (planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 rt hA0 hM0 hA1 hM1 hAM)
    hA0 hM0 hA2 hM2 hA1 hM1 hAM hD2)

/-- **`BisectMeetRight` is a theorem of absolute space** — the right-angle case of §10 needs no
assumption.  Let α ⊥ β along am (b in α, c in β), and γ the plane of bn and c.
1. A point d of F off α, β, γ (the parallel from the midpoint e of b'c, b' the reflection of b in
   a: `corr_off3`, `par_off3`); b ≏ d and c ≏ d from a (`corr_via_right`).
2. If the planes δb, δc through d's parallel and b, c are not perpendicular, b ≏ c from d
   (`bolyai_10_nr`; c is off δb since d is off γ).
3. If they are, take a point h of F in δb off α, β and the plane δ of am and d (the parallel from
   the midpoint of db or from the reflection of d in b).  Then b ≏ h, c ≏ h from a, and at h the
   angle is not right: δc ⊥ δb along d's parallel and the plane of h's parallel and c ⊥ δb along
   h's parallel would share c off δb, so the two parallels would meet (`planePerp_apart`).  So
   b ≏ c from h.
4. With b ≏ c, the angle at bn between α and γ is not right (β ⊥ α along am and γ ⊥ α along bn
   would share c), and §9 from b gives the common point of the bisecting planes
   (`bisectMeet_nr`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bisectMeetRight_holds (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3) :
    G.BisectMeetRight := by
  intro A M B N C Q P0 Q0 P1 Q1 hPQ hPQ1 hA0 hM0 hB0 nC0 hA1 hM1 hC1 hB hC rt
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 hB.1.1
  have hAB : A ≠ B := fun e => hB.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hBN : B ≠ N := Ne.symm hB.1.2.1
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 hB.1
  have nABN : ¬ G.Col A B N := (bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hB.1).1
  have rt' : G.PlanePerp P1 Q1 P0 Q0 :=
    planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 rt hA0 hM0 hA1 hM1 hAM
  have nB1 : ¬ G.Cong B P1 B Q1 := fun hB1 =>
    nC0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hB1 hA0 hM0 hB0 hB.1.1 hC1)
  have nBNC : ¬ G.Col B N C := fun k => nC0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hBN hB0 hN0)
  obtain ⟨P2, Q2, hPQ2, hB2, hN2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn B N C
  -- step 4: from b ≏ c to the common point
  have fin : G.Corr B N C Q → ∃ F, G.Cong F A F B ∧ G.Cong F A F C := by
    intro cBC
    have nr : ¬ G.PlanePerp P0 Q0 P2 Q2 := by
      intro pp
      obtain ⟨K, k1, k2⟩ := planePerp_apart h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hPQ2 rt'
        (planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 pp hB0 hN0 hB2 hN2 hBN)
        hA0 hM0 hA1 hM1 hAM hB0 hN0 hB2 hN2 hBN hC1 hC2 nC0
      exact par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA0 hM0 hB0 hB.1 k2 k1
    obtain ⟨F, e1, e2⟩ := bisectMeet_nr h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ2 hB0 hN0 hA0 nC0
      hB2 hN2 hC2 (corr_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB)
      (corr_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn cBC) nr
    exact ⟨F, cong_symm h1 h2 e1, cong_trans h1 h2 (cong_symm h1 h2 e1) e2⟩
  -- step 1: the point e, off α, β and γ
  obtain ⟨B', mB'⟩ := reflect_exists h1 h2 h4 A B
  have hB'A : B' ≠ A := by intro e; rw [e] at mB'; exact hAB (h3 B A A mB'.2).symm
  have hBB' : B ≠ B' := by intro e; rw [← e] at mB'; exact hAB (h6 B A mB'.1).symm
  have hB'0 : G.Cong B' P0 B' Q0 :=
    plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr (bs mB'.1))) hAB hA0 hB0
  have nB'1 : ¬ G.Cong B' P1 B' Q1 := fun h =>
    nB1 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr mB'.1)) (Ne.symm hB'A) hA1 h)
  have nB'2 : ¬ G.Cong B' P2 B' Q2 := fun h =>
    nC0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2
      (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bs mB'.1))) hBB' hB2 h) hB2 hN2
      hA0 hB0 hN0 nABN hC2)
  have hB'C : B' ≠ C := by intro e; apply nC0; rw [← e]; exact hB'0
  obtain ⟨E, mE⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 B' C
  have hEB' : E ≠ B' := by
    intro e; rw [e] at mE; exact hB'C (h3 B' C B' (cong_symm h1 h2 mE.2))
  have hEC : E ≠ C := by intro e; rw [e] at mE; exact hB'C (h3 B' C C mE.2)
  have nE0 : ¬ G.Cong E P0 E Q0 := fun h =>
    nC0 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl mE.1) (Ne.symm hEB') hB'0 h)
  have nE1 : ¬ G.Cong E P1 E Q1 := fun h =>
    nB'1 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs mE.1)) (Ne.symm hEC) hC1 h)
  have nE2 : ¬ G.Cong E P2 E Q2 := fun h =>
    nB'2 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs mE.1)) (Ne.symm hEC) hC2 h)
  have nAME : ¬ G.Col A M E := fun k => nE0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
  -- the point d of F
  obtain ⟨_, D, R, pE, cD, hD⟩ := corr_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn nAME
  have nD0 : ¬ G.Cong D P0 D Q0 := fun h =>
    nE0 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0)
      pE cD h)
  have nD1 : ¬ G.Cong D P1 D Q1 := fun h =>
    nE1 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1)
      pE cD h)
  have nD2 : ¬ G.Cong D P2 D Q2 := fun h =>
    nE2 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
      (par_closed_par h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ2 hB2 hN2 hB.1) pE cD h)
  have cB : G.Corr B N D R :=
    corr_via_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA0 hM0 hB0 hA1 hM1 rt hB hD nD0 nD1
  have cC : G.Corr C Q D R :=
    corr_via_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ1 hPQ hA1 hM1 hC1 hA0 hM0 rt' hC hD nD1 nD0
  have hDR : D ≠ R := Ne.symm hD.1.2.1
  obtain ⟨P3, Q3, hPQ3, hD3, hR3, hB3⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D R B
  obtain ⟨P4, Q4, hPQ4, hD4, hR4, hC4⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D R C
  have hN3 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hD3 hR3 hB3 cB.1
  have nC3 : ¬ G.Cong C P3 C Q3 := fun h =>
    nD2 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ3 hB3 hN3 h hB2 hN2 hC2 nBNC hD3)
  by_cases rD : G.PlanePerp P3 Q3 P4 Q4
  · -- step 3: a second point h of F in δb
    obtain ⟨P5, Q5, hPQ5, hA5, hM5, hD5⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M D
    have hDB : D ≠ B := by intro e; apply nD0; rw [e]; exact hB0
    have nB5 : ¬ G.Cong B P5 B Q5 := fun h =>
      nD0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ5 hA5 hM5 h hA0 hM0 hB0 hB.1.1 hD5)
    have key2 : ∀ E2, G.Cong E2 P3 E2 Q3 → ¬ G.Cong E2 P0 E2 Q0 → ¬ G.Cong E2 P1 E2 Q1 →
        ¬ G.Cong E2 P5 E2 Q5 → ∃ F, G.Cong F A F B ∧ G.Cong F A F C := by
      intro E2 hE23 nE20 nE21 nE25
      have nAME2 : ¬ G.Col A M E2 := fun k => nE20 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
      obtain ⟨_, H, W, pE2, cH, hH⟩ := corr_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn nAME2
      have cl3 := par_closed_par h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ3 hD3 hR3 hD.1
      have hS23 := cl3 _ _ hE23 pE2
      have hH3 : G.Cong H P3 H Q3 :=
        plane_col h1 h2 h3 h4 h5 h6 h7 cH (Ne.symm pE2.2.1) hE23 hS23
      have hW3 := cl3 H W hH3 hH.1
      have nH0 : ¬ G.Cong H P0 H Q0 := fun h =>
        nE20 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
          (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0) pE2 cH h)
      have nH1 : ¬ G.Cong H P1 H Q1 := fun h =>
        nE21 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
          (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1) pE2 cH h)
      have nH5 : ¬ G.Cong H P5 H Q5 := fun h =>
        nE25 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
          (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA5 hM5) pE2 cH h)
      have cBH : G.Corr B N H W :=
        corr_via_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hA0 hM0 hB0 hA1 hM1 rt hB hH nH0 nH1
      have cCH : G.Corr C Q H W :=
        corr_via_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ1 hPQ hA1 hM1 hC1 hA0 hM0 rt' hC hH nH1 nH0
      have hHW : H ≠ W := Ne.symm hH.1.2.1
      obtain ⟨P6, Q6, hPQ6, hH6, hW6, hC6⟩ := plane_through h1 h2 h3 h4 h5 h6 hn H W C
      refine fin (bolyai_10_nr h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ3 hPQ6 hH3 hW3 hB3 nC3
        hH6 hW6 hC6 cBH cCH ?_)
      intro pp
      obtain ⟨K, k1, k2⟩ := planePerp_apart h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ3 hPQ4 hPQ6
        (planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ4 rD hD3 hR3 hD4 hR4 hDR)
        (planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ6 pp hH3 hW3 hH6 hW6 hHW)
        hD3 hR3 hD4 hR4 hDR hH3 hW3 hH6 hW6 hHW hC4 hC6 nC3
      have nHWD : ¬ G.Col H W D := fun k => nH5 (by
        rw [corr_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hH hD k]; exact hD5)
      exact par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ3 hD3 hR3 hH3
        (bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hH.1 hD.1 nHWD) k2 k1
    -- the two candidates for e₂ on the line db
    obtain ⟨Mm, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 D B
    obtain ⟨D', mD'⟩ := reflect_exists h1 h2 h4 B D
    have hMB : Mm ≠ B := by intro e; rw [e] at mM; exact hDB (h3 D B B mM.2)
    have hD'B : D' ≠ B := by intro e; rw [e] at mD'; exact hDB (h3 D B B mD'.2)
    have hDD' : D ≠ D' := by intro e; rw [← e] at mD'; exact hDB (h6 D B mD'.1)
    have hMD : Mm ≠ D := by
      intro e; rw [e] at mM; exact hDB (h3 D B D (cong_symm h1 h2 mM.2))
    have hMD' : Mm ≠ D' := by
      intro e; rw [e] at mM; exact hD'B (bet_antisymm h6 h7 (bs mD'.1) (bs mM.1))
    have cM : G.Col D B Mm := Or.inr (Or.inl (bs mM.1))
    have cD' : G.Col D B D' := Or.inl mD'.1
    have hM3 := plane_col h1 h2 h3 h4 h5 h6 h7 cM hDB hD3 hB3
    have hD'3 := plane_col h1 h2 h3 h4 h5 h6 h7 cD' hDB hD3 hB3
    have nM0 : ¬ G.Cong Mm P0 Mm Q0 := fun h =>
      nD0 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl (bs mM.1)) (Ne.symm hMB) hB0 h)
    have nM5 : ¬ G.Cong Mm P5 Mm Q5 := fun h =>
      nB5 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl mM.1) (Ne.symm hMD) hD5 h)
    have nD'0 : ¬ G.Cong D' P0 D' Q0 := fun h =>
      nD0 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr mD'.1)) (Ne.symm hD'B) hB0 h)
    have nD'5 : ¬ G.Cong D' P5 D' Q5 := fun h =>
      nB5 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bs mD'.1))) hDD' hD5 h)
    by_cases iM1 : G.Cong Mm P1 Mm Q1
    · refine key2 D' hD'3 nD'0 ?_ nD'5
      intro iD'1
      exact nD1 (plane_col h1 h2 h3 h4 h5 h6 h7
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hDB cM cD' (Or.inr (Or.inl (bet_trivial h3 h4 B D))))
        hMD' iM1 iD'1)
    · exact key2 Mm hM3 nM0 iM1 nM5
  · -- step 2: the angle at d is not right
    exact fin (bolyai_10_nr h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ3 hPQ4 hD3 hR3 hB3 nC3
      hD4 hR4 hC4 cB cC rD)

/-- §10 for c off the plane of am and b (`bolyai_10_meet`; the bisecting planes meet by
`bisectMeet_of_right` and `bisectMeetRight_holds`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_10_off (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M B N C Q : P} (h : G.Corr B N A M)
    (h' : G.Corr C Q A M) (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0)
    (hB : G.Cong B P0 B Q0) (nC : ¬ G.Cong C P0 C Q0) : G.Corr B N C Q :=
  bolyai_10_meet h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h h' hPQ hA hM hB nC
    (bisectMeet_of_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn (bisectMeetRight_holds h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn) A M B N C Q P0 Q0 hPQ hA hM hB nC h h')

/-- **Bolyai, Appendix §10** ("Si bn ≏ am, et cp ≏ am: erit etiam bn ≏ cp"): if b and c both
correspond to a, they correspond to each other — bn ∥ cq and cbn ≡ bcq.  For c off the plane of
am and b, `bolyai_10_off`.  If all three lie in one plane, Bolyai takes a parallel fw ≏ am off
that plane (from any point off it, by §5–§6) and applies the first case three times: fw ≏ bn,
fw ≏ cq, then bn ≏ cq.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_10 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C Q : P} (h : G.Corr B N A M) (h' : G.Corr C Q A M)
    (nC : ¬ G.Col B N C) : G.Corr B N C Q := by
  obtain ⟨P0, Q0, hPQ0, hA0, hM0, hB0⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  by_cases hC0 : G.Cong C P0 C Q0
  · -- all in one plane: a corresponding parallel off it
    have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 h.1
    have nZ0 : ¬ G.Cong P0 P0 P0 Q0 := fun e => hPQ0 (h3 P0 Q0 P0 (cong_symm h1 h2 e))
    have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1.1
    have nAMZ : ¬ G.Col A M P0 := fun k => nZ0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
    obtain ⟨P1, Q1, hPQ1, hA1, hM1, hZ1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M P0
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
      plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hZ1 nAMZ
    obtain ⟨S, pS⟩ := bolyai_par_exists a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨A, hA1⟩)
      (B := ⟨P0, hZ1⟩) (M := ⟨M, hM1⟩) nAMZ
    obtain ⟨F, W, cF, pF, cc⟩ := corr_point a1 a2 a3 a4 a5 a6 a7 a8 a9 a11
      (bolyai_par_symm a1 a2 a3 a4 a5 a6 a7 a8 a9 a11
        pS)
    have cF3 : G.Corr F.1 W.1 A M := ⟨par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1
      (bolyai_6 a1 a2 a3 a4 a5 a6 a7 a8 a9 pF cc), (conga_T h1 h2 h3 h4 h5 h6 h7).1 cc⟩
    have pZS : G.BolyaiPar P0 S.1 A M := par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 pS
    have nF0 : ¬ G.Cong F.1 P0 F.1 Q0 := fun hF0 =>
      par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hZ1 pZS cF
        (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hF0 hA1 hM1 F.2 hZ1 nZ0)
    have c1 := bolyai_10_off h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h cF3 hPQ0 hA0 hM0 hB0 nF0
    have c2 := bolyai_10_off h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h' cF3 hPQ0 hA0 hM0 hC0 nF0
    obtain ⟨P2, Q2, hPQ2, hF2, hW2, hB2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn F.1 W.1 B
    have hN2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hF2 hW2 hB2 c1.1
    exact bolyai_10_off h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c1 c2 hPQ2 hF2 hW2 hB2
      (fun hC2 => nF0 (plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hB2 hN2 hC2 hB0 hN0 hC0 nC hF2))
  · exact bolyai_10_off h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h h' hPQ0 hA0 hM0 hB0 hC0


/-- **Bolyai, Appendix §11** ("In quavis recta, quae ∥ am est, F gaudet puncto, et nonnisi
uno"): every line parallel to am carries exactly one point of F — one by §5–§6
(`corr_exists`), at most one since a second would lie ahead of the first (`corr_unique`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_11 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M C Q : P} (h : G.BolyaiPar C Q A M) :
    (∃ F, G.Col C Q F ∧ G.FSurf A M F) ∧
      ∀ F F', G.Col C Q F → G.Col C Q F' → G.FSurf A M F → G.FSurf A M F' → F = F' := by
  obtain ⟨F, W, cF, c⟩ := corr_exists h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h
  refine ⟨⟨F, cF, Or.inr ⟨W, c⟩⟩, ?_⟩
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hC1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  have LD : ∀ {Z : P}, G.Col C Q Z → G.Col A M Z → False := fun k k' =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hC1 h k k'
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have hCQ : C ≠ Q := Ne.symm h.2.1
  rintro F F' cF cF' (e | ⟨W, c⟩) (e' | ⟨W', c'⟩)
  · rw [e] at cF; exact (LD cF cAMA).elim
  · rw [e] at cF; exact (LD cF cAMA).elim
  · rw [e'] at cF'; exact (LD cF' cAMA).elim
  · exact corr_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c c'
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hCQ cF (omega_on_line h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h cF c.1) cF')

/-- **Bolyai, Appendix §12** ("Si b ubivis in L ipsius am fuerit, et bn ∥≏ am; tum L ipsius am
et L ipsius bn coincidunt … Idem de F eodem modo patet"): for b on F with axis bn, F of am and F
of bn are the same — by §10 a point corresponding to a corresponds to b, and conversely (§11 for
a point on the line of the other axis).  So F has every bn as an axis.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_12 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N : P} (h : G.Corr B N A M) :
    ∀ X, G.FSurf A M X ↔ G.FSurf B N X := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have sym : G.Corr A M B N :=
    ⟨par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1, conga_symm h1 h2 h.2⟩
  intro X
  constructor
  · rintro (e | ⟨R, c⟩)
    · rw [e]; exact Or.inr ⟨M, sym⟩
    · by_cases k : G.Col X R B
      · exact Or.inl (corr_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c h k)
      · exact Or.inr ⟨R, bolyai_10 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c h k⟩
  · rintro (e | ⟨R, c⟩)
    · rw [e]; exact Or.inr ⟨N, h⟩
    · by_cases k : G.Col X R A
      · exact Or.inl (corr_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c sym k)
      · exact Or.inr ⟨R, bolyai_10 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c sym k⟩

/-- §12 for L: in any plane through am, L of am and L of bn are the same.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_12_L (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N P0 Q0 : P} (h : G.Corr B N A M) :
    ∀ X, G.LCurve A M P0 Q0 X ↔ G.LCurve B N P0 Q0 X := fun X =>
  ⟨fun ⟨f, p⟩ => ⟨(bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h X).1 f, p⟩,
   fun ⟨f, p⟩ => ⟨(bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h X).2 f, p⟩⟩


/-! ### Toward §13: Euclidean strips -/

/-- **A Euclidean strip** along the transversal fx: xs ∥ fw, and the transversal makes equal
corresponding angles with them (yxs ≡ xfw, y beyond x) — Bolyai's wxs + xfw... = 2R, i.e.
"bam + abn = 2R" for b = x, a = f. -/
abbrev EStrip (G : Tarski P) (F W X S : P) : Prop :=
  G.BolyaiPar X S F W ∧ ∃ Y, G.Bet F X Y ∧ Y ≠ X ∧ G.CongA Y X S X F W

/-- A ray inside an angle abc (off the line ba) is on c's side of ba.  Footprint: A1–A8. -/
theorem inangle_os (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C Pp : P} (nC : ¬ G.Col B A C) (h : G.InAngle Pp A B C)
    (nP : ¬ G.Col B A Pp) : G.OS B A Pp C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨-, hCB, -, X, hAXC, hX⟩ := h
  rcases hX with e | o
  · rw [e] at hAXC; exact (nC (Or.inr (Or.inr (bs hAXC)))).elim
  have hXA : X ≠ A := by
    intro e; rw [e] at o; exact nP (col_of_out h3 h4 h6 h7 o)
  have hCA : C ≠ A := fun e => nC (by rw [e]; exact Or.inl (bet_trivial h3 h4 B A))
  exact os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nC) (Or.inl (bet_trivial h3 h4 B A))
    ⟨hCA, hXA, Or.inr hAXC⟩) (Or.inr (Or.inl (bet_trivial h3 h4 A B))) o)

/-- **The exterior angle of a parallel** (Euclid I.16 for an open triangle): if rs ∥ fm, the
angle yrs (y beyond r on fr) is not smaller than rfm.  Otherwise copy rfm at r: that ray lies
inside frs, so it meets fm at w (rs ∥ fm), and in the triangle frw the exterior angle at r would
equal the interior angle at f.  Footprint: A1–A9. -/
theorem ext_par (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {F M R S Y : P} (h : G.BolyaiPar R S F M)
    (hY : G.Bet F R Y) (hYR : Y ≠ R) : ¬ G.LtA Y R S R F M := by
  intro lt
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨nFRS, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nFMR := h.1
  have hSR : S ≠ R := h.2.1
  have hRF : R ≠ F := fun e => nFMR (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M F)))
  have hMF : M ≠ F := fun e => nFMR (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 F R))
  have cRYF : G.Col R Y F := Or.inr (Or.inr hY)
  have cRFR : G.Col R F R := Or.inr (Or.inl (bet_trivial h3 h4 F R))
  have onRY : ∀ {Z : P}, G.Col R F Z → G.Col R Y Z := fun k =>
    col3 h1 h2 h3 h4 h5 h6 h7 h8 hRF cRFR (swap23 cRYF) k
  have nRYS : ¬ G.Col R Y S := fun k =>
    nFRS (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYR) (Or.inr (Or.inl (bet_trivial h3 h4 Y R)))
      cRYF k))
  have nFRM : ¬ G.Col F R M := fun k => nFMR (swap23 k)
  obtain ⟨Z, cZ, osZ⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nFRM hYR nRYS
  have nRYZ : ¬ G.Col R Y Z := by obtain ⟨_, t, -⟩ := osZ; exact t.1
  have hZR : Z ≠ R := fun e => nRYZ (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y R)))
  have lt2 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFRM lt cZ
  obtain ⟨P0, inP, -, cP⟩ := lt2
  have nRYP : ¬ G.Col R Y P0 := by
    intro k
    rcases bet_or_out h3 h4 h6 h7 hYR inP.2.2.1 (col_swap h3 h4 h6 h7 k) with hb | o
    · exact nRYS (Or.inr (Or.inr (bs (conga_bet h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP) hb))))
    · exact nRYS (col_of_out h3 h4 h6 h7 (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cP o))
  have osP : G.OS R Y P0 Z := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nRYZ inP nRYP
  have oS : G.Out R S P0 := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cP
    (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osZ) (os_symm osP))
  have inS : G.InAngle S Y R Z := by
    obtain ⟨a, b, -, X, hb, hx⟩ := inP
    exact ⟨a, b, hSR, X, hb, hx.imp id (fun o => out_trans h1 h2 h3 h4 h5 h6 h7 h8 o (out_symm oS))⟩
  have inZ : G.InAngle Z F R S := inangle_supp h1 h2 h3 h4 h5 h6 h7 h8 nRYS inS (bs hY) (Ne.symm hRF)
  have noZ : ¬ G.Out R Z S := fun o =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nRYZ (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nFRM lt cZ)
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hYR hSR) (out_refl h3 h4 hYR) (out_refl h3 h4 hSR)
        (out_refl h3 h4 hYR) o)
  obtain ⟨W, rR, rF⟩ := h.2.2.2 Z inZ noZ
  have hWR : W ≠ R := by
    intro e; rw [e] at rF
    rcases rF with e' | o
    · exact hRF e'
    · exact nFMR (swap23 (col_of_out h3 h4 h6 h7 o))
  have oRW : G.Out R W Z := by
    rcases rR with e | o
    · exact (hWR e).elim
    · exact o
  have hWF : W ≠ F := by
    intro e; rw [e] at oRW; exact nRYZ (onRY (col_of_out h3 h4 h6 h7 oRW))
  have oFW : G.Out F W M := by
    rcases rF with e | o
    · exact (hWF e).elim
    · exact o
  have nWFR : ¬ G.Col W F R := fun k =>
    nFMR (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hWF) (col_of_out h3 h4 h6 h7 oFW)
      (col_swap h3 h4 h6 h7 k) (Or.inr (Or.inl (bet_trivial h3 h4 W F))))))
  have nRWY : ¬ G.Col R W Y := fun k =>
    nRYZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hWR) (Or.inr (Or.inl (bet_trivial h3 h4 W R))) k
      (col_of_out h3 h4 h6 h7 oRW))
  have ext := exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nWFR hY hYR
  have c1 : G.CongA Y R W R F W := conga_trans h1 h2 h3 h4 h5 h6 h7 h8
    (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hYR hZR) (out_refl h3 h4 hYR) oRW (out_refl h3 h4 hYR)
      (out_refl h3 h4 hZR))
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cZ)
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (hRF) hMF) (out_refl h3 h4 (hRF))
        (out_refl h3 h4 hMF) (out_refl h3 h4 (hRF)) oFW))
  exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nRWY ext (conga_symm h1 h2 (conga_comm h1 h2 c1))

/-- **Congruent figures keep parallels** (§6's argument, in general): if qv ∥ pu and the figure
p, u, q, v is congruent to p', u', q', v' (pq ≡ p'q', qpu ≡ q'p'u', pqv ≡ p'q'v', u', v' on one
side of p'q'), then q'v' ∥ p'u'.  A ray from q' is copied to q, meets pu at y, and y is carried
back by SAS.  Footprint: A1–A9. -/
theorem par_cong (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {Pp U Q V Pp' U' Q' V' : P} (h : G.BolyaiPar Q V Pp U)
    (e : G.Cong Pp Q Pp' Q') (cP : G.CongA Q Pp U Q' Pp' U')
    (cQ : G.CongA Pp Q V Pp' Q' V') (os' : G.OS Pp' Q' U' V') : G.BolyaiPar Q' V' Pp' U' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨-, osVU⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nPUQ := h.1
  have nP'Q'U' : ¬ G.Col Pp' Q' U' := by obtain ⟨_, t, -⟩ := os'; exact t.1
  have nP'Q'V' : ¬ G.Col Pp' Q' V' := by obtain ⟨_, -, t⟩ := os'; exact t.1
  have nQ'P'U' : ¬ G.Col Q' Pp' U' := fun k => nP'Q'U' (col_swap h3 h4 h6 h7 k)
  have nQ'P'V' : ¬ G.Col Q' Pp' V' := fun k => nP'Q'V' (col_swap h3 h4 h6 h7 k)
  have hQP : Q ≠ Pp := fun e => nPUQ (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 U Pp)))
  have hUP : U ≠ Pp := cP.2.1
  have hQ'P' : Q' ≠ Pp' := cP.2.2.1
  have hU'P' : U' ≠ Pp' := cP.2.2.2.1
  have hV'Q' : V' ≠ Q' := cQ.2.2.2.1
  have hVQ : V ≠ Q := cQ.2.1
  have notQ : ∀ {Y : P}, G.Out Pp Y U → Y ≠ Q := fun {Y} o e' => by
    rw [e'] at o; exact nPUQ (swap23 (col_of_out h3 h4 h6 h7 o))
  have notQ' : ∀ {Y' : P}, G.Out Pp' Y' U' → Y' ≠ Q' := fun {Y'} o e' => by
    rw [e'] at o; exact nP'Q'U' (col_of_out h3 h4 h6 h7 o)
  -- SAS along the rays pu and p'u'
  have sas : ∀ {Y Y' : P}, G.Out Pp Y U → G.Out Pp' Y' U' → G.Cong Pp Y Pp' Y' →
      G.CongA Pp Q Y Pp' Q' Y' := fun {Y Y'} oY oY' eY => by
    have c := conga_out h1 h2 h3 h4 h5 h6 h7 h8 cP (out_refl h3 h4 hQP) oY (out_refl h3 h4 hQ'P') oY'
    obtain ⟨-, -, -, -, k⟩ := c
    have eQY : G.Cong Q Y Q' Y' := k Q Y Q' Y' (out_refl h3 h4 hQP) (out_refl h3 h4 oY.1)
      (out_refl h3 h4 hQ'P') (out_refl h3 h4 oY'.1) e eY
    exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hQP)) (out_refl h3 h4 (notQ oY))
      (out_refl h3 h4 (Ne.symm hQ'P')) (out_refl h3 h4 (notQ' oY')) (cong_comm h1 h2 e) eQY eY
  refine ⟨fun k => nP'Q'U' (swap23 k), hV'Q', ?_, ?_⟩
  · rintro ⟨Y', rQ', rP'⟩
    have hY'Q' : Y' ≠ Q' := by
      intro e'; rw [e'] at rP'
      rcases rP' with e'' | o
      · exact hQ'P' e''
      · exact nP'Q'U' (col_of_out h3 h4 h6 h7 o)
    have hY'P' : Y' ≠ Pp' := by
      intro e'; rw [e'] at rQ'
      rcases rQ' with e'' | o
      · exact hQ'P' e''.symm
      · exact nQ'P'V' (col_of_out h3 h4 h6 h7 o)
    have oQ' : G.Out Q' Y' V' := by
      rcases rQ' with e' | o
      · exact (hY'Q' e').elim
      · exact o
    have oP' : G.Out Pp' Y' U' := by
      rcases rP' with e' | o
      · exact (hY'P' e').elim
      · exact o
    obtain ⟨Y, oY, eY⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hUP (Ne.symm hY'P')
    have cY : G.CongA Pp Q Y Pp Q V := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (sas oY oP' eY)
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQ'P') hV'Q')
        (out_refl h3 h4 (Ne.symm hQ'P')) oQ' (out_refl h3 h4 (Ne.symm hQ'P'))
        (out_refl h3 h4 hV'Q')) (conga_symm h1 h2 cQ))
    have osYV : G.OS Q Pp Y V := os_swap h3 h4 h6 h7 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 osVU
      (Or.inr (Or.inl (bet_trivial h3 h4 Q Pp))) (out_symm oY)))
    exact h.2.2.1 ⟨Y, Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cY osYV), Or.inr oY⟩
  · intro X' hin hno
    by_cases oG : G.Out Q' Pp' X'
    · exact ⟨Pp', Or.inr oG, Or.inl rfl⟩
    have osX' : G.OS Q' Pp' V' X' := by
      obtain ⟨-, -, -, X0, hPX0V, hX0⟩ := hin
      rcases hX0 with e' | o
      · rw [e'] at hPX0V; exact (nQ'P'V' (Or.inr (Or.inr (bs hPX0V)))).elim
      have hX0P : X0 ≠ Pp' := by intro e'; rw [e'] at o; exact oG o
      exact os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'V') (Or.inl (bet_trivial h3 h4 Q' Pp'))
        ⟨fun e'' => nP'Q'V' (by rw [e'']; exact Or.inr (Or.inl (bet_trivial h3 h4 Q' Pp'))),
          hX0P, Or.inr hPX0V⟩) (Or.inr (Or.inl (bet_trivial h3 h4 Pp' Q'))) o
    obtain ⟨X, inX, noX, cX⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'V' (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 hin hno)
      (conga_symm h1 h2 cQ)
    obtain ⟨Y, rQ, rP⟩ := h.2.2.2 X inX noX
    by_cases hYP : Y = Pp
    · rw [hYP] at rQ
      rcases rQ with e' | o
      · exact (hQP e'.symm).elim
      · exact (oG (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cX o)).elim
    have oY : G.Out Pp Y U := by
      rcases rP with e' | o
      · exact (hYP e').elim
      · exact o
    have oQY : G.Out Q Y X := by
      rcases rQ with e' | o
      · exact ((notQ oY) e').elim
      · exact o
    obtain ⟨Y', oY', eY'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hU'P' (Ne.symm hYP)
    have cY' : G.CongA Pp' Q' Y' Pp' Q' X' := conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_symm h1 h2 (sas oY oY' (cong_symm h1 h2 eY')))
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQP) inX.2.2.1)
        (out_refl h3 h4 (Ne.symm hQP)) oQY (out_refl h3 h4 (Ne.symm hQP))
        (out_refl h3 h4 inX.2.2.1)) (conga_symm h1 h2 cX))
    have osY'X' : G.OS Q' Pp' Y' X' :=
      os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'U')
        (Or.inl (bet_trivial h3 h4 Q' Pp')) (out_symm oY'))) (os_swap h3 h4 h6 h7 os'))
        osX'
    exact ⟨Y', Or.inr (conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cY' osY'X'), Or.inr oY'⟩

/-- **§13 case I: a strip narrows** — if the strip along fx₂ is Euclidean, so is the strip along
fx₁ for x₁ between f and x₂: the parallel x₁s₁ makes x₂x₁s₁ ≥ x₁fw (exterior angle of x₁s₁ ∥ fw)
and ≤ y₂x₂s₂ ≡ x₁fw (exterior angle of x₂s₂ ∥ x₁s₁, §7).
Footprint: A1–A9 and A11. -/
theorem strip_down (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {F W X1 X2 S2 : P}
    (hs : G.EStrip F W X2 S2) (hb : G.Bet F X1 X2) (hX1F : X1 ≠ F) (hX12 : X1 ≠ X2) :
    ∃ S1, G.EStrip F W X1 S1 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nFWX2 := hs.1.1
  obtain ⟨nFX2S2, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hs.1
  have hX2F : X2 ≠ F := fun e => nFWX2 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 W F)))
  have hWF : W ≠ F := fun e => nFWX2 (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 F X2))
  have nFWX1 : ¬ G.Col F W X1 := fun k =>
    nFWX2 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1F) (Or.inr (Or.inl (bet_trivial h3 h4 X1 F))) (swap23 k)
      (Or.inl hb))
  obtain ⟨S1, p1⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nFWX1
  have nX2S2X1 : ¬ G.Col X2 S2 X1 := fun k =>
    nFX2S2 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX12) (Or.inl (bs hb)) (Or.inr (Or.inl (bet_trivial h3 h4 X1 X2)))
      (swap23 k))
  have p12 := bolyai_7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs.1 p1 nX2S2X1
  obtain ⟨Y2, hFX2Y2, hY2, c2⟩ := hs.2
  have na := ext_par h1 h2 h3 h4 h5 h6 h7 h8 h9 p1 hb (Ne.symm hX12)
  have nb := ext_par h1 h2 h3 h4 h5 h6 h7 h8 h9 p12 (bet_trans_right h3 h4 h6 h7 hb hFX2Y2) hY2
  have cFW : G.CongA X2 F W X1 F W := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hX2F hWF)
    (out_refl h3 h4 hX2F) (out_refl h3 h4 hWF) ⟨hX1F, hX2F, Or.inl hb⟩ (out_refl h3 h4 hWF)
  have nX1X2S1 : ¬ G.Col X1 X2 S1 := fun k => p12.1 (swap23 k)
  have nFX1W : ¬ G.Col F X1 W := fun k => nFWX1 (swap23 k)
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nX1X2S1 nFX1W with l | c | l
  · exact (na l).elim
  · exact ⟨S1, p1, X2, hb, Ne.symm hX12, c⟩
  · exact (nb (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c2 cFW) l)).elim

/-- **§13 case II, one step: a strip doubles** — if the strip along fx is Euclidean and x' is
beyond x with xx' ≡ fx, the strip along fx' is Euclidean: the figure f, fw, x, xs copied to
x, xs, x', x's' (`par_cong`) gives x's' ∥ xs ∥ fw (§7) with the same angles.
Footprint: A1–A9 and A11. -/
theorem strip_double (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {F W X S X' : P}
    (hs : G.EStrip F W X S) (hb : G.Bet F X X') (e : G.Cong X X' F X) (hX'X : X' ≠ X) :
    ∃ S', G.EStrip F W X' S' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨nFXS, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hs.1
  have nFWX := hs.1.1
  have hXF : X ≠ F := fun e => nFWX (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 W F)))
  have hWF : W ≠ F := fun e => nFWX (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 F X))
  have hSX : S ≠ X := hs.1.2.1
  have hX'F : X' ≠ F := by intro e; rw [e] at hb; exact hXF (h6 F X hb).symm
  obtain ⟨Y, hFXY, hYX, cY⟩ := hs.2
  have nXFS : ¬ G.Col X F S := fun k => nFXS (col_swap h3 h4 h6 h7 k)
  have nX'XS : ¬ G.Col X' X S := fun k =>
    nFXS (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX'X) (Or.inr (Or.inr hb)) (Or.inr (Or.inl (bet_trivial h3 h4 X' X)))
      (col_swap h3 h4 h6 h7 k))
  obtain ⟨S', cS', osS'⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nXFS (Ne.symm hX'X) nX'XS
  have nX'XS' : ¬ G.Col X' X S' := by obtain ⟨_, t, -⟩ := osS'; exact t.1
  have hS'X' : S' ≠ X' := fun e' => nX'XS' (by rw [e']; exact Or.inr (Or.inl (bet_trivial h3 h4 X X')))
  have oXX'Y : G.Out X X' Y := out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hX'X hYX (Ne.symm hXF) (bs hb)
    (bs hFXY)
  have cP : G.CongA X F W X' X S := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cY) (out_refl h3 h4 hXF)
    (out_refl h3 h4 hWF) oXX'Y (out_refl h3 h4 hSX)
  have pc : G.BolyaiPar X' S' X S := par_cong h1 h2 h3 h4 h5 h6 h7 h8 h9 hs.1 (cong_symm h1 h2 e) cP cS'
    (os_symm (os_swap h3 h4 h6 h7 osS'))
  have nX'S'F : ¬ G.Col X' S' F := fun k =>
    nX'XS' (col3 h1 h2 h3 h4 h5 h6 h7 h8 hX'F (Or.inr (Or.inl (bet_trivial h3 h4 F X'))) (Or.inr (Or.inl hb))
      (swap23 k))
  have q := bolyai_7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 pc (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs.1) nX'S'F
  obtain ⟨Y', hY', eY'⟩ := h4 F X' F X'
  have hY'X' : Y' ≠ X' := by
    intro e'; rw [e'] at eY'; exact hX'F (h3 F X' X' (cong_symm h1 h2 eY')).symm
  have c0 : G.CongA F X' S' F X S := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cS')
    ⟨Ne.symm hX'F, Ne.symm hX'X, Or.inr (bs hb)⟩ (out_refl h3 h4 hS'X')
    (out_refl h3 h4 (Ne.symm hXF)) (out_refl h3 h4 hSX)
  have c1 := conga_supp h1 h2 h3 h4 h5 h6 h7 h8 c0 hY' hY'X' hb hX'X
  have c2 : G.CongA X' X S X' F W := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP)
    (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hXF hWF) (out_refl h3 h4 hXF) (out_refl h3 h4 hWF)
      ⟨hX'F, hXF, Or.inr hb⟩ (out_refl h3 h4 hWF))
  exact ⟨S', q, Y', hY', hY'X', conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c1 c2⟩


/-- **§13 case II, by continuity instead of "ita porro, usquequo fk ≥ fr"**: if the strip along
fg is Euclidean, so is the strip along fx for every x on the ray fg.  Strips narrow
(`strip_down`) and double (`strip_double`); if some x failed, the Dedekind cut b (A11) between
the good and the bad points of gx would be good (as the double of the midpoint of fb), and then
its double — beyond b — would be good too.  Footprint: A1–A9 and A11. -/
theorem strip_ray (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {F W G0 S0 : P}
    (hs : G.EStrip F W G0 S0) : ∀ X, G.Out F X G0 → ∃ S, G.EStrip F W X S := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have down : ∀ {X1 X2 : P}, (∃ S, G.EStrip F W X2 S) → G.Bet F X1 X2 → X1 ≠ F →
      ∃ S, G.EStrip F W X1 S := fun {X1 X2} ⟨S, h⟩ hb hF => by
    by_cases e : X1 = X2
    · rw [e]; exact ⟨S, h⟩
    · exact strip_down h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h hb hF e
  have dbl : ∀ {X X' : P}, (∃ S, G.EStrip F W X S) → G.Bet F X X' → G.Cong X X' F X →
      X' ≠ X → ∃ S, G.EStrip F W X' S := fun {X X'} ⟨S, h⟩ hb e hne =>
    strip_double h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h hb e hne
  intro X oX
  by_contra hX
  have hXF : X ≠ F := oX.1
  have hG0F : G0 ≠ F := oX.2.1
  have hFG0X : G.Bet F G0 X := by
    rcases oX.2.2 with hb | hb
    · exact (hX (down ⟨S0, hs⟩ hb hXF)).elim
    · exact hb
  have order : ∀ a, a ∈ {y | G.Bet G0 y X ∧ ∃ S, G.EStrip F W y S} →
      ∀ b, b ∈ {y | G.Bet G0 y X ∧ ¬ ∃ S, G.EStrip F W y S} → G.Bet G0 a b := by
    intro a ha b hb'
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 ha.1 hb'.1 with h | h
    · exact h
    · by_cases hba : b = a
      · rw [hba]; exact bet_trivial h3 h4 G0 a
      have hFG0a : G.Bet F G0 a := bet_inner_trans h3 h4 h6 h7 hFG0X ha.1
      have hbF : b ≠ F := by
        intro e; rw [e] at h
        exact hG0F (bet_antisymm h6 h7 (bet_exch3 h1 h2 h3 h4 h5 h6 h7 h ha.1) hFG0X)
      exact (hb'.2 (down ha.2 (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hFG0a h) hbF)).elim
  obtain ⟨B0, hcut⟩ := h11 {y | G.Bet G0 y X ∧ ∃ S, G.EStrip F W y S}
    {y | G.Bet G0 y X ∧ ¬ ∃ S, G.EStrip F W y S} ⟨G0, order⟩
  have hGA : G.Bet G0 G0 X ∧ ∃ S, G.EStrip F W G0 S := ⟨bet_trivial_left h3 h4 h6 h7 G0 X, S0, hs⟩
  have hXB : G.Bet G0 X X ∧ ¬ ∃ S, G.EStrip F W X S := ⟨bet_trivial h3 h4 G0 X, hX⟩
  have hB0 : G.Bet G0 B0 X := hcut G0 hGA X hXB
  have hFG0B0 : G.Bet F G0 B0 := bet_inner_trans h3 h4 h6 h7 hFG0X hB0
  have hB0F : B0 ≠ F := by intro e; rw [e] at hFG0B0; exact hG0F (h6 F G0 hFG0B0).symm
  -- the cut point is good: it is the double of the midpoint of fb
  obtain ⟨H, mH⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 F B0
  have hHF : H ≠ F := by
    intro e; rw [e] at mH; exact hB0F (h3 F B0 F (cong_symm h1 h2 mH.2)).symm
  have hHB0 : H ≠ B0 := by
    intro e; rw [e] at mH; exact hB0F (h3 F B0 B0 mH.2).symm
  have PH : ∃ S, G.EStrip F W H S := by
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 mH.1 hFG0B0 with hb | hb
    · exact down ⟨S0, hs⟩ hb hHF
    · by_contra nPH
      have hG0HB0 : G.Bet G0 H B0 := bet_trans_right h3 h4 h6 h7 hb mH.1
      have := hcut G0 hGA H ⟨bet_exch3 h1 h2 h3 h4 h5 h6 h7 hG0HB0 hB0, nPH⟩
      exact hHB0 (bet_antisymm h6 h7 (bs this) (bs hG0HB0))
  have PB0 := dbl PH mH.1 (cong_symm h1 h2 mH.2) (Ne.symm hHB0)
  -- and so is its double, beyond the cut
  obtain ⟨B1, hB1, eB1⟩ := h4 F B0 F B0
  have hB1B0 : B1 ≠ B0 := by
    intro e; rw [e] at eB1; exact hB0F (h3 F B0 B0 (cong_symm h1 h2 eB1)).symm
  have PB1 := dbl PB0 hB1 eB1 hB1B0
  have hFB0X : G.Bet F B0 X := bet_exch2 h1 h2 h3 h4 h5 h6 h7 hFG0X hB0
  rcases l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hB0F) hB1 hFB0X with hb | hb
  · have := hcut B1 ⟨bet_exch2 h1 h2 h3 h4 h5 h6 h7 hB0 hb, PB1⟩ X hXB
    exact hB1B0 (bet_antisymm h6 h7 hb this).symm
  · exact hX (down PB1 (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hB1 hb) hXF)

/-- A Euclidean strip read from the other line: if the strip along ab (bn ∥ am) is Euclidean,
so is the strip along ba (am ∥ bn, §5–§6), the angles being supplements of each other.
Footprint: A1–A9 and A11. -/
theorem strip_symm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N : P}
    (hs : G.EStrip A M B N) : G.EStrip B N A M := by
  obtain ⟨Y0, hY0, hY0B, c⟩ := hs.2
  have nAMB := hs.1.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨Y, hY, eY⟩ := h4 B A B A
  have hYA : Y ≠ A := by
    intro e; rw [e] at eY; exact hAB (h3 B A A (cong_symm h1 h2 eY)).symm
  exact ⟨bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs.1, Y, hY, hYA, conga_symm h1 h2
    (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 c (bet_symm h3 h4 h6 h7 hY0) hAB hY hYA)⟩

/-- **Bolyai's reflection in the midpoint** (§13: "Δebg ≡ Δeaf … cadetque g in fe~"): if the
strip along ab is Euclidean, e is the midpoint of ab and f is on the ray am, the reflection g
of f in e lies on the line bn (behind b), and the strip along fg is Euclidean — base ray fw,
w beyond f.  Footprint: A1–A9 and A11. -/
theorem strip_reflect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B N E F G0 W : P}
    (hs : G.EStrip A M B N) (mE : G.Midpoint E A B) (oF : G.Out A F M) (hW : G.Bet A F W)
    (hWF : W ≠ F) (mG : G.Midpoint E F G0) : G.EStrip F W G0 N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨Y0, hY0, hY0B, cs⟩ := hs.2
  obtain ⟨nABN, osNM⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hs.1
  have nAMB := hs.1.1
  have nABM : ¬ G.Col A B M := fun k => nAMB (swap23 k)
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hMA : M ≠ A := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 A B))
  have hNB : N ≠ B := hs.1.2.1
  have hFA : F ≠ A := oF.1
  have hEA : E ≠ A := by intro e; rw [e] at mE; exact hAB (h3 A B A (cong_symm h1 h2 mE.2))
  have hEB : E ≠ B := by intro e; rw [e] at mE; exact hAB (h3 A B B mE.2)
  have cABA : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cABB : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have cABE : G.Col A B E := Or.inr (Or.inl (bs mE.1))
  have nABF : ¬ G.Col A B F := fun k =>
    nAMB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFA) (Or.inr (Or.inl (bet_trivial h3 h4 F A)))
      (col_of_out h3 h4 h6 h7 oF) (swap23 k))
  have hFE : F ≠ E := fun e => nABF (by rw [e]; exact cABE)
  have hGE : G0 ≠ E := by
    intro e; rw [e] at mG; exact hFE (h3 F E E mG.2)
  have hGF : G0 ≠ F := by intro e; rw [e] at mG; exact hFE (h6 F E mG.1)
  have nABG : ¬ G.Col A B G0 := fun k =>
    nABF (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hGE) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cABE k cABA) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cABE k cABB)
      (Or.inr (Or.inr mG.1)))
  -- the triangles eaf and ebg are congruent
  have eEA : G.Cong E A E B := cong_left_comm h1 h2 mE.2
  have eEF : G.Cong E F E G0 := cong_left_comm h1 h2 mG.2
  have vert : G.CongA A E F B E G0 := l11_14 h1 h2 h3 h4 h5 h6 h7 h8 mE.1 mG.1 (Ne.symm hEA) hFE (Ne.symm hEB) hGE
  obtain ⟨-, -, -, -, k⟩ := vert
  have eAF : G.Cong A F B G0 := k A F B G0 (out_refl h3 h4 (Ne.symm hEA)) (out_refl h3 h4 hFE)
    (out_refl h3 h4 (Ne.symm hEB)) (out_refl h3 h4 hGE) eEA eEF
  have cA : G.CongA E A F E B G0 := l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hEA) (out_refl h3 h4 hFA)
    (out_refl h3 h4 hEB) (out_refl h3 h4 (fun e => nABG (by rw [e]; exact cABB)))
    (cong_comm h1 h2 eEA) eAF eEF
  have cF : G.CongA E F A E G0 B := l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hFE))
    (out_refl h3 h4 (Ne.symm hFA)) (out_refl h3 h4 (Ne.symm hGE))
    (out_refl h3 h4 (fun e => nABG (by rw [← e]; exact cABB))) (cong_comm h1 h2 eEF)
    (cong_comm h1 h2 eAF) eEA
  -- g is on the line bn, behind b
  obtain ⟨N', hN', eN'⟩ := h4 N B N B
  have hN'B : N' ≠ B := by
    intro e; rw [e] at eN'; exact hNB (h3 N B B (cong_symm h1 h2 eN'))
  have nABN' : ¬ G.Col A B N' := fun k =>
    nABN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hN'B) (col_rot k) (Or.inr (Or.inl (bet_trivial h3 h4 N' B)))
      (Or.inr (Or.inr hN')))
  have tsFG : G.TS A B F G0 := ⟨nABF, nABG, E, cABE, mG.1⟩
  have tsNN' : G.TS A B N N' := ⟨nABN, nABN', B, cABB, hN'⟩
  have osFM : G.OS A B F M := os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nABM)
    (Or.inr (Or.inl (bet_trivial h3 h4 B A))) (out_symm oF))
  have tsFN' : G.TS A B F N' := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tsNN' (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osNM (os_symm osFM))
  have osGN' : G.OS A B G0 N' := l9_8_1 (ts_symm h3 h4 h6 h7 tsFG) (ts_symm h3 h4 h6 h7 tsFN')
  have osB : G.OS B E G0 N' := os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEB) (Or.inl (bs mE.1))
    (Or.inr (Or.inl (bet_trivial h3 h4 E B))) hAB osGN'
  have oEBA : G.Out B E A := ⟨hEB, hAB, Or.inl (bs mE.1)⟩
  have cG : G.CongA E B G0 E B N' := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cA)
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) hMA) ⟨hEA, Ne.symm hAB,
      Or.inl mE.1⟩ oF (out_refl h3 h4 (Ne.symm hAB)) (out_refl h3 h4 hMA))
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
        (l11_14 h1 h2 h3 h4 h5 h6 h7 h8 hY0 (bs hN') hAB hN'B hY0B hNB) cs))
        (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hAB hN'B) (out_refl h3 h4 hAB) (out_refl h3 h4 hN'B)
          oEBA (out_refl h3 h4 hN'B))))
  have oGN' : G.Out B G0 N' := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cG osB
  have hBGN : G.Bet G0 B N := bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oGN') (bs hN')
  have hGN : G0 ≠ N := by intro e; rw [e] at hBGN; exact hNB (h6 N B hBGN)
  -- the parallel from g, on the base fw
  have hWA : W ≠ A := by intro e; rw [e] at hW; exact hFA (h6 A F hW).symm
  have p := bolyai_par_tgt h1 h2 h3 h4 h5 h6 h7 h8 h9 (bolyai_par_src h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs.1 (Or.inr hBGN) hGN)
    (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hWA, hFA, Or.inr hW⟩ oF) (Or.inl hW) hWF
  -- the corresponding angles
  obtain ⟨Y', hY', eY'⟩ := h4 F G0 F G0
  have hY'G : Y' ≠ G0 := by
    intro e; rw [e] at eY'; exact hGF (h3 F G0 G0 (cong_symm h1 h2 eY')).symm
  obtain ⟨E', hE', eE'⟩ := h4 E F E F
  have hE'F : E' ≠ F := by
    intro e; rw [e] at eE'; exact hFE (h3 E F F (cong_symm h1 h2 eE')).symm
  have hBG : B ≠ G0 := oGN'.1.symm
  have a0 : G.CongA Y' G0 N Y' G0 B := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hY'G (Ne.symm hGN))
    (out_refl h3 h4 hY'G) (out_refl h3 h4 (Ne.symm hGN)) (out_refl h3 h4 hY'G)
    ⟨hBG, Ne.symm hGN, Or.inl hBGN⟩
  have a2 := conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cF) (bet_trans_right h3 h4 h6 h7 mG.1 hY') hY'G
    hE' hE'F
  have a3 : G.CongA E' F A E F W := l11_14 h1 h2 h3 h4 h5 h6 h7 h8 (bs hE') hW hE'F (Ne.symm hFA) (Ne.symm hFE) hWF
  have a4 : G.CongA E F W G0 F W := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFE) hWF)
    (out_refl h3 h4 (Ne.symm hFE)) (out_refl h3 h4 hWF) ⟨hGF, Ne.symm hFE, Or.inr mG.1⟩
    (out_refl h3 h4 hWF)
  exact ⟨p, Y', hY', hY'G, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 a0 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 a2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 a3 a4))⟩


/-- "abc + def = 2R": def is congruent to the supplement xbc of abc (x beyond b on ab). -/
abbrev Sum2R (G : Tarski P) (A B C D E F : P) : Prop :=
  ∃ X, G.Bet A B X ∧ X ≠ B ∧ G.CongA X B C D E F

/-- "abc + def < 2R": def is smaller than the supplement xbc of abc. -/
abbrev SumLt2R (G : Tarski P) (A B C D E F : P) : Prop :=
  ∃ X, G.Bet A B X ∧ X ≠ B ∧ G.LtA D E F X B C

/-! ### Sides and angles; the triangle inequality -/

/-- **The longer side faces the larger angle** (Euclid I.18): in a triangle abc, if bc < ba then
bac < bca.  Cut bd ≡ bc on ba: bdc ≡ bcd < bca (isosceles), and bdc, exterior to adc, exceeds
dac = bac (Euclid I.16).  Footprint: A1–A8. -/
theorem lta_of_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C : P} (nABC : ¬ G.Col A B C) (l : G.Lt B C B A) :
    G.LtA B A C B C A := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨⟨D, bD, eD⟩, nc⟩ := l
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABC
  have hCB : C ≠ B := fun e => nABC (by rw [e]; exact Or.inl (bet_trivial h3 h4 A B))
  have hAC : A ≠ C := fun e => nABC (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have cA : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cB : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have cD : G.Col A B D := Or.inr (Or.inl bD)
  have nl : ∀ {Y Z : P}, Y ≠ Z → G.Col A B Y → G.Col A B Z → ¬ G.Col C Y Z :=
    fun {Y Z} hYZ cy cz k => nABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cy cz cA) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cy cz cB)
      (col_rot k))
  have hDB : D ≠ B := fun e => by rw [e] at eD; exact hCB (h3 B C B eD).symm
  have hDA : D ≠ A := fun e => nc (by rw [← e]; exact eD)
  have hCD : C ≠ D := fun e => nABC (by rw [e]; exact cD)
  have iso : G.CongA B C D B D C := conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 eD hCB hDB hCD
  have inang : G.InAngle D B C A :=
    ⟨Ne.symm hCB, hAC, Ne.symm hCD, D, bD, Or.inr (out_refl h3 h4 (Ne.symm hCD))⟩
  have nOut : ¬ G.Out C D A := fun o => nl hDA cD cA (col_of_out h3 h4 h6 h7 o)
  have l1 : G.LtA B C D B C A := lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inang nOut
  have lext : G.LtA C A D C D B :=
    exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 (nl (Ne.symm hDA) cA cD) (bs bD) (Ne.symm hDB)
  have c1 : G.CongA B A C C A D :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) (Ne.symm hAC)) (out_refl h3 h4 (Ne.symm hAB))
      (out_refl h3 h4 (Ne.symm hAC)) (out_refl h3 h4 (Ne.symm hAC)) ⟨hDA, Ne.symm hAB, Or.inl (bs bD)⟩
  have c2 : G.CongA C D B B C D :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hCD (Ne.symm hDB)) (conga_symm h1 h2 iso)
  have nDCB : ¬ G.Col D C B := fun k => nl hDB cD cB (col_swap h3 h4 h6 h7 k)
  have l2 : G.LtA B A C B C D := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDCB (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c1 lext) c2
  have nCBD : ¬ G.Col C B D := nl (Ne.symm hDB) cB cD
  have nCBA : ¬ G.Col C B A := fun k => nABC (col_swap h3 h4 h6 h7 (col_rot k))
  exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nCBD nCBA l2 l1

/-- **The larger angle faces the longer side** (Euclid I.19): in a triangle abc, if bac < bca
then bc < ba.  Footprint: A1–A9. -/
theorem lt_of_lta (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C : P} (nABC : ¬ G.Col A B C)
    (l : G.LtA B A C B C A) : G.Lt B C B A := by
  have nCBA : ¬ G.Col C B A := fun k => nABC (col_swap h3 h4 h6 h7 (col_rot k))
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABC
  have hCB : C ≠ B := fun e => nABC (by rw [e]; exact Or.inl (bet_trivial h3 h4 A B))
  have hAC : A ≠ C := fun e => nABC (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have iso : G.Cong B A B C → False := fun e =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nCBA l (conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 e hAB hCB hAC)
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 B C B A with le | le
  · exact ⟨le, fun e => iso (cong_symm h1 h2 e)⟩
  · exfalso
    by_cases e : G.Cong B A B C
    · exact iso e
    · exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nABC nCBA l (lta_of_lt h1 h2 h3 h4 h5 h6 h7 h8 nCBA ⟨le, e⟩)

/-- **The triangle inequality** (Euclid I.20): with d on the ray ab beyond b and bd ≡ bc,
ac ≤ ad (= ab + bc).  In the triangle acd the angle at d is bdc ≡ bcd < acd (isosceles), so
ac < ad (I.19); on a line, directly.  Footprint: A1–A9. -/
theorem tri_ineq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D : P} (bD : G.Bet A B D) (eD : G.Cong B D B C) :
    G.Le A C A D := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cc : ∀ {X Y : P}, G.Cong X Y Y X := fun {X Y} => cong_right_comm h1 h2 (cong_refl h1 h2 X Y)
  have leBD : G.Le B C B D := le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_refl h1 h2 h3 h4 B D) eD (cong_refl h1 h2 B D)
  by_cases hCB : C = B
  · rw [hCB] at eD ⊢
    have e : B = D := h3 B D B eD
    rw [← e]; exact le_refl h1 h2 h3 h4 A B
  have hBD : B ≠ D := fun e => by rw [← e] at eD; exact hCB (h3 B C B (cong_symm h1 h2 eD)).symm
  by_cases hAB : A = B
  · rw [hAB]; exact leBD
  have leBDAD : G.Le B D A D := le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs bD)) cc cc
  by_cases cABC : G.Col A B C
  · rcases cABC with b | b | b
    · have e : C = D := construction_unique h1 h2 h3 h5 hAB b (cong_refl h1 h2 B C) bD eD
      rw [e]; exact le_refl h1 h2 h3 h4 A D
    · exact le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs b)) (le_of_bet h1 h2 bD)
    · exact le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 b) cc cc) (le_trans h1 h2 h3 h4 h5 h6 h7 h8 leBD leBDAD)
  have cA : G.Col A B A := Or.inr (Or.inl (bet_trivial h3 h4 B A))
  have cB : G.Col A B B := Or.inl (bet_trivial h3 h4 A B)
  have cD : G.Col A B D := Or.inl bD
  have nl : ∀ {Y Z : P}, Y ≠ Z → G.Col A B Y → G.Col A B Z → ¬ G.Col C Y Z :=
    fun {Y Z} hYZ cy cz k => cABC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cy cz cA) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAB cy cz cB)
      (col_rot k))
  have hDA : D ≠ A := fun e => hAB (by rw [e] at bD; exact h6 A B bD)
  have hCD : C ≠ D := fun e => cABC (by rw [e]; exact cD)
  have hAC : A ≠ C := fun e => cABC (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 B C)))
  have iso : G.CongA B C D B D C := conga_isosceles h1 h2 h3 h4 h5 h6 h7 h8 (cong_symm h1 h2 eD) hCB (Ne.symm hBD) hCD
  have c0 : G.CongA A D C B D C :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBD hCD) ⟨Ne.symm hDA, hBD, Or.inr (bs bD)⟩
      (out_refl h3 h4 hCD) (out_refl h3 h4 hBD) (out_refl h3 h4 hCD)
  have l0 : G.LtA D C B D C A :=
    lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨Ne.symm hCD, hAC, Ne.symm hCB, B, bs bD, Or.inr (out_refl h3 h4 (Ne.symm hCB))⟩
      (fun o => nl (Ne.symm hAB) cB cA (col_of_out h3 h4 h6 h7 o))
  have l1 : G.LtA B C D A C D :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nl hDA cD cA k)
      (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCB) (Ne.symm hCD)) l0)
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCD) hAC)
  have l : G.LtA A D C A C D := lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c0 (conga_symm h1 h2 iso)) l1
  have nDAC : ¬ G.Col D A C := fun k => nl hDA cD cA (col_rot (col_rot k))
  exact (lt_of_lta h1 h2 h3 h4 h5 h6 h7 h8 h9 nDAC l).1

/-! ### Saccheri quadrilaterals -/

/-- **A Saccheri quadrilateral** abcd: right angles at a and b, legs ad ≡ bc, c and d on one
side of the base ab; dc is the summit. -/
abbrev Saccheri (G : Tarski P) (A B C D : P) : Prop :=
  G.Per D A B ∧ G.Per A B C ∧ G.Cong A D B C ∧ G.OS A B C D

/-- The points of a Saccheri quadrilateral are distinct where they should be.
Footprint: A1–A7. -/
theorem sacc_ne (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) {A B C D : P} (s : G.Saccheri A B C D) :
    A ≠ B ∧ D ≠ A ∧ C ≠ B ∧ C ≠ D ∧ ¬ G.Col A B C ∧ ¬ G.Col A B D := by
  obtain ⟨pD, pC, -, os⟩ := s
  have nC : ¬ G.Col A B C := by obtain ⟨_, t, -⟩ := os; exact t.1
  have nD : ¬ G.Col A B D := by obtain ⟨_, -, t⟩ := os; exact t.1
  refine ⟨ne_of_not_col h3 h4 h6 h7 nC, fun e => nD (by rw [e]; exact Or.inr (Or.inl
    (bet_trivial h3 h4 B A))), fun e => nC (by rw [e]; exact Or.inl (bet_trivial h3 h4 A B)),
    fun e => ?_, nC, nD⟩
  rw [e] at pC
  exact ne_of_not_col h3 h4 h6 h7 nC (per_per_eq h1 h2 h3 h4 h5 h6 h7 pD (per_symm h1 h2 h3 h4 h5 h6 h7 pC))

/-- **The diagonals of a Saccheri quadrilateral are equal**: ac ≡ bd (the right triangles dab and
cba).  Footprint: A1–A8. -/
theorem sacc_diag (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C D : P} (s : G.Saccheri A B C D) : G.Cong A C B D := by
  obtain ⟨pD, pC, e, -⟩ := s
  have e' : G.Cong D B C A := l10_12 h1 h2 h3 h4 h5 h6 h7 h8 pD (per_symm h1 h2 h3 h4 h5 h6 h7 pC) (cong_comm h1 h2 e)
    (cong_right_comm h1 h2 (cong_refl h1 h2 A B))
  exact cong_comm h1 h2 (cong_symm h1 h2 e')

/-- **The summit angles of a Saccheri quadrilateral are equal** (Saccheri): adc ≡ bcd, by SSS
(ad ≡ bc, dc ≡ cd, ac ≡ bd).  Footprint: A1–A8. -/
theorem sacc_summit (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C D : P} (s : G.Saccheri A B C D) : G.CongA A D C B C D := by
  obtain ⟨hAB, hDA, hCB, hCD, -, -⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hDA)) (out_refl h3 h4 hCD)
    (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 (Ne.symm hCD)) (cong_comm h1 h2 s.2.2.1)
    (cong_right_comm h1 h2 (cong_refl h1 h2 D C)) (sacc_diag h1 h2 h3 h4 h5 h6 h7 h8 s)

/-- **The line joining the midpoints of base and summit is perpendicular to both**: with m the
midpoint of ab and n that of dc, amn and mnd are right angles.  md ≡ mc (the triangles mad and
mbc), and na ≡ nb (SAS from the equal summit angles).  Footprint: A1–A8. -/
theorem sacc_mid (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C D M N : P} (s : G.Saccheri A B C D) (mM : G.Midpoint M A B)
    (mN : G.Midpoint N D C) : G.Per A M N ∧ G.Per M N D := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨hAB, hDA, hCB, hCD, -, -⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  obtain ⟨pD, pC, e, os⟩ := s
  have pMAD : G.Per M A D :=
    per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pD) (Ne.symm hAB) (Or.inr (Or.inl (bs mM.1)))
  have pMBC : G.Per M B C := per_col h1 h2 h3 h4 h5 h6 h7 pC hAB (Or.inr (Or.inl mM.1))
  have eMD : G.Cong M D M C := l10_12 h1 h2 h3 h4 h5 h6 h7 h8 pMAD pMBC (cong_left_comm h1 h2 mM.2) e
  have hND : N ≠ D := by
    intro e'; rw [e'] at mN; exact hCD (h3 D C D (cong_symm h1 h2 mN.2)).symm
  have hNC : N ≠ C := by
    intro e'; rw [e'] at mN; exact hCD (h3 D C C mN.2).symm
  have c : G.CongA A D N B C N :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (sacc_summit h1 h2 h3 h4 h5 h6 h7 h8 ⟨pD, pC, e, os⟩) (out_refl h3 h4 (Ne.symm hDA))
      ⟨hND, hCD, Or.inl mN.1⟩ (out_refl h3 h4 (Ne.symm hCB))
      ⟨hNC, Ne.symm hCD, Or.inl (bs mN.1)⟩
  obtain ⟨-, -, -, -, k⟩ := c
  have eAN : G.Cong A N B N := k A N B N (out_refl h3 h4 (Ne.symm hDA)) (out_refl h3 h4 hND)
    (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 hNC) (cong_comm h1 h2 e)
    (cong_right_comm h1 h2 mN.2)
  exact ⟨per_symm h1 h2 h3 h4 h5 h6 h7 ⟨B, mM, cong_comm h1 h2 eAN⟩, ⟨C, mN, eMD⟩⟩

/-- **An obtuse angle**: larger than a right angle. -/
abbrev Obtuse (G : Tarski P) (A B C : P) : Prop :=
  ∃ X Y Z, G.Per X Y Z ∧ X ≠ Y ∧ Z ≠ Y ∧ G.LtA X Y Z A B C

/-- **Lambert's lemma** (the half of a Saccheri quadrilateral): in a quadrilateral amnd with right
angles at a, m and n (d and n on one side of am), if the angle at d is obtuse then nd < ma.
If nd ≡ ma, amnd is a Saccheri quadrilateral on mn and its summit angles nda ≡ mad are right.  If
nd > ma, cut nd' ≡ ma on nd: the summit angle mad' ≡ nd'a exceeds the obtuse angle adn (exterior
angle of ad'd), so the ray ad would lie inside mad' and cut the segment md' — but the lines ad and
mn never meet (two perpendiculars to am), so m and d' lie on one side of ad.
Footprint: A1–A9. -/
theorem lambert_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A M N D : P} (pA : G.Per D A M) (pM : G.Per A M N)
    (pN : G.Per M N D) (hAM : A ≠ M) (sDN : G.OS A M D N) (ob : G.Obtuse A D N) :
    G.Lt N D M A := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nAMD : ¬ G.Col A M D := by obtain ⟨_, t, -⟩ := sDN; exact t.1
  have nAMN : ¬ G.Col A M N := by obtain ⟨_, -, t⟩ := sDN; exact t.1
  have hDA : D ≠ A := fun e => nAMD (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have hNM : N ≠ M := fun e => nAMN (by rw [e]; exact Or.inl (bet_trivial h3 h4 A M))
  have hDN : D ≠ N := fun e => by
    rw [← e] at pM; exact hAM (per_per_eq h1 h2 h3 h4 h5 h6 h7 pA (per_symm h1 h2 h3 h4 h5 h6 h7 pM))
  -- the perpendiculars ad and mn never meet
  have noMeet : ∀ T, G.Col A D T → G.Col M N T → False := fun T k1 k2 =>
    hAM (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pA hDA k1) (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pM) hNM k2))
  have cADA : G.Col A D A := Or.inr (Or.inl (bet_trivial h3 h4 D A))
  have cADD : G.Col A D D := Or.inl (bet_trivial h3 h4 A D)
  have cMNM : G.Col M N M := Or.inr (Or.inl (bet_trivial h3 h4 N M))
  have cMNN : G.Col M N N := Or.inl (bet_trivial h3 h4 M N)
  have nADM : ¬ G.Col A D M := fun k => noMeet M k cMNM
  have nADN : ¬ G.Col A D N := fun k => noMeet N k cMNN
  have nMNA : ¬ G.Col M N A := fun k => noMeet A cADA k
  have nMND : ¬ G.Col M N D := fun k => noMeet D cADD k
  have osAD : G.OS A D M N := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nADM nADN with ⟨-, -, T, cT, bT⟩ | os
    · exact (noMeet T cT (Or.inr (Or.inl (bs bT)))).elim
    · exact os
  have osMN : G.OS M N A D := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nMNA nMND with ⟨-, -, T, cT, bT⟩ | os
    · exact (noMeet T (Or.inr (Or.inl (bs bT))) cT).elim
    · exact os
  obtain ⟨X, Y, Z, pXYZ, hXY, hZY, lt⟩ := ob
  have nDAN : ¬ G.Col D A N := fun k => nADN (col_swap h3 h4 h6 h7 k)
  -- nd ≡ ma is impossible
  have eqCase : G.Cong M A N D → False := fun e => by
    have sum : G.CongA M A D N D A := sacc_summit h1 h2 h3 h4 h5 h6 h7 h8 ⟨pM, pN, e, os_symm osMN⟩
    have pNDA : G.Per N D A := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 sum (per_symm h1 h2 h3 h4 h5 h6 h7 pA)
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nDAN lt
      (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hXY hZY (Ne.symm hDA) (Ne.symm hDN) pXYZ (per_symm h1 h2 h3 h4 h5 h6 h7 pNDA))
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 N D M A with le | le
  · exact ⟨le, fun e => eqCase (cong_symm h1 h2 e)⟩
  exfalso
  by_cases e : G.Cong M A N D
  · exact eqCase e
  -- nd > ma: cut nd' ≡ ma
  obtain ⟨D', bD', eD'⟩ := le
  have hD'D : D' ≠ D := fun e' => e (by rw [← e']; exact eD')
  have hD'N : D' ≠ N := fun e' => by rw [e'] at eD'; exact hAM (h3 M A N eD').symm
  have oND : G.Out N D D' := ⟨hDN, hD'N, Or.inr bD'⟩
  have osMN' : G.OS M N D' A := os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 osMN cMNN oND)
  have pN' : G.Per M N D' :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pN) hDN (col_of_out h3 h4 h6 h7 oND))
  have sum' : G.CongA M A D' N D' A := sacc_summit h1 h2 h3 h4 h5 h6 h7 h8 ⟨pM, pN', eD', osMN'⟩
  have cDD'N : G.Col D D' N := Or.inl (bs bD')
  have nADD' : ¬ G.Col A D D' := fun k =>
    nADN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hD'D) (col_rot k) (Or.inr (Or.inl (bet_trivial h3 h4 D' D))) cDD'N)
  have ext : G.LtA A D D' A D' N := exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nADD' (bs bD') (Ne.symm hD'N)
  have c1 : G.CongA A D N A D D' :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) (Ne.symm hDN)) (out_refl h3 h4 (Ne.symm hDA))
      (out_refl h3 h4 (Ne.symm hDN)) (out_refl h3 h4 (Ne.symm hDA)) ⟨hD'D, Ne.symm hDN, Or.inl (bs bD')⟩
  have l1 : G.LtA X Y Z A D D' := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDAN lt c1
  have nDAD' : ¬ G.Col D A D' := fun k => nADD' (col_swap h3 h4 h6 h7 k)
  have nD'AN : ¬ G.Col D' A N := fun k =>
    nADN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hD'N (swap23 k) (Or.inr (Or.inr (bs bD'))) (Or.inl (bet_trivial h3 h4 D' N)))
  have l2 : G.LtA X Y Z A D' N := lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nDAD' nD'AN l1 ext
  have hAD' : A ≠ D' := by
    intro e'; rw [e'] at nADD'; exact nADD' (Or.inr (Or.inl (bet_trivial h3 h4 D D')))
  have c2 : G.CongA A D' N M A D' :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hAD' (Ne.symm hD'N))
      (conga_symm h1 h2 sum')
  have l3 : G.LtA X Y Z M A D' := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nD'AN l2 c2
  have l4 : G.LtA M A D M A D' :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) hDA hXY hZY (per_symm h1 h2 h3 h4 h5 h6 h7 pA) pXYZ) l3
  -- so ad lies inside mad'
  obtain ⟨Pp, inP, -, cP⟩ := l4
  have hPA : Pp ≠ A := inP.2.2.1
  have pP : G.Per M A Pp := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cP (per_symm h1 h2 h3 h4 h5 h6 h7 pA)
  have nAMPp : ¬ G.Col A M Pp := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pP (col_swap h3 h4 h6 h7 k) with e' | e'
    · exact hAM e'.symm
    · exact hPA e'
  have nAMD' : ¬ G.Col A M D' := fun k =>
    l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nAMN, nAMD, D', k, bD'⟩ (os_symm sDN)
  have osDD' : G.OS A M D D' := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nAMD nAMD' with ⟨-, -, T, cT, bT⟩ | os
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nAMD, nAMN, T, cT, bet_exch3 h1 h2 h3 h4 h5 h6 h7 bT (bs bD')⟩ sDN).elim
    · exact os
  have osP : G.OS A M D Pp := os_trans h1 h2 h3 h4 h5 h6 h7 h8 osDD' (os_symm (inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nAMD' inP nAMPp))
  have oDP : G.Out A D Pp := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cP osP
  obtain ⟨-, -, -, X0, bX0, hX0⟩ := inP
  rcases hX0 with e0 | oX
  · rw [e0] at bX0; exact nAMD' (Or.inr (Or.inr (bs bX0)))
  · have oXD : G.Out A X0 D := out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX (out_symm oDP)
    have osAD' : G.OS A D M D' := os_out h1 h2 h3 h4 h5 h6 h7 h8 osAD cADD ⟨Ne.symm hDN, hD'D, Or.inr (bs bD')⟩
    exact l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nADM, nADD', X0, swap23 (col_of_out h3 h4 h6 h7 oXD), bX0⟩ osAD'

/-- **Doubling keeps order**: if n, m are the midpoints of dc and ab (d ≠ c) and nd < ma, then
dc < ab.  Cut me ≡ nd on ma and reflect e in m to e': ee' ≡ dc lies inside ab.
Footprint: A1–A8. -/
theorem lt_double (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C D M N : P} (mM : G.Midpoint M A B) (mN : G.Midpoint N D C)
    (hDC : D ≠ C) (l : G.Lt N D M A) : G.Lt D C A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cc : ∀ {X Y : P}, G.Cong X Y Y X := fun {X Y} => cong_right_comm h1 h2 (cong_refl h1 h2 X Y)
  obtain ⟨⟨E, bE, eE⟩, nc⟩ := l
  obtain ⟨E', mE⟩ := reflect_exists h1 h2 h4 M E
  have hND : N ≠ D := by
    intro e; rw [e] at mN; exact hDC (h3 D C D (cong_symm h1 h2 mN.2))
  have hEM : E ≠ M := by intro e; rw [e] at eE; exact hND (h3 N D M eE)
  have hE'M : E' ≠ M := by
    intro e; rw [e] at mE; exact hEM (h3 E M M mE.2)
  have bE'B : G.Bet M E' B :=
    l7_15 h1 h2 h3 h4 h5 h6 h7 h8 ⟨bet_trivial h3 h4 M M, cong_refl h1 h2 M M⟩ mE mM bE
  have e1 : G.Cong E M D N := cong_comm h1 h2 (cong_symm h1 h2 eE)
  have eEE' : G.Cong E E' D C := seg_add h1 h2 h3 h4 h5 mE.1 mN.1 e1
    (cong_trans h1 h2 (cong_trans h1 h2 (cong_symm h1 h2 mE.2) e1) mN.2)
  have bEE'B : G.Bet E E' B := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 mE.1 bE'B (Ne.symm hE'M)
  have bAEB : G.Bet A E B := bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs bE) mM.1
  have l1 : G.Le E E' E B := le_of_bet h1 h2 bEE'B
  have l2 : G.Le E B A B := le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs bAEB)) cc cc
  refine ⟨le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 l1 l2) eEE' (cong_refl h1 h2 A B), fun e => ?_⟩
  have eEB : G.Cong E B A B :=
    le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 l2 (le_cong h1 h2 h3 h4 h5 h6 h7 h8 l1 (cong_trans h1 h2 eEE' e) (cong_refl h1 h2 E B))
  have eA : E = A := between_cong h1 h2 h3 h4 h5 h6 h7 (bs bAEB) (cong_comm h1 h2 eEB)
  rw [eA] at eE
  exact nc eE

/-- **Obtuse summit angles make the summit shorter than the base** (Saccheri): if adc is obtuse in
the Saccheri quadrilateral abcd, then dc < ab — Lambert's lemma on the half amnd (m, n the
midpoints of base and summit), doubled.  Footprint: A1–A9. -/
theorem sacc_obtuse_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D : P} (s : G.Saccheri A B C D)
    (ob : G.Obtuse A D C) : G.Lt D C A B := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨hAB, hDA, hCB, hCD, nC, nD⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  obtain ⟨N, mN⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 D C
  obtain ⟨pAMN, pMND⟩ := sacc_mid h1 h2 h3 h4 h5 h6 h7 h8 s mM mN
  have pA : G.Per D A M :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 s.1) (Ne.symm hAB) (Or.inr (Or.inl (bs mM.1))))
  have hAM : A ≠ M := by
    intro e; rw [← e] at mM; exact hAB (h3 A B A (cong_symm h1 h2 mM.2))
  have hND : N ≠ D := by
    intro e; rw [e] at mN; exact hCD (h3 D C D (cong_symm h1 h2 mN.2)).symm
  have nN : ¬ G.Col A B N := fun k => l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nD, nC, N, k, mN.1⟩ (os_symm s.2.2.2)
  have osDN : G.OS A B D N := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nD nN with ⟨-, -, T, cT, bT⟩ | os
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nD, nC, T, cT, bet_exch3 h1 h2 h3 h4 h5 h6 h7 bT mN.1⟩ (os_symm s.2.2.2)).elim
    · exact os
  have sDN : G.OS A M D N := os_sub h1 h2 h3 h4 h5 h6 h7 h8 hAM (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
    (Or.inl mM.1) hAB osDN
  have nDAC : ¬ G.Col D A C := fun k =>
    hAB (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 s.1 hDA (col_swap h3 h4 h6 h7 k)) (per_symm h1 h2 h3 h4 h5 h6 h7 s.2.1))
  obtain ⟨X, Y, Z, p, hx, hz, l⟩ := ob
  have c : G.CongA A D C A D N :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDA) hCD) (out_refl h3 h4 (Ne.symm hDA))
      (out_refl h3 h4 hCD) (out_refl h3 h4 (Ne.symm hDA)) ⟨hND, hCD, Or.inl mN.1⟩
  have ob' : G.Obtuse A D N := ⟨X, Y, Z, p, hx, hz, lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDAC l c⟩
  exact lt_double h1 h2 h3 h4 h5 h6 h7 h8 mM mN (Ne.symm hCD) (lambert_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 pA pAMN pMND hAM sDN ob')

/-! ### Lengths along a line -/

/-- **Shifting keeps order**: on a ray from a, if y ≤ b', and w, z lie yw ≡ b'z beyond y and b',
then aw ≤ az.  Footprint: A1–A8. -/
theorem le_shift (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A Y B' W Z : P} (bY : G.Bet A Y B') (bW : G.Bet A Y W)
    (bZ : G.Bet A B' Z) (e : G.Cong Y W B' Z) : G.Le A W A Z := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cc : ∀ {X Y : P}, G.Cong X Y Y X := fun {X Y} => cong_right_comm h1 h2 (cong_refl h1 h2 X Y)
  by_cases hYB : Y = B'
  · rw [← hYB] at bZ e
    by_cases hAY : A = Y
    · rw [← hAY] at e; exact le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_refl h1 h2 h3 h4 A W) (cong_refl h1 h2 A W) e
    · rw [construction_unique h1 h2 h3 h5 hAY bW e bZ (cong_refl h1 h2 Y Z)]
      exact le_refl h1 h2 h3 h4 A Z
  have bYBZ : G.Bet Y B' Z := bet_trans_right h3 h4 h6 h7 bY bZ
  have bAYZ : G.Bet A Y Z := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bY bZ
  have lYW : G.Le Y W Y Z :=
    le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs bYBZ)) cc cc) (cong_symm h1 h2 e)
      (cong_refl h1 h2 Y Z)
  by_cases hWY : W = Y
  · rw [hWY]; exact le_of_bet h1 h2 bAYZ
  have hZY : Z ≠ Y := by
    intro e'; rw [e'] at bYBZ; exact hYB (h6 Y B' bYBZ)
  by_cases hAY : A = Y
  · rw [hAY]; exact lYW
  have o : G.Out Y W Z := ⟨hWY, hZY, l5_2 h1 h2 h3 h4 h5 h6 h7 hAY bW bAYZ⟩
  have bYWZ : G.Bet Y W Z := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 o lYW
  exact le_of_bet h1 h2 (bet_outer_trans h1 h2 h3 h4 h5 h6 h7 bW bYWZ (Ne.symm hWY))

/-- **Adding lengths keeps order**: if ab ≤ a'b' and bc ≤ b'c' (b between a and c, b' between a'
and c'), then ac ≤ a'c'.  Footprint: A1–A8. -/
theorem le_add (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C A' B' C' : P} (hb : G.Bet A B C) (hb' : G.Bet A' B' C')
    (l1 : G.Le A B A' B') (l2 : G.Le B C B' C') : G.Le A C A' C' := by
  obtain ⟨Y, bY, eY⟩ := l1
  obtain ⟨Z, bZ, eZ⟩ := l2
  obtain ⟨W, bW, eW⟩ := h4 A' Y B C
  have eAC : G.Cong A C A' W := seg_add h1 h2 h3 h4 h5 hb bW eY (cong_symm h1 h2 eW)
  have l : G.Le A' W A' Z :=
    le_shift h1 h2 h3 h4 h5 h6 h7 h8 bY bW (bet_inner_trans h3 h4 h6 h7 hb' bZ) (cong_trans h1 h2 eW eZ)
  exact le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 l (le_of_bet h1 h2 (bet_exch2 h1 h2 h3 h4 h5 h6 h7 hb' bZ)))
    (cong_symm h1 h2 eAC) (cong_refl h1 h2 A' C')

/-- **Complements reverse order**: for x, x' on the segment ay, if ax ≤ ax' then x'y ≤ xy.
Footprint: A1–A8. -/
theorem le_compl (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A X X' Y : P} (bX : G.Bet A X Y) (bX' : G.Bet A X' Y)
    (l : G.Le A X A X') : G.Le X' Y X Y := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cc : ∀ {X Y : P}, G.Cong X Y Y X := fun {X Y} => cong_right_comm h1 h2 (cong_refl h1 h2 X Y)
  have bXX' : G.Bet A X X' := by
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 bX bX' with b | b
    · exact b
    · have e : X' = X := between_cong h1 h2 h3 h4 h5 h6 h7 b
        (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 b) l)
      rw [e]; exact bet_trivial h3 h4 A X
  exact le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 (bs (bet_trans_right h3 h4 h6 h7 bXX' bX'))) cc cc

/-- **Saccheri's chain of quadrilaterals**: let abcd be a Saccheri quadrilateral whose summit is
shorter than its base, with e on ab and ae ≡ dc (so eb is the shortfall).  Reflecting the
quadrilateral again and again in its last leg lays copies side by side along the line ab: the base
points x₀, x on the ray ab, the summit points t₀, t, with legs ⊥ the base, each new base piece ≡
ab and each new summit piece ≡ dc.  The length of the broken summit line from d to t is at most
as (s a marker on the ray), and for every multiple eg of eb, the base outruns the summit by at
least that much: eg ≤ sx.  Footprint: A1–A9. -/
theorem sacc_chain (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E : P} (s : G.Saccheri A B C D)
    (bE : G.Bet A E B) (eE : G.Cong D C A E) (hEA : E ≠ A) :
    ∀ Gp, G.Grad E B Gp → ∃ X0 X T0 T S, G.Bet A X0 X ∧ X0 ≠ X ∧ G.Cong X0 X A B ∧
      G.Per T X X0 ∧ G.Per T0 X0 X ∧ G.Cong X T A D ∧ G.Cong X0 T0 A D ∧ G.Cong T0 T D C ∧
      G.Le D T A S ∧ G.Bet A S X ∧ S ≠ A ∧ G.Le E Gp S X := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cc : ∀ {X Y : P}, G.Cong X Y Y X := fun {X Y} => cong_right_comm h1 h2 (cong_refl h1 h2 X Y)
  have leC : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Le X Y Z W := fun {X Y Z W} e =>
    le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_refl h1 h2 h3 h4 X Y) (cong_refl h1 h2 X Y) e
  obtain ⟨hAB, hDA, hCB, hCD, -, -⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  intro Gp g
  induction g with
  | base =>
    exact ⟨A, B, D, C, E, bet_trivial_left h3 h4 h6 h7 A B, hAB,
      cong_refl h1 h2 A B, per_symm h1 h2 h3 h4 h5 h6 h7 s.2.1, s.1, cong_symm h1 h2 s.2.2.1, cong_refl h1 h2 A D,
      cong_refl h1 h2 D C, leC eE, bE, hEA, le_refl h1 h2 h3 h4 E B⟩
  | @step G0 G1 g bG eG ih =>
    obtain ⟨X0, X, T0, T, S, bX, hX0X, eX, pT, pT0, eT, eT0, eTT, lDT, bS, hSA, lG⟩ := ih
    have hTX : T ≠ X := by
      intro e'; rw [e'] at eT; exact hDA (h3 A D X (cong_symm h1 h2 eT)).symm
    have hT0X0 : T0 ≠ X0 := by
      intro e'; rw [e'] at eT0; exact hDA (h3 A D X0 (cong_symm h1 h2 eT0)).symm
    -- the next base point x₁ and summit point t₁: reflect in the line xt
    obtain ⟨X1, mX⟩ := reflect_exists h1 h2 h4 X X0
    obtain ⟨T1, rT0⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 X T T0
    have cXTX : G.Col X T X := Or.inr (Or.inl (bet_trivial h3 h4 T X))
    have cXTT : G.Col X T T := Or.inl (bet_trivial h3 h4 X T)
    have rX0 : G.ReflectL X T X0 X1 := ⟨X, cXTX, mX, fun W k => by
      obtain ⟨X0', m', e'⟩ := per_col h1 h2 h3 h4 h5 h6 h7 pT hTX k
      rw [reflect_unique h1 h2 h3 h5 m' mX] at e'; exact e'⟩
    have rX : G.ReflectL X T X X :=
      ⟨X, cXTX, ⟨bet_trivial h3 h4 X X, cong_refl h1 h2 X X⟩, fun W _ => cong_refl h1 h2 W X⟩
    have rT : G.ReflectL X T T T :=
      ⟨T, cXTT, ⟨bet_trivial h3 h4 T T, cong_refl h1 h2 T T⟩, fun W _ => cong_refl h1 h2 W T⟩
    have hXT : X ≠ T := Ne.symm hTX
    have e1 : G.Cong X0 T0 X1 T1 := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hXT rX0 rT0
    have e2 : G.Cong T T0 T T1 := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hXT rT rT0
    have e3 : G.Cong X T0 X T1 := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hXT rX rT0
    have hXX1 : X ≠ X1 := by
      intro e'; rw [← e'] at mX; exact hX0X (h3 X0 X X mX.2)
    have bXX1 : G.Bet A X X1 := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 bX mX.1 hX0X
    have eXX1 : G.Cong X X1 A B := cong_trans h1 h2 (cong_symm h1 h2 mX.2) eX
    have hT1X1 : T1 ≠ X1 := by
      intro e'; rw [e'] at e1; exact hT0X0 (h3 X0 T0 X1 e1).symm
    have pT1 : G.Per T1 X1 X := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8
      (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hT0X0) (out_refl h3 h4 (Ne.symm hX0X))
        (out_refl h3 h4 hT1X1) (out_refl h3 h4 hXX1) e1 (cong_right_comm h1 h2 mX.2)
        (cong_comm h1 h2 e3)) pT0
    have pTX1 : G.Per T X X1 := per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pT) hX0X
      (Or.inr (Or.inr (bs mX.1))))
    have eT1 : G.Cong X1 T1 A D := cong_trans h1 h2 (cong_symm h1 h2 e1) eT0
    have eTT1 : G.Cong T T1 D C := cong_trans h1 h2 (cong_symm h1 h2 e2) (cong_trans h1 h2 cc eTT)
    -- the summit marker grows by at most dc
    obtain ⟨S1, bS1, eS1⟩ := h4 A S D C
    obtain ⟨Z, bZ, eZ⟩ := h4 D T T T1
    have lDT1 : G.Le D T1 A S1 := le_trans h1 h2 h3 h4 h5 h6 h7 h8 (tri_ineq h1 h2 h3 h4 h5 h6 h7 h8 h9 bZ eZ)
      (le_add h1 h2 h3 h4 h5 h6 h7 h8 bZ bS1 lDT (leC (cong_trans h1 h2 (cong_trans h1 h2 eZ eTT1) (cong_symm h1 h2 eS1))))
    -- the base grows by ab = ae + eb: w on xx₁ with xw ≡ ae
    obtain ⟨W, oW, eW⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXX1) (Ne.symm hEA)
    have bXWX1 : G.Bet X W X1 := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 oW
      (le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 bE) (cong_symm h1 h2 eW) (cong_symm h1 h2 eXX1))
    have eWX1 : G.Cong W X1 E B := cong_comm h1 h2
      (cong_inner h1 h2 h3 h4 h5 h6 h7 (bs bXWX1) (bs bE) (cong_comm h1 h2 eXX1) (cong_comm h1 h2 eW))
    have bAXW : G.Bet A X W := bet_inner_trans h3 h4 h6 h7 bXX1 bXWX1
    have bSXW : G.Bet S X W := bet_trans_right h3 h4 h6 h7 bS bAXW
    have eSS1XW : G.Cong S S1 X W := cong_trans h1 h2 eS1 (cong_trans h1 h2 eE (cong_symm h1 h2 eW))
    have bASW : G.Bet A S W := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bS bAXW
    have hS1A : S1 ≠ A := by intro e'; rw [e'] at bS1; exact hSA (h6 A S bS1).symm
    have hWA : W ≠ A := by intro e'; rw [e'] at bASW; exact hSA (h6 A S bASW).symm
    have oS1W : G.Out A S1 W :=
      out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨hSA, hS1A, Or.inl bS1⟩) ⟨hSA, hWA, Or.inl bASW⟩
    have bAS1W : G.Bet A S1 W := bet_of_out_le h1 h2 h3 h4 h5 h6 h7 oS1W (le_shift h1 h2 h3 h4 h5 h6 h7 h8 bS bS1 bAXW eSS1XW)
    have eSX : G.Cong S X S1 W := cong_right_comm h1 h2
      (cong_inner h1 h2 h3 h4 h5 h6 h7 bSXW (bs (bet_trans_right h3 h4 h6 h7 bS1 bAS1W)) cc
        (cong_trans h1 h2 (cong_symm h1 h2 eSS1XW) cc))
    have bAWX1 : G.Bet A W X1 := bet_exch2 h1 h2 h3 h4 h5 h6 h7 bXX1 bXWX1
    have bS1WX1 : G.Bet S1 W X1 := bet_trans_right h3 h4 h6 h7 bAS1W bAWX1
    have lG1 : G.Le E G1 S1 X1 :=
      le_add h1 h2 h3 h4 h5 h6 h7 h8 bG bS1WX1 (le_cong h1 h2 h3 h4 h5 h6 h7 h8 lG (cong_refl h1 h2 E G0) eSX)
        (leC (cong_trans h1 h2 (cong_symm h1 h2 eG) (cong_symm h1 h2 eWX1)))
    exact ⟨X, X1, T, T1, S1, bXX1, hXX1, eXX1, pT1, pTX1, eT1, eT, eTT1, lDT1,
      bet_exch3 h1 h2 h3 h4 h5 h6 h7 bAS1W bAWX1, hS1A, lG1⟩

/-- **Saccheri–Legendre: no obtuse angle** (Saccheri 1733, *Euclides ab omni naevo vindicatus*,
Prop. XIV, in Dedekind's form): the summit angles of a Saccheri quadrilateral are never obtuse.
If they were, the summit would be shorter than the base (`sacc_obtuse_lt`), and in the chain of
copies (`sacc_chain`) the base would outrun the broken summit line by every multiple of the
shortfall — yet by the triangle inequality along a → d → t → x it never outruns it by more than
two legs; Archimedes (from Dedekind's axiom, `archimedes_le`) gives a multiple past that.
Footprint: A1–A9 and A11. -/
theorem sacc_not_obtuse (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B C D : P}
    (s : G.Saccheri A B C D) : ¬ G.Obtuse A D C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have leC : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Le X Y Z W := fun {X Y Z W} e =>
    le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_refl h1 h2 h3 h4 X Y) (cong_refl h1 h2 X Y) e
  intro ob
  obtain ⟨hAB, hDA, hCB, hCD, -, -⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  obtain ⟨⟨E, bE, eE⟩, nc⟩ := sacc_obtuse_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 s ob
  have hEA : E ≠ A := by intro e; rw [e] at eE; exact hCD (h3 D C A eE).symm
  have hEB : E ≠ B := by intro e; rw [e] at eE; exact nc eE
  -- the length 2·ad + eb, on the ray ad
  obtain ⟨P2, bP2, eP2⟩ := h4 A D A D
  obtain ⟨P3, bP3, eP3⟩ := h4 A P2 E B
  obtain ⟨Gp, g, lG⟩ := archimedes_le h1 h2 h3 h4 h5 h6 h7 h8 h11 (C := A) (D := P3) hEB
  obtain ⟨X0, X, T0, T, S, -, -, -, -, -, eT, -, -, lDT, bS, hSA, lGS⟩ :=
    sacc_chain h1 h2 h3 h4 h5 h6 h7 h8 h9 s bE eE hEA Gp g
  -- ax ≤ as + 2·ad
  obtain ⟨R1, bR1, eR1⟩ := h4 A S A D
  obtain ⟨R2, bR2, eR2⟩ := h4 A R1 A D
  obtain ⟨Z1, bZ1, eZ1⟩ := h4 A D D T
  obtain ⟨Y1, bY1, eY1⟩ := h4 A D A S
  have lAZ1 : G.Le A Z1 A Y1 := le_add h1 h2 h3 h4 h5 h6 h7 h8 bZ1 bY1 (le_refl h1 h2 h3 h4 A D)
    (le_cong h1 h2 h3 h4 h5 h6 h7 h8 lDT (cong_symm h1 h2 eZ1) (cong_symm h1 h2 eY1))
  have eY1R1 : G.Cong A Y1 R1 A := seg_add h1 h2 h3 h4 h5 bY1 (bs bR1)
    (cong_right_comm h1 h2 (cong_symm h1 h2 eR1)) (cong_right_comm h1 h2 eY1)
  have lAT : G.Le A T A R1 := le_trans h1 h2 h3 h4 h5 h6 h7 h8 (tri_ineq h1 h2 h3 h4 h5 h6 h7 h8 h9 bZ1 eZ1)
    (le_trans h1 h2 h3 h4 h5 h6 h7 h8 lAZ1 (leC (cong_right_comm h1 h2 eY1R1)))
  obtain ⟨Z2, bZ2, eZ2⟩ := h4 A T T X
  have lAX : G.Le A X A R2 := le_trans h1 h2 h3 h4 h5 h6 h7 h8 (tri_ineq h1 h2 h3 h4 h5 h6 h7 h8 h9 bZ2 eZ2)
    (le_add h1 h2 h3 h4 h5 h6 h7 h8 bZ2 bR2 lAT (leC (cong_trans h1 h2 eZ2 (cong_trans h1 h2
      (cong_left_comm h1 h2 eT) (cong_symm h1 h2 eR2)))))
  -- so sx ≤ 2·ad
  have bASR2 : G.Bet A S R2 := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bR1 bR2
  have hXA : X ≠ A := by intro e; rw [e] at bS; exact hSA (h6 A S bS).symm
  have hR2A : R2 ≠ A := by intro e; rw [e] at bASR2; exact hSA (h6 A S bASR2).symm
  have oXR2 : G.Out A X R2 := out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨hSA, hXA, Or.inl bS⟩) ⟨hSA, hR2A, Or.inl bASR2⟩
  have lSX : G.Le S X S R2 :=
    le_of_bet h1 h2 (bet_trans_right h3 h4 h6 h7 bS (bet_of_out_le h1 h2 h3 h4 h5 h6 h7 oXR2 lAX))
  have eSR2 : G.Cong S R2 A P2 := seg_add h1 h2 h3 h4 h5 (bet_trans_right h3 h4 h6 h7 bR1 bR2) bP2
    eR1 (cong_trans h1 h2 eR2 (cong_symm h1 h2 eP2))
  -- but 2·ad + eb ≤ eg ≤ sx
  have l : G.Le A P3 A P2 := le_trans h1 h2 h3 h4 h5 h6 h7 h8 lG (le_trans h1 h2 h3 h4 h5 h6 h7 h8 lGS (le_cong h1 h2 h3 h4 h5 h6 h7 h8 lSX
    (cong_refl h1 h2 S X) eSR2))
  have e23 : P2 = P3 := between_cong h1 h2 h3 h4 h5 h6 h7 bP3 (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 bP3) l)
  rw [← e23] at eP3
  exact hEB (h3 E B P2 (cong_symm h1 h2 eP3))

/-! ### Distance from a line along a ray (towards `AngleCont`)

`AngleCont` asks for a point c on am at which b is seen under a given angle.  Angles are hard to
make continuous, distances easy: the distance to a line changes by at most the distance moved.
So the plan fixes the angle and varies the distance — on a ray making that angle with a line,
a point exactly as far from the line as b (Dedekind), then a congruent right triangle at b.  The
ray must first rise above every height (Aristotle's axiom), from the doubling below and
Archimedes. -/

/-- **Lambert's lemma, converse**: in a quadrilateral amnd with right angles at a, m and n (d and
n on one side of am), if nd < ma then the angle at d is obtuse.  Cut ma' ≡ nd on ma: mnda' is a
Saccheri quadrilateral on mn, its summit angle ma'd is obtuse (exterior angle of a'ad, which is
right at a), so is nda', and a' lies inside the angle nda (the lines dn and am never meet, both
being perpendicular to mn).  Footprint: A1–A9. -/
theorem lambert_obtuse (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A M N D : P} (pA : G.Per D A M) (pM : G.Per A M N)
    (pN : G.Per M N D) (hAM : A ≠ M) (sDN : G.OS A M D N) (lt : G.Lt N D M A) :
    G.Obtuse A D N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nAMD : ¬ G.Col A M D := by obtain ⟨_, t, -⟩ := sDN; exact t.1
  have nAMN : ¬ G.Col A M N := by obtain ⟨_, -, t⟩ := sDN; exact t.1
  have hDA : D ≠ A := fun e => nAMD (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have hNM : N ≠ M := fun e => nAMN (by rw [e]; exact Or.inl (bet_trivial h3 h4 A M))
  have hDN : D ≠ N := fun e => by
    rw [← e] at pM; exact hAM (per_per_eq h1 h2 h3 h4 h5 h6 h7 pA (per_symm h1 h2 h3 h4 h5 h6 h7 pM))
  have noMeet : ∀ T, G.Col A D T → G.Col M N T → False := fun T k1 k2 =>
    hAM (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pA hDA k1) (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pM) hNM k2))
  -- the perpendiculars dn and am to mn never meet either
  have noMeet2 : ∀ T, G.Col D N T → G.Col A M T → False := fun T k1 k2 =>
    hNM (per_per_eq h1 h2 h3 h4 h5 h6 h7
      (per_col h1 h2 h3 h4 h5 h6 h7 pM hAM (col_swap h3 h4 h6 h7 k2))
      (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pN) hDN (col_swap h3 h4 h6 h7 k1))).symm
  have cMNM : G.Col M N M := Or.inr (Or.inl (bet_trivial h3 h4 N M))
  have cMNN : G.Col M N N := Or.inl (bet_trivial h3 h4 M N)
  have nADM : ¬ G.Col A D M := fun k => noMeet M k cMNM
  have nADN : ¬ G.Col A D N := fun k => noMeet N k cMNN
  have nMNA : ¬ G.Col M N A := fun k => noMeet A (Or.inr (Or.inl (bet_trivial h3 h4 D A))) k
  have nMND : ¬ G.Col M N D := fun k => noMeet D (Or.inl (bet_trivial h3 h4 A D)) k
  have osAD : G.OS A D M N := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nADM nADN with ⟨-, -, T, cT, bT⟩ | os
    · exact (noMeet T cT (Or.inr (Or.inl (bs bT)))).elim
    · exact os
  have osMN : G.OS M N A D := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nMNA nMND with ⟨-, -, T, cT, bT⟩ | os
    · exact (noMeet T (Or.inr (Or.inl (bs bT))) cT).elim
    · exact os
  -- cut ma' ≡ nd on ma
  obtain ⟨⟨A', bA', eA'⟩, ne⟩ := lt
  have hA'A : A' ≠ A := by intro e; rw [e] at eA'; exact ne eA'
  have hA'M : A' ≠ M := by intro e; rw [e] at eA'; exact hDN (h3 N D M eA').symm
  have oMA : G.Out M A A' := ⟨hAM, hA'M, Or.inr bA'⟩
  have cMAA' : G.Col M A A' := col_of_out h3 h4 h6 h7 oMA
  have cAMA' : G.Col A M A' := col_swap h3 h4 h6 h7 cMAA'
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have pA'MN : G.Per A' M N := per_col h1 h2 h3 h4 h5 h6 h7 pM hAM cMAA'
  have osMN' : G.OS M N D A' := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osMN) cMNM oMA
  have sum : G.CongA M A' D N D A' :=
    sacc_summit h1 h2 h3 h4 h5 h6 h7 h8 ⟨pA'MN, pN, cong_symm h1 h2 eA', osMN'⟩
  -- the summit angle at a' is obtuse
  have pDAA' : G.Per D A A' :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pA) (Ne.symm hAM) cAMA')
  have nDAA' : ¬ G.Col D A A' := fun k =>
    nAMD (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hA'A) (Or.inr (Or.inl (bet_trivial h3 h4 A' A)))
      (col_rot cMAA') (col_rot k))
  have nA'DM : ¬ G.Col A' D M := fun k =>
    nAMD (col3 h1 h2 h3 h4 h5 h6 h7 h8 hA'M (col_rot (col_rot cMAA'))
      (Or.inl (bet_trivial h3 h4 A' M)) (swap23 k))
  have nA'MD : ¬ G.Col A' M D := fun k => nA'DM (swap23 k)
  have hDA' : D ≠ A' := by intro e; rw [e] at nAMD; exact nAMD cAMA'
  have ext : G.LtA D A A' D A' M := exterior_angle h1 h2 h3 h4 h5 h6 h7 h8 nDAA' (bs bA') (Ne.symm hA'M)
  have l1 : G.LtA D A A' M A' D :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nA'DM ext
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hDA' (Ne.symm hA'M))
  have l2 : G.LtA D A A' N D A' := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nA'MD l1 sum
  -- a' lies inside the angle nda
  have nDAN : ¬ G.Col D A N := fun k => nADN (col_swap h3 h4 h6 h7 k)
  have osDA : G.OS D A A' N := by
    have o1 : G.OS D A M N :=
      os_sub h1 h2 h3 h4 h5 h6 h7 h8 hDA (Or.inl (bet_trivial h3 h4 D A))
        (Or.inr (Or.inl (bet_trivial h3 h4 A D))) (Ne.symm hDA) osAD
    exact os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm o1) (Or.inl (bet_trivial h3 h4 D A))
      ⟨Ne.symm hAM, hA'A, Or.inr (bs bA')⟩)
  have nDNA' : ¬ G.Col D N A' := fun k => noMeet2 A' k cAMA'
  have nDNA : ¬ G.Col D N A := fun k => noMeet2 A k cAMA
  have inA' : G.InAngle A' N D A := by
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nDAA' nDAN osDA with o | i | i
    · exact (nDNA' (swap23 (col_of_out h3 h4 h6 h7 o))).elim
    · exact inangle_symm h3 h4 h6 h7 i
    · exfalso
      obtain ⟨-, -, -, X, bX, hX⟩ := i
      have cX : G.Col A M X := col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hAM cAMA cAMA' bX
      rcases hX with e | o
      · rw [e] at cX; exact nAMD cX
      · exact noMeet2 X (swap23 (col_of_out h3 h4 h6 h7 o)) cX
  have noA' : ¬ G.Out D A' A := fun o => nDAA' (swap23 (col_of_out h3 h4 h6 h7 o))
  have l3 : G.LtA D A A' N D A :=
    lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nDNA' nDNA l2 (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inA' noA')
  exact ⟨D, A, A', pDAA', hDA, hA'A,
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDNA l3
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDN) (Ne.symm hDA))⟩

/-- **The summit of a Saccheri quadrilateral is never shorter than its base** (Saccheri–Legendre,
side form): ab ≤ dc.  If dc < ab, the halves give nd < ma in the Lambert quadrilateral amnd (m,
n the midpoints, `sacc_mid`), so the summit angle at d would be obtuse (`lambert_obtuse`) —
against `sacc_not_obtuse`.  Footprint: A1–A9 and A11. -/
theorem sacc_summit_ge (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B C D : P}
    (s : G.Saccheri A B C D) : G.Le A B D C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨hAB, hDA, -, hCD, nABC, nABD⟩ := sacc_ne h1 h2 h3 h4 h5 h6 h7 s
  obtain ⟨Mm, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  obtain ⟨Nn, mN⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 D C
  obtain ⟨pM, pN⟩ := sacc_mid h1 h2 h3 h4 h5 h6 h7 h8 s mM mN
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 A B D C with le | le
  · exact le
  by_cases e : G.Cong D C A B
  · exact ⟨C, bet_trivial h3 h4 D C, cong_symm h1 h2 e⟩
  exfalso
  -- doubling: ma ≤ nd would give ab ≤ dc
  have dbl : G.Le Mm A Nn D → G.Le A B D C := fun l =>
    le_add h1 h2 h3 h4 h5 h6 h7 h8 mM.1 mN.1
      (le_cong h1 h2 h3 h4 h5 h6 h7 h8 l (cong_right_comm h1 h2 (cong_refl h1 h2 Mm A))
        (cong_right_comm h1 h2 (cong_refl h1 h2 Nn D)))
      (le_cong h1 h2 h3 h4 h5 h6 h7 h8 l (cong_left_comm h1 h2 mM.2) (cong_left_comm h1 h2 mN.2))
  have notle : ¬ G.Le Mm A Nn D := fun l => e (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 le (dbl l))
  have lt2 : G.Lt Nn D Mm A := by
    rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 Nn D Mm A with l | l
    · exact ⟨l, fun e' => notle ⟨D, bet_trivial h3 h4 Nn D, cong_symm h1 h2 e'⟩⟩
    · exact (notle l).elim
  have hAMm : A ≠ Mm := by intro e'; rw [← e'] at mM; exact hAB (eq_of_cong_null h1 h2 h3 mM.2)
  have hNnD : Nn ≠ D := by intro e'; rw [e'] at mN; exact hCD (eq_of_cong_null h1 h2 h3 mN.2).symm
  have pA' : G.Per D A Mm :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 s.1)
      (Ne.symm hAB) (Or.inr (Or.inl (bs mM.1))))
  -- n is on d's side of ab
  have osDC : G.OS A B D C := os_symm s.2.2.2
  have nNn : ¬ G.Col A B Nn := fun k => l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nABD, nABC, Nn, k, mN.1⟩ osDC
  have osDN : G.OS A B D Nn := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nABD nNn with ⟨-, -, T, cT, bT⟩ | os
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨nABD, nABC, T, cT, bet_exch3 h1 h2 h3 h4 h5 h6 h7 bT mN.1⟩ osDC).elim
    · exact os
  have osAMm : G.OS A Mm D Nn :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 hAMm (Or.inr (Or.inl (bet_trivial h3 h4 Mm A))) (Or.inl mM.1)
      hAB osDN
  obtain ⟨X, Y, Z, p, hx, hz, l⟩ := lambert_obtuse h1 h2 h3 h4 h5 h6 h7 h8 h9 pA' pM pN hAMm osAMm lt2
  -- the summit angle adn is adc
  have oDN : G.Out D Nn C := ⟨hNnD, hCD, Or.inl mN.1⟩
  have nDANn : ¬ G.Col D A Nn := fun k => by
    -- then c is on the line ad, perpendicular to ab at a and at b
    have cDAC : G.Col D A C :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hNnD) (Or.inr (Or.inl (bet_trivial h3 h4 Nn D)))
        (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (col_of_out h3 h4 h6 h7 oDN)
    have pCAB : G.Per C A B := per_col h1 h2 h3 h4 h5 h6 h7 s.1 hDA (col_swap h3 h4 h6 h7 cDAC)
    exact hAB (per_per_eq h1 h2 h3 h4 h5 h6 h7 pCAB (per_symm h1 h2 h3 h4 h5 h6 h7 s.2.1))
  have c : G.CongA A D Nn A D C :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hDA.symm hNnD)
      (out_refl h3 h4 hDA.symm) (out_refl h3 h4 hNnD) (out_refl h3 h4 hDA.symm) (out_symm oDN)
  exact sacc_not_obtuse h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 s
    ⟨X, Y, Z, p, hx, hz, lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDANn l c⟩

/-- **Doubling the distance from a line** (convexity of the distance, Saccheri–Legendre): let p be
the midpoint of y p₂ with y on the line yz, and q, q₂ the feet of p, p₂ (q ≠ y).  With q' the
mirror image of q in p, qq' ≤ q₂p₂ — p₂ is at least twice as far from the line as p.  The point
reflection in p takes the right angle yqp to p₂q'p, so q q₂ p₂ q' has right angles at q, q₂ and
q'; reflected in the line it gives a Saccheri quadrilateral on q'q'* with summit p₂p₂*, and
the summit is not shorter than the base (`sacc_summit_ge`).  Footprint: A1–A9 and A11. -/
theorem dist_double (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {Y Z Pp P2 Q Q2 : P}
    (nP : ¬ G.Col Y Z Pp) (cQ : G.Col Y Z Q) (pQ : ∀ U, G.Col Y Z U → G.Per U Q Pp)
    (cQ2 : G.Col Y Z Q2) (pQ2 : ∀ U, G.Col Y Z U → G.Per U Q2 P2) (mP : G.Midpoint Pp Y P2)
    (hQY : Q ≠ Y) : ∃ Q', G.Midpoint Pp Q Q' ∧ G.Le Q Q' Q2 P2 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hYZ : Y ≠ Z := ne_of_not_col h3 h4 h6 h7 nP
  have cY : G.Col Y Z Y := Or.inr (Or.inl (bet_trivial h3 h4 Z Y))
  have hPQ : Pp ≠ Q := by intro e; rw [e] at nP; exact nP cQ
  have nP2 : ¬ G.Col Y Z P2 := fun k =>
    nP (col_of_bet_line h1 h2 h3 h4 h5 h6 h7 h8 hYZ cY k mP.1)
  have hP2Q2 : P2 ≠ Q2 := by intro e; rw [e] at nP2; exact nP2 cQ2
  -- a mirror image across the line, through a foot
  have reflFoot : ∀ {F X Xs : P}, G.Col Y Z F → (∀ U, G.Col Y Z U → G.Per U F X) →
      G.Midpoint F X Xs → G.ReflectL Y Z X Xs := fun {F X Xs} cF pF mF =>
    ⟨F, cF, mF, fun W hW => by
      obtain ⟨C', mC', eC'⟩ := pF W hW
      have := reflect_unique h1 h2 h3 h5 mF mC'
      rw [this]; exact eC'⟩
  -- q' and the right angle at q'
  obtain ⟨Q', mQ'⟩ := reflect_exists h1 h2 h4 Pp Q
  have hQQ' : Q ≠ Q' := by intro e; rw [← e] at mQ'; exact hPQ (h6 Q Pp mQ'.1).symm
  have hPQ' : Pp ≠ Q' := by
    intro e; rw [← e] at mQ'; exact hPQ (h3 Q Pp Pp mQ'.2).symm
  have pYQP : G.Per Y Q Pp := pQ Y cY
  have c3 : G.Cong3 Y Q Pp P2 Q' Pp :=
    ⟨l7_13 h1 h2 h3 h4 h5 h6 h7 mP mQ', cong_right_comm h1 h2 mP.2, cong_right_comm h1 h2 mQ'.2⟩
  have pP2Q'P : G.Per P2 Q' Pp := per_cong3 h1 h2 h3 h4 h5 pYQP c3
  have pP2Q'Q : G.Per P2 Q' Q :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pP2Q'P)
      hPQ' (Or.inl (bs mQ'.1)))
  -- q' is on the perpendicular at q
  have pQ' : ∀ U, G.Col Y Z U → G.Per U Q Q' := fun U hU =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pQ U hU))
      hPQ (Or.inl mQ'.1))
  -- the feet differ
  have hQ2Q : Q2 ≠ Q := by
    intro e
    have p2 : G.Per Y Q P2 := by rw [← e]; exact pQ2 Y cY
    have k : G.Col Pp P2 Q :=
      per_per_col h1 h2 h3 h5 h6 h9 (per_symm h1 h2 h3 h4 h5 h6 h7 pYQP)
        (per_symm h1 h2 h3 h4 h5 h6 h7 p2) hQY
    have hPP2 : Pp ≠ P2 := by
      intro e'; rw [← e'] at mP; exact nP (by rw [← h3 Y Pp Pp mP.2]; exact cY)
    have cYQP : G.Col Y Q Pp :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 hPP2 (Or.inr (Or.inr mP.1)) k (Or.inr (Or.inl (bet_trivial h3 h4 P2 Pp)))
    exact nP (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQY) (Or.inr (Or.inl (bet_trivial h3 h4 Q Y)))
      (swap23 cQ) cYQP)
  -- the mirror images q'* and p₂* in the line
  obtain ⟨Q's, mQ's⟩ := reflect_exists h1 h2 h4 Q Q'
  obtain ⟨P2s, mP2s⟩ := reflect_exists h1 h2 h4 Q2 P2
  have rQ' : G.ReflectL Y Z Q' Q's := reflFoot cQ pQ' mQ's
  have rP2 : G.ReflectL Y Z P2 P2s := reflFoot cQ2 pQ2 mP2s
  have rQ's : G.ReflectL Y Z Q's Q' := reflectL_symm h1 h2 h3 h4 h6 h7 rQ'
  have hQ'Q's : Q' ≠ Q's := by intro e; rw [← e] at mQ's; exact hQQ' (h6 Q' Q mQ's.1).symm
  have hP2P2s : P2 ≠ P2s := by intro e; rw [← e] at mP2s; exact hP2Q2 (h6 P2 Q2 mP2s.1)
  -- the Saccheri quadrilateral q' q'* p₂* p₂
  have s1 : G.Per P2 Q' Q's :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pP2Q'Q)
      hQQ' (Or.inl mQ's.1))
  have s2 : G.Per Q' Q's P2s :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (reflectL_per h1 h2 h3 h4 h5 h6 h7 h8 hYZ rP2 rQ' rQ's s1)
  have s3 : G.Cong Q' P2 Q's P2s := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hYZ rQ' rP2
  -- the perpendiculars at q and at q₂ never meet
  have noMeet : ∀ T, G.Col Q' Q's T → G.Col P2 P2s T → False := fun T k1 k2 => by
    have cQQ'T : G.Col Q Q' T :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 hQ'Q's (Or.inr (Or.inl (bs mQ's.1)))
        (Or.inr (Or.inl (bet_trivial h3 h4 Q's Q'))) k1
    have cQ2P2T : G.Col Q2 P2 T :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 hP2P2s (Or.inr (Or.inl (bs mP2s.1)))
        (Or.inr (Or.inl (bet_trivial h3 h4 P2s P2))) k2
    have pa : G.Per T Q Q2 :=
      per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pQ' Q2 cQ2)) hQQ'.symm cQQ'T
    have pb : G.Per T Q2 Q :=
      per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pQ2 Q cQ)) hP2Q2 cQ2P2T
    exact hQ2Q (per_per_eq h1 h2 h3 h4 h5 h6 h7 pa pb).symm
  have nP2' : ¬ G.Col Q' Q's P2 := fun k => noMeet P2 k (Or.inr (Or.inl (bet_trivial h3 h4 P2s P2)))
  have nP2s' : ¬ G.Col Q' Q's P2s := fun k => noMeet P2s k (Or.inl (bet_trivial h3 h4 P2 P2s))
  have s4 : G.OS Q' Q's P2s P2 := by
    rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nP2s' nP2' with ⟨-, -, T, cT, bT⟩ | os
    · exact (noMeet T cT (Or.inr (Or.inl bT))).elim
    · exact os
  have ge : G.Le Q' Q's P2 P2s := sacc_summit_ge h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 ⟨s1, s2, s3, s4⟩
  -- halve
  refine ⟨Q', mQ', ?_⟩
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 Q Q' Q2 P2 with l | l
  · exact l
  by_cases e : G.Cong Q2 P2 Q Q'
  · exact ⟨P2, bet_trivial h3 h4 Q2 P2, cong_symm h1 h2 e⟩
  have lt := lt_double h1 h2 h3 h4 h5 h6 h7 h8 mQ's mP2s hP2P2s ⟨l, e⟩
  exact (lt.2 (cong_symm h1 h2 (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 ge lt.1))).elim

/-- An acute angle stays acute when its arm is replaced by another point of the ray.
Footprint: A1–A8. -/
theorem acute_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {X Y Z X' : P} (ac : G.Acute X Y Z) (o : G.Out Y X' X)
    (hZY : Z ≠ Y) : G.Acute X' Y Z := by
  obtain ⟨A, B, C, p, hA, hC, l⟩ := ac
  exact ⟨A, B, C, p, hA, hC, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
    (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 o.2.1 hZY) o
      (out_refl h3 h4 hZY) (out_refl h3 h4 o.2.1) (out_refl h3 h4 hZY)) l⟩

/-- **Feet along an acute ray**: if xyz is acute, every point p of the ray yx is off the line yz,
and its foot q lies on the ray yz.  Footprint: A1–A9. -/
theorem ray_foot (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {X Y Z Pp : P} (nX : ¬ G.Col Y Z X)
    (ac : G.Acute X Y Z) (o : G.Out Y Pp X) :
    ∃ Q, G.Out Y Q Z ∧ G.Col Y Z Q ∧ (∀ U, G.Col Y Z U → G.Per U Q Pp) ∧ ¬ G.Col Y Z Pp := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hYZ : Y ≠ Z := ne_of_not_col h3 h4 h6 h7 nX
  have nP : ¬ G.Col Y Z Pp := fun k =>
    nX (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm o.1) (Or.inr (Or.inl (bet_trivial h3 h4 Pp Y)))
      (swap23 k) (col_of_out h3 h4 h6 h7 o))
  obtain ⟨Q, oQ, pQ⟩ := acute_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nP (col_rot k))
    (acute_out h1 h2 h3 h4 h5 h6 h7 h8 ac o (Ne.symm hYZ))
  have cQ : G.Col Y Z Q := swap23 (col_of_out h3 h4 h6 h7 oQ)
  refine ⟨Q, oQ, cQ, fun U hU => ?_, nP⟩
  exact per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pQ) (Ne.symm oQ.1)
    (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYZ cQ (Or.inr (Or.inl (bet_trivial h3 h4 Z Y))) hU)

/-- **Aristotle's axiom** (for an acute angle): the arm yx of an acute angle xyz rises above every
height — there is p on the ray yx whose foot q on yz is at least s₁s₂ away.  The first point x
is at height q₀x; doubling the distance along the ray (`dist_double`) at least doubles the
height, so every multiple of q₀x is reached, and Archimedes (`archimedes_le`) gives a multiple
past s₁s₂.  Footprint: A1–A9 and A11. -/
theorem ray_high (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {X Y Z S1 S2 : P}
    (nX : ¬ G.Col Y Z X) (ac : G.Acute X Y Z) :
    ∃ Pp Q, G.Out Y Pp X ∧ G.Col Y Z Q ∧ (∀ U, G.Col Y Z U → G.Per U Q Pp) ∧
      G.Le S1 S2 Q Pp := by
  have hXY : X ≠ Y := by intro e; rw [e] at nX; exact nX (Or.inr (Or.inl (bet_trivial h3 h4 Z Y)))
  obtain ⟨Q0, oQ0, cQ0, pQ0, -⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nX ac (out_refl h3 h4 hXY)
  have hQ0X : Q0 ≠ X := by intro e; rw [e] at cQ0; exact nX cQ0
  have key : ∀ E, G.Grad Q0 X E → ∃ Pp Q, G.Out Y Pp X ∧ G.Out Y Q Z ∧ G.Col Y Z Q ∧
      (∀ U, G.Col Y Z U → G.Per U Q Pp) ∧ G.Le Q0 E Q Pp ∧ G.Le Q0 X Q Pp := by
    intro E g
    induction g with
    | base => exact ⟨X, Q0, out_refl h3 h4 hXY, oQ0, cQ0, pQ0, le_refl h1 h2 h3 h4 Q0 X,
        le_refl h1 h2 h3 h4 Q0 X⟩
    | @step C C' g hb he ih =>
      obtain ⟨Pp, Q, oP, oQ, cQ, pQ, l1, l2⟩ := ih
      obtain ⟨P2, mP⟩ := reflect_exists h1 h2 h4 Pp Y
      have hP2Y : P2 ≠ Y := by
        intro e; rw [e] at mP; exact oP.1 (h6 Y Pp mP.1).symm
      have oP2 : G.Out Y P2 X :=
        out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hP2Y, oP.1, Or.inr mP.1⟩ oP
      obtain ⟨-, -, -, -, nP⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nX ac oP
      obtain ⟨Q2, oQ2, cQ2, pQ2, -⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nX ac oP2
      obtain ⟨Q', mQ', le2⟩ :=
        dist_double h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nP cQ pQ cQ2 pQ2 mP oQ.1
      have l3 : G.Le Q0 C' Q Q' :=
        le_add h1 h2 h3 h4 h5 h6 h7 h8 hb mQ'.1 l1 (le_cong h1 h2 h3 h4 h5 h6 h7 h8 l2 he mQ'.2)
      exact ⟨P2, Q2, oP2, oQ2, cQ2, pQ2, le_trans h1 h2 h3 h4 h5 h6 h7 h8 l3 le2,
        le_trans h1 h2 h3 h4 h5 h6 h7 h8 l2
          (le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 mQ'.1) le2)⟩
  obtain ⟨E, g, lE⟩ := archimedes_le h1 h2 h3 h4 h5 h6 h7 h8 h11 (C := S1) (D := S2) hQ0X
  obtain ⟨Pp, Q, oP, -, cQ, pQ, l, -⟩ := key E g
  exact ⟨Pp, Q, oP, cQ, pQ, le_trans h1 h2 h3 h4 h5 h6 h7 h8 lE l⟩

/-- The foot of a point on a line is unique.  Footprint: A1–A7. -/
theorem foot_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) {Y Z V Q1 Q2 : P} (c1 : G.Col Y Z Q1) (p1 : ∀ U, G.Col Y Z U → G.Per U Q1 V)
    (c2 : G.Col Y Z Q2) (p2 : ∀ U, G.Col Y Z U → G.Per U Q2 V) : Q1 = Q2 :=
  per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (p1 Q2 c2))
    (per_symm h1 h2 h3 h4 h5 h6 h7 (p2 Q1 c1))

/-- **The distance to a line changes by at most the distance moved**: with q_v, q_f the feet of v
and f, and t beyond f on vf with ft ≡ f q_f, q_v v ≤ vt (= vf + f q_f).  The perpendicular is
the shortest way (`per_le`), then the triangle inequality.  Footprint: A1–A9. -/
theorem dist_lip (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {Y Z V F QV QF T : P}
    (pV : ∀ U, G.Col Y Z U → G.Per U QV V) (cQF : G.Col Y Z QF) (bT : G.Bet V F T)
    (eT : G.Cong F T F QF) : G.Le QV V V T :=
  le_cong h1 h2 h3 h4 h5 h6 h7 h8
    (le_trans h1 h2 h3 h4 h5 h6 h7 h8 (per_le h1 h2 h3 h4 h5 h6 h7 h8 h9 (per_symm h1 h2 h3 h4 h5 h6 h7 (pV QF cQF)))
      (tri_ineq h1 h2 h3 h4 h5 h6 h7 h8 h9 bT eT))
    (cong_right_comm h1 h2 (cong_refl h1 h2 V QV)) (cong_refl h1 h2 V T)

/-- A point m between a and b with ab ≤ am is b.  Footprint: A1–A8. -/
theorem le_bet_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B Mm : P} (b : G.Bet A Mm B) (l : G.Le A B A Mm) : Mm = B :=
  between_cong h1 h2 h3 h4 h5 h6 h7 b (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 b) l)

/-- **A point of the ray at a given height**: on the arm yx of an acute angle xyz there is a point
p exactly s₁s₂ away from the line yz.  Some point p_f of the ray is at least that high
(`ray_high`); on the segment y p_f, Dedekind's axiom cuts the points up to which everything is
lower than s₁s₂ from the rest, at f.  Lower than s₁s₂ at f is impossible — the distance moves by
at most the distance moved (`dist_lip`), so points a little beyond f are still lower; higher
is impossible for the same reason, from points a little before f.  Footprint: A1–A9 and A11. -/
theorem ray_at_height (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {X Y Z S1 S2 : P}
    (nX : ¬ G.Col Y Z X) (ac : G.Acute X Y Z) (hS : S1 ≠ S2) :
    ∃ Pp Q, G.Out Y Pp X ∧ G.Col Y Z Q ∧ (∀ U, G.Col Y Z U → G.Per U Q Pp) ∧
      G.Cong Q Pp S1 S2 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨Pf, Qf, oPf, cQf, pQf, lf⟩ :=
    ray_high h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (S1 := S1) (S2 := S2) nX ac
  have cY : G.Col Y Z Y := Or.inr (Or.inl (bet_trivial h3 h4 Z Y))
  have pY : ∀ U, G.Col Y Z U → G.Per U Y Y := fun U _ => per_trivial h1 h2 h3 h4 U Y
  -- every point of the segment y p_f has a foot
  have outOf : ∀ {V : P}, G.Bet Y V Pf → V ≠ Y → G.Out Y V X := fun {V} b hV =>
    out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hV, oPf.1, Or.inl b⟩ oPf
  have footOf : ∀ V, G.Bet Y V Pf →
      ∃ Q, G.Col Y Z Q ∧ ∀ U, G.Col Y Z U → G.Per U Q V := fun V b => by
    by_cases hV : V = Y
    · rw [hV]; exact ⟨Y, cY, pY⟩
    · obtain ⟨Q, -, cQ, pQ, -⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nX ac (outOf b hV)
      exact ⟨Q, cQ, pQ⟩
  -- "lower than s₁s₂"
  let Low : P → Prop := fun V => ∃ Q, G.Col Y Z Q ∧ (∀ U, G.Col Y Z U → G.Per U Q V) ∧
    G.Lt Q V S1 S2
  have lowY : Low Y := ⟨Y, cY, pY, le_zero h3 h4 h6 h7 Y S1 S2,
    fun e => hS (eq_of_cong_null h1 h2 h3 e)⟩
  have notLowPf : ¬ Low Pf := fun ⟨Q, cQ, pQ, lt⟩ => by
    rw [foot_eq h1 h2 h3 h4 h5 h6 h7 cQ pQ cQf pQf] at lt
    exact lt.2 (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 lt.1 lf)
  -- the Dedekind cut
  let Xs : Set P := {U | G.Bet Y U Pf ∧ ∀ V, G.Bet Y V U → Low V}
  let Ys : Set P := {U | G.Bet Y U Pf ∧ ¬ ∀ V, G.Bet Y V U → Low V}
  have order : ∀ x ∈ Xs, ∀ y ∈ Ys, G.Bet Y x y := by
    intro x hx y hy
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hx.1 hy.1 with b | b
    · exact b
    · exact (hy.2 (fun V hV => hx.2 V (bet_exch3 h1 h2 h3 h4 h5 h6 h7 hV b))).elim
  obtain ⟨F, hF⟩ := h11 Xs Ys ⟨Y, order⟩
  have YX : Y ∈ Xs := ⟨bet_trivial_left h3 h4 h6 h7 Y Pf, fun V hV => by
    rw [← h6 Y V hV]; exact lowY⟩
  have PfY : Pf ∈ Ys := ⟨bet_trivial h3 h4 Y Pf, fun h => notLowPf (h Pf (bet_trivial h3 h4 Y Pf))⟩
  have bYF : G.Bet Y F Pf := hF Y YX Pf PfY
  have beforeLow : ∀ V, G.Bet Y V F → V ≠ F → Low V := fun V bV hVF => by
    have bVPf : G.Bet Y V Pf := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bV bYF
    by_cases hX : V ∈ Xs
    · exact hX.2 V (bet_trivial h3 h4 Y V)
    · have hY' : V ∈ Ys := ⟨bVPf, fun h => hX ⟨bVPf, h⟩⟩
      exact (hVF (bet_antisymm h6 h7 (bs (hF Y YX V hY')) (bs bV))).elim
  obtain ⟨QF, cQF, pQF⟩ := footOf F bYF
  by_cases e : G.Cong QF F S1 S2
  · have hFY : F ≠ Y := by
      intro hFY; rw [hFY] at pQF e
      rw [foot_eq h1 h2 h3 h4 h5 h6 h7 cQF pQF cY pY] at e
      exact hS (eq_of_cong_null h1 h2 h3 e)
    exact ⟨F, QF, outOf bYF hFY, cQF, pQF, e⟩
  exfalso
  rcases le_cases h1 h2 h3 h4 h5 h6 h7 h8 QF F S1 S2 with l | l
  · -- f lower than s₁s₂: points a little beyond f are lower too
    have lowF : Low F := ⟨QF, cQF, pQF, l, e⟩
    have hFPf : F ≠ Pf := by intro h; rw [h] at lowF; exact notLowPf lowF
    obtain ⟨y, bY, eY⟩ := l
    have hyS2 : y ≠ S2 := by intro h; rw [h] at eY; exact e eY
    obtain ⟨m, mm⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 y S2
    have hym : y ≠ m := by intro h; rw [← h] at mm; exact hyS2 (eq_of_cong_null h1 h2 h3 mm.2)
    have hmS2 : m ≠ S2 := by intro h; rw [h] at mm; exact hyS2 (h3 y S2 S2 mm.2)
    obtain ⟨G0, oG0, eG0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFPf) hym
    obtain ⟨G1, bFG, hGF, lG⟩ : ∃ G1, G.Bet F G1 Pf ∧ G1 ≠ F ∧ G.Le F G1 y m := by
      rcases oG0.2.2 with b | b
      · exact ⟨G0, b, oG0.1, ⟨m, bet_trivial h3 h4 y m, eG0⟩⟩
      · exact ⟨Pf, bet_trivial h3 h4 F Pf, Ne.symm hFPf,
          le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 b) ⟨m, bet_trivial h3 h4 y m, eG0⟩⟩
    have bYGPf : G.Bet Y G1 Pf := bet_exch2 h1 h2 h3 h4 h5 h6 h7 bYF bFG
    have bYFG : G.Bet Y F G1 := bet_inner_trans h3 h4 h6 h7 bYF bFG
    have bS1m : G.Bet S1 m S2 := bet_exch2 h1 h2 h3 h4 h5 h6 h7 bY mm.1
    have bmyS1 : G.Bet m y S1 := bs (bet_inner_trans h3 h4 h6 h7 bY mm.1)
    have GX : G1 ∈ Xs := ⟨bYGPf, fun V bV => by
      rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 bV bYFG with b | b
      · by_cases hVF : V = F
        · rw [hVF]; exact lowF
        · exact beforeLow V b hVF
      · have bFVG : G.Bet F V G1 := bs (bet_inner_trans h3 h4 h6 h7 (bs bV) (bs b))
        obtain ⟨QV, cQV, pQV⟩ := footOf V (bet_exch3 h1 h2 h3 h4 h5 h6 h7 bV bYGPf)
        obtain ⟨T, bT, eT⟩ := h4 V F F QF
        have lip := dist_lip h1 h2 h3 h4 h5 h6 h7 h8 h9 pQV cQF bT eT
        have lVF : G.Le V F m y :=
          le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 bFVG) lG)
            (cong_right_comm h1 h2 (cong_refl h1 h2 F V)) (cong_right_comm h1 h2 (cong_refl h1 h2 y m))
        have lFT : G.Le F T y S1 :=
          ⟨S1, bet_trivial h3 h4 y S1, cong_trans h1 h2 eT (cong_comm h1 h2 eY)⟩
        have sum : G.Le V T m S1 := le_add h1 h2 h3 h4 h5 h6 h7 h8 bT bmyS1 lVF lFT
        have lV : G.Le QV V S1 m :=
          le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 lip sum)
            (cong_refl h1 h2 QV V) (cong_right_comm h1 h2 (cong_refl h1 h2 m S1))
        refine ⟨QV, cQV, pQV, le_trans h1 h2 h3 h4 h5 h6 h7 h8 lV (le_of_bet h1 h2 bS1m), fun c => ?_⟩
        have l2 : G.Le S1 S2 S1 m :=
          le_cong h1 h2 h3 h4 h5 h6 h7 h8 lV c (cong_refl h1 h2 S1 m)
        exact hmS2 (le_bet_eq h1 h2 h3 h4 h5 h6 h7 h8 bS1m l2)⟩
    exact hGF (bet_antisymm h6 h7 (hF G1 GX Pf PfY) bFG)
  · -- f higher than s₁s₂: points a little before f are higher too
    obtain ⟨y, bY, eY⟩ := l
    have hyF : y ≠ F := by intro h; rw [h] at eY; exact e (cong_symm h1 h2 eY)
    have hFY : F ≠ Y := by
      intro hFY; rw [hFY] at pQF bY hyF
      rw [foot_eq h1 h2 h3 h4 h5 h6 h7 cQF pQF cY pY] at bY
      exact hyF (h6 Y y bY).symm
    obtain ⟨m, mm⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 y F
    have hmF : m ≠ F := by intro h; rw [h] at mm; exact hyF (h3 y F F mm.2)
    obtain ⟨V0, oV0, eV0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hFY) hmF
    obtain ⟨V, bYVF, hVF, lV, lowV⟩ : ∃ V, G.Bet Y V F ∧ V ≠ F ∧ G.Le F V m F ∧ Low V := by
      rcases oV0.2.2 with b | b
      · exact ⟨V0, bs b, oV0.1, ⟨F, bet_trivial h3 h4 m F, eV0⟩, beforeLow V0 (bs b) oV0.1⟩
      · exact ⟨Y, bet_trivial_left h3 h4 h6 h7 Y F, Ne.symm hFY,
          le_trans h1 h2 h3 h4 h5 h6 h7 h8 (le_of_bet h1 h2 b) ⟨F, bet_trivial h3 h4 m F, eV0⟩, lowY⟩
    obtain ⟨QV, cQV, pQV, ltV⟩ := lowV
    obtain ⟨T, bT, eT⟩ := h4 F V V QV
    have lip := dist_lip h1 h2 h3 h4 h5 h6 h7 h8 h9 pQF cQV bT eT
    have bQFm : G.Bet QF m F := bet_exch2 h1 h2 h3 h4 h5 h6 h7 bY mm.1
    have bmyQF : G.Bet m y QF := bs (bet_inner_trans h3 h4 h6 h7 bY mm.1)
    have lFV : G.Le F V m y :=
      le_cong h1 h2 h3 h4 h5 h6 h7 h8 lV (cong_refl h1 h2 F V)
        (cong_right_comm h1 h2 (cong_symm h1 h2 mm.2))
    have lVT : G.Le V T y QF :=
      le_cong h1 h2 h3 h4 h5 h6 h7 h8 ltV.1 (cong_left_comm h1 h2 (cong_symm h1 h2 eT))
        (cong_right_comm h1 h2 eY)
    have sum : G.Le F T m QF := le_add h1 h2 h3 h4 h5 h6 h7 h8 bT bmyQF lFV lVT
    have l2 : G.Le QF F QF m :=
      le_cong h1 h2 h3 h4 h5 h6 h7 h8 (le_trans h1 h2 h3 h4 h5 h6 h7 h8 lip sum)
        (cong_refl h1 h2 QF F) (cong_right_comm h1 h2 (cong_refl h1 h2 m QF))
    exact hmF (le_bet_eq h1 h2 h3 h4 h5 h6 h7 h8 bQFm l2)

/-- No angle is smaller than a null angle.  Footprint: A1–A8. -/
theorem lta_not_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (l : G.LtA A B C D E F) : ¬ G.Out E D F := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  intro o
  obtain ⟨Pp, ⟨-, -, -, Y0, bY, hY⟩, noP, -⟩ := l
  rcases hY with e | oY
  · rw [e] at bY; exact not_bet_of_out h3 h4 h6 h7 o bY
  · apply noP
    have oYF : G.Out E Y0 F := by
      by_cases hDF : D = F
      · rw [hDF] at bY; rw [← h6 F Y0 bY]; exact out_refl h3 h4 o.2.1
      · have k : G.Col Y0 E F :=
          col3 h1 h2 h3 h4 h5 h6 h7 h8 hDF (Or.inr (Or.inl (bs bY))) (col_rot (col_of_out h3 h4 h6 h7 o))
            (Or.inl (bet_trivial h3 h4 D F))
        rcases bet_or_out h3 h4 h6 h7 oY.1 o.2.1 k with b | o'
        · exact (not_bet_of_out h3 h4 h6 h7 o (bet_exch2 h1 h2 h3 h4 h5 h6 h7 bY b)).elim
        · exact o'
    exact out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oY) oYF

/-- **A right triangle with a given leg and a given opposite angle**: for an acute angle xyz and
a segment hb, and a line through h perpendicular to hb (k on it), there is c on the ray hk with
bch ≡ xyz.  On the ray yx take p exactly hb away from yz (`ray_at_height`), with foot q; cut
hc ≡ yq: the right triangles pqy and bhc are congruent.  Footprint: A1–A9 and A11. -/
theorem right_tri (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {X Y Z B H K : P}
    (nX : ¬ G.Col Y Z X) (ac : G.Acute X Y Z) (hBH : B ≠ H) (pK : G.Per B H K) (hKH : K ≠ H) :
    ∃ C, G.Out H C K ∧ G.CongA B C H X Y Z := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have cY : G.Col Y Z Y := Or.inr (Or.inl (bet_trivial h3 h4 Z Y))
  obtain ⟨Pp, Q, oP, cQ, pQ, eQ⟩ := ray_at_height h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nX ac (Ne.symm hBH)
  obtain ⟨Q', oQ', cQ', pQ', -⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nX ac oP
  rw [foot_eq h1 h2 h3 h4 h5 h6 h7 cQ pQ cQ' pQ'] at eQ
  obtain ⟨C, oC, eC⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hKH (Ne.symm oQ'.1)
  have pBHC : G.Per B H C :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pK) hKH
      (swap23 (col_of_out h3 h4 h6 h7 oC)))
  have hCB : C ≠ B := by
    intro e; rw [e] at oC
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pK (col_swap h3 h4 h6 h7 (col_of_out h3 h4 h6 h7 oC)) with e' | e'
    · exact hBH e'
    · exact hKH e'
  have pPQY : G.Per Pp Q' Y := per_symm h1 h2 h3 h4 h5 h6 h7 (pQ' Y cY)
  have e1 : G.Cong Pp Q' B H := cong_comm h1 h2 eQ
  have e2 : G.Cong Q' Y H C := cong_left_comm h1 h2 (cong_symm h1 h2 eC)
  have eYP : G.Cong Pp Y B C := l10_12 h1 h2 h3 h4 h5 h6 h7 h8 pPQY pBHC e1 e2
  have c : G.CongA Pp Y Q' B C H :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 oP.1) (out_refl h3 h4 oQ'.1)
      (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 (Ne.symm oC.1)) (cong_comm h1 h2 eYP)
      (cong_right_comm h1 h2 (cong_symm h1 h2 eC)) e1
  exact ⟨C, oC, conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) (out_refl h3 h4 (Ne.symm hCB))
    (out_refl h3 h4 (Ne.symm oC.1)) (out_symm oP) (out_symm oQ')⟩

/-- **`AngleCont` for an acute angle**: the foot h of b lies on the ray am (bam is smaller than
the acute angle, so acute); `right_tri` gives c on the ray ha with bch ≡ the angle, and the
exterior-angle theorem (`u_increasing`) puts c strictly between a and d.
Footprint: A1–A9 and A11. -/
theorem anglecont_acute (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A M B D E U V W : P}
    (nB : ¬ G.Col A M B) (oD : G.Out A D M) (bE : G.Bet A D E) (hED : E ≠ D)
    (nU : ¬ G.Col V U W) (ac : G.Acute U V W) (l1 : G.LtA B A M U V W) (l2 : G.LtA U V W B D E) :
    ∃ C, G.Bet A C D ∧ C ≠ A ∧ C ≠ D ∧ G.CongA B C E U V W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hDA : D ≠ A := oD.1
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have onL : ∀ {P1 P2 Y : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → G.Col P1 P2 Y → G.Col A M Y :=
    fun {P1 P2 Y} h c1 c2 k => col3 h1 h2 h3 h4 h5 h6 h7 h8 h
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_M) k
  have offL : ∀ {P1 P2 : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → ¬ G.Col P1 P2 B :=
    fun h c1 c2 k => nB (onL h c1 c2 k)
  have cD : G.Col A M D := swap23 (col_of_out h3 h4 h6 h7 oD)
  have cE : G.Col A M E := onL (Ne.symm hDA) cAM_A cD (Or.inl bE)
  have hBA : B ≠ A := by intro e; rw [e] at nB; exact nB cAM_A
  -- b's foot h lies on the ray am
  obtain ⟨X0, Y0, Z0, p0, hX0, hZ0, l0⟩ := id ac
  have n0 : ¬ G.Col Y0 X0 Z0 := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 p0 (col_swap h3 h4 h6 h7 k) with e | e
    · exact hX0 e
    · exact hZ0 e
  have nBAM : ¬ G.Col A B M := fun k => nB (swap23 k)
  have acA : G.Acute B A M := ⟨X0, Y0, Z0, p0, hX0, hZ0, lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nU n0 l1 l0⟩
  obtain ⟨H, oH, pH⟩ := acute_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nB (col_rot k)) acA
  have hHA : H ≠ A := oH.1
  have cH : G.Col A M H := swap23 (col_of_out h3 h4 h6 h7 oH)
  have hBH : B ≠ H := by intro e; rw [e] at nB; exact nB cH
  obtain ⟨C, oC, c⟩ := right_tri h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (fun k => nU (swap23 k)) ac hBH pH
    (Ne.symm hHA)
  have hCH : C ≠ H := oC.1
  have cC : G.Col A M C := onL hHA cH cAM_A (swap23 (col_of_out h3 h4 h6 h7 oC))
  have cBAH : G.CongA B A H B A M :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBA (Ne.symm hAM))
      (out_refl h3 h4 hBA) oH (out_refl h3 h4 hBA) (out_refl h3 h4 (Ne.symm hAM))
  have hCA : C ≠ A := by
    intro e; rw [e] at c
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nU l1 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cBAH) c)
  -- c is between a and h
  have bACH : G.Bet A C H := by
    rcases oC.2.2 with b | b
    · exact bs b
    · exfalso
      have u := u_increasing h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL hCA cC cAM_A (col_rot k)) (bs b) hHA
      have l3 : G.LtA U V W B A M :=
        lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL (Ne.symm hHA) cAM_A cH (swap23 k))
          (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) u) cBAH
      exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nU nBAM l3 l1
  have nDBE : ¬ G.Col D B E := fun k => offL hED.symm cD cE (swap23 k)
  have hBC : B ≠ C := by intro e; rw [e] at nB; exact nB cC
  -- c is not d
  have hCD : C ≠ D := by
    intro e
    have bE' : G.Bet A C E := by rw [e]; exact bE
    have hEC : E ≠ C := by rw [e]; exact hED
    have l2' : G.LtA U V W B C E := by rw [e]; exact l2
    have nCBE : ¬ G.Col C B E := by rw [e]; exact nDBE
    have oCHE : G.Out C E H := by
      rcases l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hCA) bACH bE' with b | b
      · exact ⟨hEC, Ne.symm hCH, Or.inr b⟩
      · exact ⟨hEC, Ne.symm hCH, Or.inl b⟩
    have cCE : G.CongA B C E B C H :=
      conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBC (Ne.symm hCH))
        (out_refl h3 h4 hBC) oCHE (out_refl h3 h4 hBC) (out_refl h3 h4 (Ne.symm hCH))
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nCBE l2'
      (conga_symm h1 h2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cCE c))
  rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hCA, hHA, Or.inl bACH⟩ oH)
    (out_symm oD)).2.2 with bCD | bDC
  · have bACE : G.Bet A C E := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bCD bE
    have hEC : E ≠ C := by
      intro e; rw [e] at bE; exact hCD (bet_antisymm h6 h7 (bs bCD) (bs bE)).symm
    have oCHE : G.Out C E H := by
      rcases l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hCA) bACH bACE with b | b
      · exact ⟨hEC, Ne.symm hCH, Or.inr b⟩
      · exact ⟨hEC, Ne.symm hCH, Or.inl b⟩
    exact ⟨C, bCD, hCA, hCD, conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBC (Ne.symm hCH))
        (out_refl h3 h4 hBC) oCHE (out_refl h3 h4 hBC) (out_refl h3 h4 (Ne.symm hCH))) c⟩
  · exfalso
    have bDCH : G.Bet D C H := bs (bet_inner_trans h3 h4 h6 h7 (bs bACH) (bs bDC))
    have hHD : H ≠ D := by intro e; rw [e] at bDCH; exact hCD (h6 D C bDCH).symm
    have u := u_increasing h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL (Ne.symm hCD) cD cC (col_rot k)) bDCH (Ne.symm hCH)
    have bADH : G.Bet A D H := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bDC bACH
    have oDHE : G.Out D E H := by
      rcases l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hDA) bADH bE with b | b
      · exact ⟨hED, hHD, Or.inr b⟩
      · exact ⟨hED, hHD, Or.inl b⟩
    have hBD : B ≠ D := by intro e; rw [e] at nB; exact nB cD
    have cBDE : G.CongA B D E B D H :=
      conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBD hHD)
        (out_refl h3 h4 hBD) oDHE (out_refl h3 h4 hBD) (out_refl h3 h4 hHD)
    have l3 : G.LtA B D E U V W :=
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cBDE
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL hCH cC cH (swap23 k)) u c)
    exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nDBE nU l3 l2

/-- **`AngleCont` for a right angle**: the foot h of b itself; it lies strictly between a and d
(bam is acute, and bde, larger than a right angle, puts h behind d by the exterior-angle
theorem).  Footprint: A1–A9. -/
theorem anglecont_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A M B D E U V W : P}
    (nB : ¬ G.Col A M B) (oD : G.Out A D M) (bE : G.Bet A D E) (hED : E ≠ D)
    (nU : ¬ G.Col V U W) (pU : G.Per U V W) (l1 : G.LtA B A M U V W) (l2 : G.LtA U V W B D E) :
    ∃ C, G.Bet A C D ∧ C ≠ A ∧ C ≠ D ∧ G.CongA B C E U V W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hDA : D ≠ A := oD.1
  have hUV : U ≠ V := by intro e; rw [e] at nU; exact nU (Or.inl (bet_trivial_left h3 h4 h6 h7 V W))
  have hWV : W ≠ V := by intro e; rw [e] at nU; exact nU (Or.inr (Or.inl (bet_trivial h3 h4 U V)))
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have onL : ∀ {P1 P2 Y : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → G.Col P1 P2 Y → G.Col A M Y :=
    fun {P1 P2 Y} h c1 c2 k => col3 h1 h2 h3 h4 h5 h6 h7 h8 h
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_M) k
  have offL : ∀ {P1 P2 : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → ¬ G.Col P1 P2 B :=
    fun h c1 c2 k => nB (onL h c1 c2 k)
  have cD : G.Col A M D := swap23 (col_of_out h3 h4 h6 h7 oD)
  have cE : G.Col A M E := onL (Ne.symm hDA) cAM_A cD (Or.inl bE)
  have nDBE : ¬ G.Col D B E := fun k => offL hED.symm cD cE (swap23 k)
  obtain ⟨H, oH, pH⟩ := acute_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nB (col_rot k))
    ⟨U, V, W, pU, hUV, hWV, l1⟩
  have hHA : H ≠ A := oH.1
  have cH : G.Col A M H := swap23 (col_of_out h3 h4 h6 h7 oH)
  have hBH : B ≠ H := by intro e; rw [e] at nB; exact nB cH
  -- the right angles at h
  have perH : ∀ Y, G.Col A M Y → G.Per B H Y := fun Y hY =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pH) (Ne.symm hHA)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cH cAM_A hY))
  have rightH : ∀ Y, G.Col A M Y → Y ≠ H → G.CongA B H Y U V W := fun Y hY hYH =>
    l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hBH hYH hUV hWV (perH Y hY) pU
  have hHD : H ≠ D := by
    intro e; rw [e] at rightH
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nDBE l2 (conga_symm h1 h2 (rightH E cE hED))
  rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oH (out_symm oD)).2.2 with bAHD | bADH
  · have hEH : E ≠ H := by
      intro e; rw [e] at bE; exact hHD (bet_antisymm h6 h7 (bs bAHD) (bs bE)).symm
    exact ⟨H, bAHD, hHA, hHD, rightH E cE hEH⟩
  · exfalso
    obtain ⟨W', bW', eW'⟩ := h4 D H D H
    have hW'H : W' ≠ H := by intro e; rw [e] at eW'; exact hHD (h3 D H H (cong_symm h1 h2 eW')).symm
    have bAHW : G.Bet A H W' := bet_outer_trans h1 h2 h3 h4 h5 h6 h7 bADH bW' (Ne.symm hHD)
    have bADW : G.Bet A D W' := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bADH bAHW
    have hW'D : W' ≠ D := by intro e; rw [e] at bW'; exact hHD (h6 D H bW').symm
    have cW : G.Col A M W' := onL (Ne.symm hDA) cAM_A cD (Or.inl bADW)
    have u := u_increasing h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL (Ne.symm hHD) cD cH (col_rot k)) bW' hW'H
    have oDW : G.Out D E W' := by
      rcases l5_2 h1 h2 h3 h4 h5 h6 h7 (Ne.symm hDA) bADW bE with b | b
      · exact ⟨hED, hW'D, Or.inr b⟩
      · exact ⟨hED, hW'D, Or.inl b⟩
    have hBD : B ≠ D := by intro e; rw [e] at nB; exact nB cD
    have cBDE : G.CongA B D E B D W' :=
      conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBD hW'D)
        (out_refl h3 h4 hBD) oDW (out_refl h3 h4 hBD) (out_refl h3 h4 hW'D)
    have l3 : G.LtA B D E U V W :=
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cBDE
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => offL hW'H.symm cH cW (swap23 k)) u
          (rightH W' cW hW'H))
    exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nDBE nU l3 l2

/-- **`AngleCont` is a theorem** (A1–A9 and A11): the angle bxe takes every value between bam and
bde as x runs from a to d.  The angle is a proper one (not null, and not straight — a straight
copy inside bde would put b on the line am); compared with the right angle at b's foot it is
acute (`anglecont_acute`), right (`anglecont_right`) or obtuse — then its supplement is acute,
and `anglecont_acute` applies to the figure read backwards, from d towards a, with all three
angles replaced by their supplements.  So Bolyai's sliding angle (§4) needs no principle beyond
Dedekind's axiom.  Footprint: A1–A9 and A11. -/
theorem angle_cont (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) : G.AngleCont := by
  intro A M B D E U V W nB oD bE hED l1 l2
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have hDA : D ≠ A := oD.1
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have onL : ∀ {P1 P2 Y : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → G.Col P1 P2 Y → G.Col A M Y :=
    fun {P1 P2 Y} h c1 c2 k => col3 h1 h2 h3 h4 h5 h6 h7 h8 h
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_A) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM c1 c2 cAM_M) k
  have offL : ∀ {P1 P2 : P}, P1 ≠ P2 → G.Col A M P1 → G.Col A M P2 → ¬ G.Col P1 P2 B :=
    fun h c1 c2 k => nB (onL h c1 c2 k)
  have cD : G.Col A M D := swap23 (col_of_out h3 h4 h6 h7 oD)
  have cE : G.Col A M E := onL (Ne.symm hDA) cAM_A cD (Or.inl bE)
  have nDBE : ¬ G.Col D B E := fun k => offL hED.symm cD cE (swap23 k)
  have noBDE : ¬ G.Bet B D E := fun b => offL hED.symm cD cE (Or.inr (Or.inr b))
  -- the angle uvw is a proper angle
  have nU : ¬ G.Col V U W := by
    obtain ⟨Q, ⟨-, -, -, X, bX, hX⟩, -, cQ⟩ := id l2
    intro k
    rcases bet_or_out h3 h4 h6 h7 cQ.1 cQ.2.1 (col_swap h3 h4 h6 h7 k) with b | o
    · have bBDQ := conga_bet h1 h2 h3 h4 h5 h6 h7 h8 cQ b
      rcases hX with e | oX
      · rw [e] at bX; exact noBDE bX
      · have bBDX : G.Bet B D X := bs (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oX) (bs bBDQ))
        exact noBDE (bet_exch3 h1 h2 h3 h4 h5 h6 h7 bBDX bX)
    · exact lta_not_out h1 h2 h3 h4 h5 h6 h7 h8 l1 o
  have hUV : U ≠ V := by intro e; rw [e] at nU; exact nU (Or.inl (bet_trivial_left h3 h4 h6 h7 V W))
  -- a right angle at b's foot h
  obtain ⟨H, cH, pH⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nB
  have hBH : B ≠ H := by intro e; rw [e] at nB; exact nB cH
  obtain ⟨T, cT, hTH⟩ : ∃ T, G.Col A M T ∧ T ≠ H := by
    by_cases hA : A = H
    · exact ⟨M, cAM_M, fun e => hAM (hA.trans e.symm)⟩
    · exact ⟨A, cAM_A, hA⟩
  have pBHT : G.Per B H T := per_symm h1 h2 h3 h4 h5 h6 h7 (pH T cT)
  have nRt : ¬ G.Col H B T := fun k => offL (Ne.symm hTH) cH cT (swap23 k)
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nU nRt with lt | c | gt
  · exact anglecont_acute h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nB oD bE hED nU
      ⟨B, H, T, pBHT, hBH, hTH, lt⟩ l1 l2
  · exact anglecont_right h1 h2 h3 h4 h5 h6 h7 h8 h9 nB oD bE hED nU
      (per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) pBHT) l1 l2
  -- obtuse: read the figure backwards with supplements
  obtain ⟨Us, bUs, eUs⟩ := h4 U V U V
  have hUsV : Us ≠ V := by intro e; rw [e] at eUs; exact hUV (eq_of_cong_null h1 h2 h3 eUs)
  obtain ⟨A2, bA2, eA2⟩ := h4 D A D A
  have hA2A : A2 ≠ A := by intro e; rw [e] at eA2; exact hDA (eq_of_cong_null h1 h2 h3 eA2)
  obtain ⟨Bh, bBh, eBh⟩ := h4 B H B H
  have hBhH : Bh ≠ H := by intro e; rw [e] at eBh; exact hBH (eq_of_cong_null h1 h2 h3 eBh)
  have nU' : ¬ G.Col V Us W := fun k =>
    nU (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hUsV) (Or.inr (Or.inr bUs)) k
      (Or.inr (Or.inl (bet_trivial h3 h4 Us V))))))
  have pBhHT : G.Per Bh H T := per_col h1 h2 h3 h4 h5 h6 h7 pBHT hBH (Or.inr (Or.inr (bs bBh)))
  have acS : G.Acute Us V W :=
    ⟨Bh, H, T, pBhHT, hBhH, hTH, lta_supp h1 h2 h3 h4 h5 h6 h7 h8 nRt gt bBh hBhH bUs hUsV⟩
  have hBD : B ≠ D := by intro e; rw [e] at nB; exact nB cD
  have hBA : B ≠ A := by intro e; rw [e] at nB; exact nB cAM_A
  have l1' : G.LtA B D A Us V W :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hBD (Ne.symm hDA))
      (lta_supp h1 h2 h3 h4 h5 h6 h7 h8 nU
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nDBE l2
          (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hBD hED))
        bUs hUsV (bs bE) (Ne.symm hDA))
  have cA2 : G.Col A M A2 := onL hDA cD cAM_A (Or.inl bA2)
  have l2' : G.LtA Us V W B A A2 :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (offL (Ne.symm hA2A) cAM_A cA2)
      (lta_supp h1 h2 h3 h4 h5 h6 h7 h8 nB
        (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAM) hBA) l1)
        (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 oD bA2) hA2A bUs hUsV)
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hA2A hBA)
  obtain ⟨C, bDCA, hCD, hCA, cC⟩ :=
    anglecont_acute h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (fun k => offL hDA cD cAM_A k)
      (out_refl h3 h4 (Ne.symm hDA)) bA2 hA2A nU' acS l1' l2'
  have bACD : G.Bet A C D := bs bDCA
  have hEC : E ≠ C := by
    intro e; rw [e] at bE; exact hCD (bet_antisymm h6 h7 (bs bE) bDCA)
  have hA2C : A2 ≠ C := by
    intro e; rw [e] at bA2; exact hCA (bet_antisymm h6 h7 (bs bA2) bACD)
  have hBC : B ≠ C := by
    intro e; rw [e] at nB; exact nB (onL (Ne.symm hDA) cAM_A cD (Or.inr (Or.inl (bs bACD))))
  have bA2AD : G.Bet A2 A D := bs bA2
  have bA2CE : G.Bet A2 C E :=
    bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bet_exch2 h1 h2 h3 h4 h5 h6 h7 bA2AD bACD)
      (bet_outer_trans h1 h2 h3 h4 h5 h6 h7 bA2AD bE (Ne.symm hDA))
  have c1 : G.CongA A2 C B Us V W :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hA2C hBC) cC
  have c2 : G.CongA E C B U V W :=
    conga_supp h1 h2 h3 h4 h5 h6 h7 h8 c1 bA2CE hEC (bs bUs) hUV
  exact ⟨C, bACD, hCA, hCD, conga_trans h1 h2 h3 h4 h5 h6 h7 h8
    (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hBC hEC) c2⟩

/-- A Euclidean strip whose base angle exceeds a given one: if the strip along ab is Euclidean
and bam < cdq, there is a Euclidean strip along fg with gfw ≡ cdq.  By §4 f on am sees the
midpoint e of ab under efw ≡ cdq; g is the reflection of f in e (`strip_reflect`).
Footprint: A1–A9 and A11. -/
theorem strip_angle_gt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {A M B N C D Q : P} (hs : G.EStrip A M B N) (nψ : ¬ G.Col D C Q) (lt : G.LtA B A M C D Q) :
    ∃ F W G0 S0, G.EStrip F W G0 S0 ∧ G.CongA G0 F W C D Q := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nAMB := hs.1.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hMA : M ≠ A := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 A B))
  obtain ⟨E, mE⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 A B
  have hEA : E ≠ A := by intro e; rw [e] at mE; exact hAB (h3 A B A (cong_symm h1 h2 mE.2))
  have hEB : E ≠ B := by intro e; rw [e] at mE; exact hAB (h3 A B B mE.2)
  have nAME : ¬ G.Col A M E := fun k =>
    nAMB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hEA) (Or.inr (Or.inl (bet_trivial h3 h4 E A))) (swap23 k)
      (Or.inl mE.1))
  obtain ⟨N0, cN0, osN0⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nψ hMA nAME
  have nAMN0 : ¬ G.Col A M N0 := by obtain ⟨_, t, -⟩ := osN0; exact t.1
  have hN0A : N0 ≠ A := fun e => nAMN0 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have hlt : G.LtA M A E M A N0 := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nψ
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hMA (Ne.symm hAB))
      (out_refl h3 h4 hMA) ⟨hEA, Ne.symm hAB, Or.inl mE.1⟩ (out_refl h3 h4 (Ne.symm hAB))
      (out_refl h3 h4 hMA)) lt) cN0
  obtain ⟨F, W, oF, hAFW, hWF, cF⟩ := bolyai_4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (angle_cont h1 h2 h3 h4 h5 h6 h7 h8 h9 h11) nAME nAMN0 hlt
  obtain ⟨G0, mG⟩ := reflect_exists h1 h2 h4 E F
  have hEF : E ≠ F := by intro e; rw [e] at nAME; exact nAME (swap23 (col_of_out h3 h4 h6 h7 oF))
  have hGF : G0 ≠ F := by intro e; rw [e] at mG; exact hEF (h6 F E mG.1).symm
  have st := strip_reflect h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs mE oF hAFW hWF mG
  refine ⟨F, W, G0, N, st, ?_⟩
  exact conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hEF hWF) ⟨hGF, hEF, Or.inr mG.1⟩
    (out_refl h3 h4 hWF) (out_refl h3 h4 hEF) (out_refl h3 h4 hWF))
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cF (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hN0A hMA)
      (conga_symm h1 h2 cN0)))

/-- **Bolyai, Appendix §13** ("Si bn ∥ am, cp ∥ dq, et bam + abn = 2R sit; tum etiam dcp + cdq =
2R"): one Euclidean pair of parallels makes every pair Euclidean.  The strip along ab carries,
through f placed by §4 (in front of a, or behind it by the reflection from bn's side), a
Euclidean strip whose base angle is cdq (`strip_angle_gt`); along it every width is Euclidean
(`strip_ray`, A11 in place of Bolyai's "ita porro"); the figure c, d, cp, dq is a congruent copy
of one of its parts (`par_cong`, §1 uniqueness).
Footprint: A1–A9 and A11. -/
theorem bolyai_13 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {A B M N C D Pp Q : P} (h : G.BolyaiPar B N A M) (hsum : G.Sum2R B A M A B N)
    (h' : G.BolyaiPar C Pp D Q) : G.Sum2R D C Pp C D Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨X0, hX0, hX0A, cX0⟩ := hsum
  have nAMB := h.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨Y, hY, eY⟩ := h4 A B A B
  have hYB : Y ≠ B := by intro e; rw [e] at eY; exact hAB (h3 A B B (cong_symm h1 h2 eY))
  have hs : G.EStrip A M B N := ⟨h, Y, hY, hYB,
    conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cX0) hY hYB (bs hX0) (Ne.symm hAB)⟩
  have nDCQ : ¬ G.Col D C Q := fun k => h'.1 (swap23 k)
  have nABM : ¬ G.Col A B M := fun k => nAMB (swap23 k)
  -- a Euclidean strip with base angle cdq
  obtain ⟨F, W, G0, S0, st, cang⟩ : ∃ F W G0 S0, G.EStrip F W G0 S0 ∧ G.CongA G0 F W C D Q := by
    rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nDCQ nABM with l | c | l
    · have hCD : C ≠ D := fun e => nDCQ (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 D Q))
      obtain ⟨C', hC', eC'⟩ := h4 C D C D
      have hC'D : C' ≠ D := by
        intro e; rw [e] at eC'; exact hCD (h3 C D D (cong_symm h1 h2 eC'))
      have nDC'Q : ¬ G.Col D C' Q := fun k =>
        nDCQ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hC'D) (Or.inr (Or.inl (bet_trivial h3 h4 C' D)))
          (Or.inr (Or.inr hC')) k)
      have lt2 : G.LtA A B N C' D Q := lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cX0)
        (lta_supp h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nDCQ k) l hC' hC'D hX0 hX0A)
      obtain ⟨F2, W2, G2, S2, st2, c2⟩ :=
        strip_angle_gt h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (strip_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs) nDC'Q lt2
      obtain ⟨Y2, hY2, hY2G, cY2⟩ := st2.2
      have hFG2 : F2 ≠ G2 := fun e => st2.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 W2 G2)))
      exact ⟨G2, S2, F2, W2, strip_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 st2,
        conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cY2 c2) (bs hY2) hFG2 (bs hC') hCD⟩
    · exact ⟨A, M, B, N, hs, conga_symm h1 h2 c⟩
    · exact strip_angle_gt h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hs nDCQ l
  -- the width dc along that strip
  have hGF : G0 ≠ F := fun e => st.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 W F)))
  have hWF : W ≠ F := fun e => st.1.1 (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 F G0))
  have hDC : D ≠ C := fun e => nDCQ (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 C Q))
  obtain ⟨R, oR, eR⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hGF hDC
  obtain ⟨S, stR⟩ := strip_ray h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 st R oR
  have cP : G.CongA R F W C D Q := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hGF hWF)
    oR (out_refl h3 h4 hWF) (out_refl h3 h4 hGF) (out_refl h3 h4 hWF)) cang
  -- copy it back onto c, d
  obtain ⟨nFRS, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 stR.1
  have nCDQ : ¬ G.Col C D Q := fun k => h'.1 (col_rot k)
  obtain ⟨P', cQ, osP'⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nFRS (col_swap h3 h4 h6 h7 k)) hDC nCDQ
  have pc := par_cong h1 h2 h3 h4 h5 h6 h7 h8 h9 stR.1 eR cP cQ (os_swap h3 h4 h6 h7 (os_symm osP'))
  have oP := bolyai_par_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 pc h'
  obtain ⟨X, hX, eX⟩ := h4 D C D C
  have hXC : X ≠ C := by intro e; rw [e] at eX; exact hDC (h3 D C C (cong_symm h1 h2 eX))
  obtain ⟨YR, hYR, hYRR, cYR⟩ := stR.2
  have a1 := conga_supp h1 h2 h3 h4 h5 h6 h7 h8 cQ hYR hYRR hX hXC
  have a2 : G.CongA X C P' X C Pp := conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hXC oP.1) (out_refl h3 h4 hXC)
    (out_refl h3 h4 oP.1) (out_refl h3 h4 hXC) (out_symm oP)
  exact ⟨X, hX, hXC, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 a2)
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 a1) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cYR cP))⟩

/-- **Bolyai, Appendix §14** ("Si bn ∥ am, cp ∥ dq, et bam + abn < 2R sit; tum etiam dcp + cdq <
2R"): dcp + cdq is never more than 2R (`ext_par`, Bolyai's §1), and = 2R would give bam + abn =
2R by §13.  Footprint: A1–A9 and A11. -/
theorem bolyai_14 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {A B M N C D Pp Q : P} (h : G.BolyaiPar B N A M) (hlt : G.SumLt2R B A M A B N)
    (h' : G.BolyaiPar C Pp D Q) : G.SumLt2R D C Pp C D Q := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨X0, hX0, hX0A, lt0⟩ := hlt
  have nDQC := h'.1
  have hDC : D ≠ C := fun e => nDQC (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Q C)))
  obtain ⟨X, hX, eX⟩ := h4 D C D C
  have hXC : X ≠ C := by intro e; rw [e] at eX; exact hDC (h3 D C C (cong_symm h1 h2 eX))
  obtain ⟨nDCP, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h'
  have nCXP : ¬ G.Col C X Pp := fun k =>
    nDCP (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXC) (Or.inr (Or.inr hX)) (Or.inr (Or.inl (bet_trivial h3 h4 X C))) k)
  have nDCQ : ¬ G.Col D C Q := fun k => nDQC (swap23 k)
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nDCQ nCXP with l | c | l
  · exact ⟨X, hX, hXC, l⟩
  · exfalso
    have hCD := Ne.symm hDC
    obtain ⟨X', hX', eX'⟩ := h4 C D C D
    have hX'D : X' ≠ D := by intro e; rw [e] at eX'; exact hCD (h3 C D D (cong_symm h1 h2 eX'))
    obtain ⟨Z, hZ, hZB, cZ⟩ := bolyai_13 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h' ⟨X', hX', hX'D,
      conga_symm h1 h2 (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) (bs hX) hDC hX' hX'D)⟩ h
    have nAX0M : ¬ G.Col A X0 M := fun k =>
      h.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX0A) (Or.inr (Or.inl (bet_trivial h3 h4 X0 A))) k
        (Or.inr (Or.inr hX0)))
    have hAB : A ≠ B := fun e => h.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nAX0M lt0
      (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 cZ (bs hZ) hAB hX0 hX0A)
  · exact (ext_par h1 h2 h3 h4 h5 h6 h7 h8 h9 h' hX hXC l).elim


/-! ### Bolyai §15–§16: Σ and S -/

/-- **Σ** (in Bolyai's sense, §15): some pair of parallels has angle sum 2R — by §13 then every
pair does. -/
abbrev SigmaPar (G : Tarski P) : Prop :=
  ∃ A B M N : P, G.BolyaiPar B N A M ∧ G.Sum2R B A M A B N

/-- **S** (§15): some pair of parallels has angle sum < 2R — by §14 then every pair does. -/
abbrev SPar (G : Tarski P) : Prop :=
  ∃ A B M N : P, G.BolyaiPar B N A M ∧ G.SumLt2R B A M A B N

/-- **§15, "perpensis §§13 et 14"**: every pair of parallels has angle sum 2R or < 2R (never more,
`ext_par`); by §13–§14 the alternative is the same for all pairs in the plane.
Footprint: A1–A9. -/
theorem sum_le_2R (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B M N : P} (h : G.BolyaiPar B N A M) :
    G.Sum2R B A M A B N ∨ G.SumLt2R B A M A B N := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nAMB := h.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨X, hX, eX⟩ := h4 B A B A
  have hXA : X ≠ A := by intro e; rw [e] at eX; exact hAB (h3 B A A (cong_symm h1 h2 eX)).symm
  obtain ⟨Y, hY, eY⟩ := h4 A B A B
  have hYB : Y ≠ B := by intro e; rw [e] at eY; exact hAB (h3 A B B (cong_symm h1 h2 eY))
  have nAXM : ¬ G.Col A X M := fun k =>
    nAMB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (Or.inr (Or.inl (bet_trivial h3 h4 X A))) k (Or.inr (Or.inr hX)))
  have nBAN : ¬ G.Col B A N := fun k => nABN (col_swap h3 h4 h6 h7 k)
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nBAN nAXM with l | c | l
  · exact Or.inr ⟨X, hX, hXA, l⟩
  · exact Or.inl ⟨X, hX, hXA, conga_symm h1 h2 c⟩
  · exact (ext_par h1 h2 h3 h4 h5 h6 h7 h8 h9 h hY hYB
      (lta_supp h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nAXM k) l (bet_symm h3 h4 h6 h7 hX) (Ne.symm hAB) hY hYB)).elim

/-- A right angle is congruent to its supplement, and conversely: if xbn ≡ abn with x beyond b,
then abn is right.  Footprint: A1–A8. -/
theorem per_of_supp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B X N : P} (hb : G.Bet A B X) (hAB : A ≠ B) (hXB : X ≠ B)
    (c : G.CongA X B N A B N) : G.Per A B N := by
  have hNB : N ≠ B := c.2.1
  obtain ⟨A1, oA1, eA1⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hAB (Ne.symm hXB)
  have hA1X : G.Bet A1 B X := bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oA1) hb
  obtain ⟨-, -, -, -, k⟩ := c
  have e : G.Cong X N A1 N := k X N A1 N (out_refl h3 h4 hXB) (out_refl h3 h4 hNB) oA1
    (out_refl h3 h4 hNB) (cong_symm h1 h2 eA1) (cong_refl h1 h2 B N)
  have p : G.Per N B A1 :=
    ⟨X, ⟨hA1X, cong_left_comm h1 h2 eA1⟩, cong_symm h1 h2 (cong_comm h1 h2 e)⟩
  exact per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 p) oA1.1 (col_of_out h3 h4 h6 h7 oA1)

/-- **Bolyai, Appendix §16, Σ** ("Si am sit axis alicujus L; tum L in Σ recta ⊥ am est"): in Σ
every point b of L (bn ≏ am) has bam = R — bam ≡ abn and bam + abn = 2R (§13) — and every point
c of the perpendicular ab is in L: its parallel cp makes cam + acp = 2R (§13) with cam = R, so
cp ≏ am (§11).  Footprint: A1–A9 and A11. -/
theorem bolyai_16_sigma (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    (hsig : G.SigmaPar) {A M B N : P} (h : G.Corr B N A M) :
    G.Per B A M ∧ ∀ C, G.Col A B C → C ≠ A → ∃ Q, G.Corr C Q A M := by
  obtain ⟨A0, B0, M0, N0, h0, s0⟩ := hsig
  have nAMB := h.1.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hMA : M ≠ A := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 A B))
  obtain ⟨X, hX, hXB, cX⟩ := bolyai_13 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h0 s0 h.1
  have pB : G.Per B A M :=
    per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 h.2 (per_of_supp h1 h2 h3 h4 h5 h6 h7 h8 hX hAB hXB (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cX (conga_symm h1 h2 h.2)))
  refine ⟨pB, fun C cC hCA => ?_⟩
  have pC : G.Per C A M := per_col h1 h2 h3 h4 h5 h6 h7 pB (Ne.symm hAB) cC
  have nAMC : ¬ G.Col A M C := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pC (col_rot (col_rot k)) with e | e
    · exact hCA e
    · exact hMA e
  obtain ⟨Q, p⟩ := bolyai_par_exists h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nAMC
  obtain ⟨Y, hY, hYC, cY⟩ := bolyai_13 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h0 s0 p
  have pY : G.Per Y C Q := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cY) pC
  have pA : G.Per A C Q :=
    per_col h1 h2 h3 h4 h5 h6 h7 pY hYC (Or.inr (Or.inr hY))
  exact ⟨Q, p, l11_16 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hCA) p.2.1 hCA hMA pA pC⟩

/-- **Bolyai, Appendix §16, S** ("In S vero nulla 3 puncta a, b, c ipsius L … in recta sunt"):
in S, if b ≏ a and c ≏ a (b ≠ c, all in one plane), then a, b, c are not on a line.  If a is
between b and c, bam and cam would both be less than R (§14) though supplementary; if b is between
a and c, the pair bn ∥ cq (§7) would have angle sum 2R (cbn + bcq = (2R − bam) + bam), against
§14.  Footprint: A1–A9 and A11. -/
theorem bolyai_16_S (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hS : G.SPar)
    {A M B N C Q : P} (h : G.Corr B N A M) (h' : G.Corr C Q A M) (hBC : B ≠ C) :
    ¬ G.Col A B C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨A0, B0, M0, N0, h0, s0⟩ := hS
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  -- b between a and c is impossible
  have mid : ∀ {B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → B ≠ C → G.Bet A B C → False := by
    intro B N C Q h h' hBC hABC
    have nAMB := h.1.1
    have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
    have hAC : A ≠ C := fun e => by rw [← e] at hABC; exact hAB (h6 A B hABC)
    have hMA : M ≠ A := fun e => nAMB (by rw [e]; exact Or.inl (bet_trivial_left h3 h4 h6 h7 A B))
    have hNB : N ≠ B := h.1.2.1
    have hQC : Q ≠ C := h'.1.2.1
    have onBN : ∀ {Z : P}, G.Col B Z N → G.Col B Z A → Z ≠ B → False := fun {Z} k1 k2 hZB =>
      bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZB) (Or.inr (Or.inl (bet_trivial h3 h4 Z B)))
        k1 k2) cAMA
    have nBNC : ¬ G.Col B N C := fun k =>
      onBN (swap23 k) (Or.inr (Or.inr hABC)) (Ne.symm hBC)
    obtain ⟨X, hX, hXB, lt⟩ := bolyai_14 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h0 s0 (bolyai_7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h.1 h'.1 nBNC)
    have oXA : G.Out B X A := out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hXB hAB (Ne.symm hBC) (bs hX) hABC
    have nBXN : ¬ G.Col B X N := fun k => onBN k (col_of_out h3 h4 h6 h7 oXA) hXB
    have c : G.CongA B C Q X B N := conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hAC hQC) ⟨hBC, hAC, Or.inl (bs hABC)⟩
        (out_refl h3 h4 hQC) (out_refl h3 h4 hAC) (out_refl h3 h4 hQC))
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 h'.2 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
        (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hAB) hMA) ⟨Ne.symm hAC, Ne.symm hAB, Or.inr hABC⟩
          (out_refl h3 h4 hMA) (out_refl h3 h4 (Ne.symm hAB)) (out_refl h3 h4 hMA))
        (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 h.2) (conga_symm h1 h2
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hAB hNB) oXA (out_refl h3 h4 hNB) (out_refl h3 h4 hAB)
            (out_refl h3 h4 hNB))))))
    exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nBXN lt c
  -- a between b and c: both angles at a would be acute
  have side : ∀ {B N C : P}, G.Corr B N A M → G.Bet B A C → C ≠ A → G.LtA B A M C A M := by
    intro B N C h hBAC hCA
    obtain ⟨X, hX, hXB, lt⟩ := bolyai_14 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h0 s0 h.1
    have nBXN : ¬ G.Col B X N := fun k =>
      bolyai_par_line h1 h2 h3 h4 h5 h6 h7 h8 h9 h.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXB) (Or.inr (Or.inl (bet_trivial h3 h4 X B))) k
        (Or.inr (Or.inr hX))) cAMA
    exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBXN lt (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 h.2 hX hXB hBAC hCA)
  intro k
  have hAB : A ≠ B := fun e => h.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hAC : A ≠ C := fun e => h'.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M C)))
  rcases k with hb | hb | hb
  · exact mid h h' hBC hb
  · exact mid h' h (Ne.symm hBC) (bs hb)
  · exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => h.1.1 (swap23 k)) (fun k => h'.1.1 (swap23 k))
      (side h (bs hb) (Ne.symm hAC)) (side h' hb (Ne.symm hAB))

/-! ### §13 and §14 in space -/

/-- **Congruent figures keep parallels, in space**: `par_cong` for two figures that may lie in
different planes (the same proof; the one planar step is `conga_os_out3`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem par_cong3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {Pp U Q V Pp' U' Q' V' : P} (h : G.BolyaiPar Q V Pp U)
    (e : G.Cong Pp Q Pp' Q') (cP : G.CongA Q Pp U Q' Pp' U')
    (cQ : G.CongA Pp Q V Pp' Q' V') (os' : G.OS Pp' Q' U' V') : G.BolyaiPar Q' V' Pp' U' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨-, osVU⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nPUQ := h.1
  have nP'Q'U' : ¬ G.Col Pp' Q' U' := by obtain ⟨_, t, -⟩ := os'; exact t.1
  have nP'Q'V' : ¬ G.Col Pp' Q' V' := by obtain ⟨_, -, t⟩ := os'; exact t.1
  have nQ'P'U' : ¬ G.Col Q' Pp' U' := fun k => nP'Q'U' (col_swap h3 h4 h6 h7 k)
  have nQ'P'V' : ¬ G.Col Q' Pp' V' := fun k => nP'Q'V' (col_swap h3 h4 h6 h7 k)
  have hQP : Q ≠ Pp := fun e => nPUQ (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 U Pp)))
  have hUP : U ≠ Pp := cP.2.1
  have hQ'P' : Q' ≠ Pp' := cP.2.2.1
  have hU'P' : U' ≠ Pp' := cP.2.2.2.1
  have hV'Q' : V' ≠ Q' := cQ.2.2.2.1
  have hVQ : V ≠ Q := cQ.2.1
  have notQ : ∀ {Y : P}, G.Out Pp Y U → Y ≠ Q := fun {Y} o e' => by
    rw [e'] at o; exact nPUQ (swap23 (col_of_out h3 h4 h6 h7 o))
  have notQ' : ∀ {Y' : P}, G.Out Pp' Y' U' → Y' ≠ Q' := fun {Y'} o e' => by
    rw [e'] at o; exact nP'Q'U' (col_of_out h3 h4 h6 h7 o)
  -- SAS along the rays pu and p'u'
  have sas : ∀ {Y Y' : P}, G.Out Pp Y U → G.Out Pp' Y' U' → G.Cong Pp Y Pp' Y' →
      G.CongA Pp Q Y Pp' Q' Y' := fun {Y Y'} oY oY' eY => by
    have c := conga_out h1 h2 h3 h4 h5 h6 h7 h8 cP (out_refl h3 h4 hQP) oY (out_refl h3 h4 hQ'P') oY'
    obtain ⟨-, -, -, -, k⟩ := c
    have eQY : G.Cong Q Y Q' Y' := k Q Y Q' Y' (out_refl h3 h4 hQP) (out_refl h3 h4 oY.1)
      (out_refl h3 h4 hQ'P') (out_refl h3 h4 oY'.1) e eY
    exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hQP)) (out_refl h3 h4 (notQ oY))
      (out_refl h3 h4 (Ne.symm hQ'P')) (out_refl h3 h4 (notQ' oY')) (cong_comm h1 h2 e) eQY eY
  refine ⟨fun k => nP'Q'U' (swap23 k), hV'Q', ?_, ?_⟩
  · rintro ⟨Y', rQ', rP'⟩
    have hY'Q' : Y' ≠ Q' := by
      intro e'; rw [e'] at rP'
      rcases rP' with e'' | o
      · exact hQ'P' e''
      · exact nP'Q'U' (col_of_out h3 h4 h6 h7 o)
    have hY'P' : Y' ≠ Pp' := by
      intro e'; rw [e'] at rQ'
      rcases rQ' with e'' | o
      · exact hQ'P' e''.symm
      · exact nQ'P'V' (col_of_out h3 h4 h6 h7 o)
    have oQ' : G.Out Q' Y' V' := by
      rcases rQ' with e' | o
      · exact (hY'Q' e').elim
      · exact o
    have oP' : G.Out Pp' Y' U' := by
      rcases rP' with e' | o
      · exact (hY'P' e').elim
      · exact o
    obtain ⟨Y, oY, eY⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hUP (Ne.symm hY'P')
    have cY : G.CongA Pp Q Y Pp Q V := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (sas oY oP' eY)
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQ'P') hV'Q')
        (out_refl h3 h4 (Ne.symm hQ'P')) oQ' (out_refl h3 h4 (Ne.symm hQ'P'))
        (out_refl h3 h4 hV'Q')) (conga_symm h1 h2 cQ))
    have osYV : G.OS Q Pp Y V := os_swap h3 h4 h6 h7 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 osVU
      (Or.inr (Or.inl (bet_trivial h3 h4 Q Pp))) (out_symm oY)))
    exact h.2.2.1 ⟨Y, Or.inr (conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn cY osYV), Or.inr oY⟩
  · intro X' hin hno
    by_cases oG : G.Out Q' Pp' X'
    · exact ⟨Pp', Or.inr oG, Or.inl rfl⟩
    have osX' : G.OS Q' Pp' V' X' := by
      obtain ⟨-, -, -, X0, hPX0V, hX0⟩ := hin
      rcases hX0 with e' | o
      · rw [e'] at hPX0V; exact (nQ'P'V' (Or.inr (Or.inr (bs hPX0V)))).elim
      have hX0P : X0 ≠ Pp' := by intro e'; rw [e'] at o; exact oG o
      exact os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'V') (Or.inl (bet_trivial h3 h4 Q' Pp'))
        ⟨fun e'' => nP'Q'V' (by rw [e'']; exact Or.inr (Or.inl (bet_trivial h3 h4 Q' Pp'))),
          hX0P, Or.inr hPX0V⟩) (Or.inr (Or.inl (bet_trivial h3 h4 Pp' Q'))) o
    obtain ⟨X, inX, noX, cX⟩ := lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'V' (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 hin hno)
      (conga_symm h1 h2 cQ)
    obtain ⟨Y, rQ, rP⟩ := h.2.2.2 X inX noX
    by_cases hYP : Y = Pp
    · rw [hYP] at rQ
      rcases rQ with e' | o
      · exact (hQP e'.symm).elim
      · exact (oG (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cX o)).elim
    have oY : G.Out Pp Y U := by
      rcases rP with e' | o
      · exact (hYP e').elim
      · exact o
    have oQY : G.Out Q Y X := by
      rcases rQ with e' | o
      · exact ((notQ oY) e').elim
      · exact o
    obtain ⟨Y', oY', eY'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hU'P' (Ne.symm hYP)
    have cY' : G.CongA Pp' Q' Y' Pp' Q' X' := conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_symm h1 h2 (sas oY oY' (cong_symm h1 h2 eY')))
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hQP) inX.2.2.1)
        (out_refl h3 h4 (Ne.symm hQP)) oQY (out_refl h3 h4 (Ne.symm hQP))
        (out_refl h3 h4 inX.2.2.1)) (conga_symm h1 h2 cX))
    have osY'X' : G.OS Q' Pp' Y' X' :=
      os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nQ'P'U')
        (Or.inl (bet_trivial h3 h4 Q' Pp')) (out_symm oY'))) (os_swap h3 h4 h6 h7 os'))
        osX'
    exact ⟨Y', Or.inr (conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn cY' osY'X'), Or.inr oY'⟩


/-- **A pair of parallels copied into another plane**: given bn ∥ am and three non-collinear
points d, q, c of a plane, there are c', v' in that plane with c'v' ∥ dq, the figure d, q, c', v'
congruent to a, m, b, n (dc' ≡ ab, mab ≡ c'dq, abn ≡ dc'v'), and x' with c'dx' a line.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem par_copy3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {P2 Q2 A B M N C D Q : P}
    (hD2 : G.Cong D P2 D Q2) (hQ2 : G.Cong Q P2 Q Q2) (hC2 : G.Cong C P2 C Q2)
    (h : G.BolyaiPar B N A M) (nDQC : ¬ G.Col D Q C) :
    ∃ C' V' X', G.Cong C' P2 C' Q2 ∧ G.Cong V' P2 V' Q2 ∧ G.Cong X' P2 X' Q2 ∧
      G.BolyaiPar C' V' D Q ∧ G.Bet C' D X' ∧ X' ≠ D ∧ G.CongA B A M C' D Q ∧
      G.CongA A B N D C' V' := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nAMB := h.1
  have nABM : ¬ G.Col A B M := fun k => nAMB (swap23 k)
  have hBA : B ≠ A := Ne.symm (ne_of_not_col h3 h4 h6 h7 nABM)
  have hMA : M ≠ A := Ne.symm (ne_of_not_col h3 h4 h6 h7 nAMB)
  have hDQ : D ≠ Q := ne_of_not_col h3 h4 h6 h7 nDQC
  obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h
  have nBAN : ¬ G.Col B A N := fun k => nABN (col_swap h3 h4 h6 h7 k)
  -- c' on the copy of the angle bam at d, with dc' ≡ ab
  obtain ⟨F0, cF0, osF0⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 (A := B) (B := A) (C := M) (D := Q) (E := D) (Pp := C)
    nABM (Ne.symm hDQ) nDQC
  have hF0D : F0 ≠ D := cF0.2.2.2.1
  obtain ⟨C', oC', eC'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hF0D (Ne.symm hBA)
  have hC'D : C' ≠ D := oC'.1
  have cP0 : G.CongA B A M Q D C' := conga_out h1 h2 h3 h4 h5 h6 h7 h8 cF0 (out_refl h3 h4 hBA) (out_refl h3 h4 hMA)
    (out_refl h3 h4 (Ne.symm hDQ)) oC'
  have cP : G.CongA B A M C' D Q :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cP0 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hDQ) hC'D)
  have nF0 : ¬ G.Col D Q F0 := by obtain ⟨_, t, -⟩ := osF0; exact t.1
  have cDC'F0 : G.Col D C' F0 := col_of_out h3 h4 h6 h7 oC'
  have nC'DQ : ¬ G.Col C' D Q := fun k =>
    nF0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hC'D) (Or.inr (Or.inl (bet_trivial h3 h4 C' D)))
      (col_swap h3 h4 h6 h7 k) cDC'F0)
  -- v' on the copy of the angle abn at c'
  obtain ⟨V', cQ, osV'⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 (A := A) (B := B) (C := N) (D := D) (E := C') (Pp := Q)
    nBAN (Ne.symm hC'D) nC'DQ
  have os' : G.OS D C' Q V' := os_swap h3 h4 h6 h7 (os_symm osV')
  have par : G.BolyaiPar C' V' D Q :=
    par_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn h (cong_symm h1 h2 eC') cP cQ os'
  obtain ⟨X', mX'⟩ := reflect_exists h1 h2 h4 D C'
  have hX'D : X' ≠ D := by intro e; rw [e] at mX'; exact hC'D (h3 C' D D mX'.2)
  -- all in the plane
  have hDQ' : D ≠ Q := hDQ
  have hF02 : G.Cong F0 P2 F0 Q2 := os_in_plane h1 h2 h3 h4 h5 h6 h7 hDQ' hD2 hQ2 hC2 osF0
  have hC'2 : G.Cong C' P2 C' Q2 := plane_col h1 h2 h3 h4 h5 h6 h7 (swap23 cDC'F0) (Ne.symm hF0D) hD2 hF02
  have hV'2 : G.Cong V' P2 V' Q2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hD2 hQ2 hC'2 par
  have hX'2 : G.Cong X' P2 X' Q2 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl mX'.1) hC'D hC'2 hD2
  exact ⟨C', V', X', hC'2, hV'2, hX'2, par, mX'.1, hX'D, cP, cQ⟩

/-- **Bolyai §13 in space**: one pair of parallels with bam + abn = 2R makes every pair of
parallels of space so, in whatever plane it lies.  The pair is copied into the plane of the
other (`par_copy3`) and planar §13 is applied there.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_13_space (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A B M N C D Pp Q : P} (h : G.BolyaiPar B N A M)
    (hsum : G.Sum2R B A M A B N) (h' : G.BolyaiPar C Pp D Q) : G.Sum2R D C Pp C D Q := by
  have nDQC := h'.1
  obtain ⟨P2, Q2, hPQ2, hD2, hQ2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D Q C
  have hPp2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hD2 hQ2 hC2 h'
  obtain ⟨C', V', X', hC'2, hV'2, hX'2, par, bX', hX'D, cP, cQ⟩ :=
    par_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hD2 hQ2 hC2 h nDQC
  obtain ⟨X, bX, hXA, cX⟩ := hsum
  have sup : G.CongA X A M X' D Q := conga_supp h1 h2 h3 h4 h5 h6 h7 h8 cP bX hXA bX' hX'D
  have sT : (G.planeG P2 Q2).Sum2R ⟨C', hC'2⟩ ⟨D, hD2⟩ ⟨Q, hQ2⟩ ⟨D, hD2⟩ ⟨C', hC'2⟩ ⟨V', hV'2⟩ :=
    ⟨⟨X', hX'2⟩, bX', fun e => hX'D (congrArg Subtype.val e), (conga_T h1 h2 h3 h4 h5 h6 h7).2
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 sup) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cX cQ))⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ2 hD2 hQ2 hC2 nDQC
  obtain ⟨Y, bY, hYC, cY⟩ := bolyai_13 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨D, hD2⟩) (B := ⟨C', hC'2⟩) (M := ⟨Q, hQ2⟩) (N := ⟨V', hV'2⟩) (C := ⟨C, hC2⟩)
    (D := ⟨D, hD2⟩) (Pp := ⟨Pp, hPp2⟩) (Q := ⟨Q, hQ2⟩)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C', hC'2⟩) (n := ⟨V', hV'2⟩) (a := ⟨D, hD2⟩) (m := ⟨Q, hQ2⟩) par) sT
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC2⟩) (n := ⟨Pp, hPp2⟩) (a := ⟨D, hD2⟩) (m := ⟨Q, hQ2⟩) h')
  exact ⟨Y.1, bY, fun e => hYC (Subtype.ext e), (conga_T h1 h2 h3 h4 h5 h6 h7).1 cY⟩

/-- **Bolyai §14 in space**: one pair of parallels with bam + abn < 2R makes every pair of
parallels of space so — copied as for §13, then planar §14.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_14_space (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A B M N C D Pp Q : P} (h : G.BolyaiPar B N A M)
    (hlt : G.SumLt2R B A M A B N) (h' : G.BolyaiPar C Pp D Q) : G.SumLt2R D C Pp C D Q := by
  have nDQC := h'.1
  obtain ⟨P2, Q2, hPQ2, hD2, hQ2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D Q C
  have hPp2 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hD2 hQ2 hC2 h'
  obtain ⟨C', V', X', hC'2, hV'2, hX'2, par, bX', hX'D, cP, cQ⟩ :=
    par_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hD2 hQ2 hC2 h nDQC
  obtain ⟨X0, bX0, hX0A, lt0⟩ := hlt
  have sup : G.CongA X0 A M X' D Q := conga_supp h1 h2 h3 h4 h5 h6 h7 h8 cP bX0 hX0A bX' hX'D
  have nAX0M : ¬ G.Col A X0 M := fun k =>
    h.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX0A) (Or.inr (Or.inl (bet_trivial h3 h4 X0 A))) k
      (Or.inr (Or.inr bX0)))
  have lt' : G.LtA D C' V' X' D Q :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nAX0M (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cQ) lt0) sup
  have nDX'Q : ¬ G.Col D X' Q := fun k =>
    par.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX'D) (Or.inr (Or.inl (bet_trivial h3 h4 X' D))) k
      (Or.inr (Or.inr bX')))
  have lT : (G.planeG P2 Q2).SumLt2R ⟨C', hC'2⟩ ⟨D, hD2⟩ ⟨Q, hQ2⟩ ⟨D, hD2⟩ ⟨C', hC'2⟩
      ⟨V', hV'2⟩ :=
    ⟨⟨X', hX'2⟩, bX', fun e => hX'D (congrArg Subtype.val e),
      lta_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨D, hD2⟩) (b := ⟨C', hC'2⟩) (c := ⟨V', hV'2⟩) (d := ⟨X', hX'2⟩)
        (e := ⟨D, hD2⟩) (f := ⟨Q, hQ2⟩) nDX'Q lt'⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ2 hD2 hQ2 hC2 nDQC
  obtain ⟨Y, bY, hYC, lY⟩ := bolyai_14 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (A := ⟨D, hD2⟩) (B := ⟨C', hC'2⟩) (M := ⟨Q, hQ2⟩) (N := ⟨V', hV'2⟩) (C := ⟨C, hC2⟩)
    (D := ⟨D, hD2⟩) (Pp := ⟨Pp, hPp2⟩) (Q := ⟨Q, hQ2⟩)
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C', hC'2⟩) (n := ⟨V', hV'2⟩) (a := ⟨D, hD2⟩) (m := ⟨Q, hQ2⟩) par) lT
    (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC2⟩) (n := ⟨Pp, hPp2⟩) (a := ⟨D, hD2⟩) (m := ⟨Q, hQ2⟩) h')
  exact ⟨Y.1, bY, fun e => hYC (Subtype.ext e), lta_of_T h1 h2 h3 h4 h5 h6 h7 lY⟩

/-! ### Bolyai §17–§20 -/

/-- A right angle is not smaller than a right angle, wherever the two lie in space.
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem per_not_lta3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A B C D E F : P}
    (p : G.Per A B C) (p' : G.Per D E F) (hAB : A ≠ B) (hCB : C ≠ B) (hDE : D ≠ E)
    (hFE : F ≠ E) : ¬ G.LtA A B C D E F := by
  intro l
  have nDEF : ¬ G.Col D E F := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 p' k with e | e
    · exact hDE e
    · exact hFE e
  have nEDF : ¬ G.Col E D F := fun k => nDEF (col_swap h3 h4 h6 h7 k)
  have l' : G.LtA D E F D E F := lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hDE hFE hAB hCB p' p) l
  obtain ⟨P1, Q1, hPQ1, hD1, hE1, hF1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn D E F
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := plane_axioms h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hD1 hE1 hF1 nDEF
  exact lta_irrefl a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨D, hD1⟩) (B := ⟨E, hE1⟩) (C := ⟨F, hF1⟩) nEDF
    (lta_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨D, hD1⟩) (b := ⟨E, hE1⟩) (c := ⟨F, hF1⟩) (d := ⟨D, hD1⟩)
      (e := ⟨E, hE1⟩) (f := ⟨F, hF1⟩) nEDF l')

/-- **Turning F about its axis** (Bolyai's "revolvatur F circa am", §17): if y ≏ a has its foot
o on am, and oz ⊥ am, the point y' of the ray oz with oy' ≡ oy is in F too (y' ≏ a).  The
triangles aoy and aoy' are congruent (right angles at o), so ya m ≡ y'am, and the figure a, m,
y, n is copied at y' (`par_cong3`).  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem corr_copy3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A M Y N O Z : P}
    (h : G.Corr Y N A M) (cO : G.Col A M O) (fY : ∀ U, G.Col A M U → G.Per U O Y)
    (fZ : ∀ U, G.Col A M U → G.Per U O Z) (hZO : Z ≠ O) :
    ∃ Y' N', G.Out O Y' Z ∧ G.Cong O Y' O Y ∧ G.Corr Y' N' A M := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nAMY := h.1.1
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nAMY
  have hYO : Y ≠ O := fun e => nAMY (by rw [e]; exact cO)
  have hYA : Y ≠ A := fun e => nAMY (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M A)))
  have hMA : M ≠ A := Ne.symm hAM
  have cA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  obtain ⟨Y', oY', eY'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hZO (Ne.symm hYO)
  have hY'O : Y' ≠ O := oY'.1
  have fY' : ∀ U, G.Col A M U → G.Per U O Y' := fun U k =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (fZ U k)) hZO (swap23 (col_of_out h3 h4 h6 h7 oY')))
  have nAMY' : ¬ G.Col A M Y' := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 (fY' Y' k) (Or.inr (Or.inl (bet_trivial h3 h4 O Y'))) with e | e
    · exact hY'O e
    · exact hY'O e
  have hY'A : Y' ≠ A := fun e => nAMY' (by rw [e]; exact cA)
  have eAY : G.Cong A Y A Y' :=
    l10_12 h1 h2 h3 h4 h5 h6 h7 h8 (fY A cA) (fY' A cA) (cong_refl h1 h2 A O) (cong_symm h1 h2 eY')
  -- the angles yam and y'am
  have cYAM : G.CongA Y A M Y' A M := by
    by_cases hOA : O = A
    · rw [hOA] at fY fY'
      exact l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hYA hMA hY'A hMA (per_symm h1 h2 h3 h4 h5 h6 h7 (fY M cM)) (per_symm h1 h2 h3 h4 h5 h6 h7 (fY' M cM))
    have c0 : G.CongA Y A O Y' A O :=
      l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hYA) (out_refl h3 h4 hOA) (out_refl h3 h4 hY'A)
        (out_refl h3 h4 hOA) eAY (cong_refl h1 h2 A O) (cong_comm h1 h2 (cong_symm h1 h2 eY'))
    rcases bet_or_out h3 h4 h6 h7 hOA hMA (col_rot (col_rot cO)) with b | o
    · exact conga_comm h1 h2 (conga_supp h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 c0) b hMA b hMA)
    · exact conga_out h1 h2 h3 h4 h5 h6 h7 h8 c0 (out_refl h3 h4 hYA) (out_symm o) (out_refl h3 h4 hY'A) (out_symm o)
  -- the parallel at y'
  obtain ⟨nAYN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h.1
  obtain ⟨N', cQ, osN'⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 (A := A) (B := Y) (C := N) (D := A) (E := Y') (Pp := M)
    (fun k => nAYN (col_swap h3 h4 h6 h7 k)) (Ne.symm hY'A) (fun k => nAMY' (col_rot k))
  have par : G.BolyaiPar Y' N' A M :=
    par_cong3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn h.1 eAY cYAM cQ (os_symm (os_swap h3 h4 h6 h7 osN'))
  exact ⟨Y', N', oY', eY', par, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cQ)
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 h.2 cYAM)⟩

/-- **Bolyai, Appendix §19** ("⊥ris bt ad axem bn ipsius L … est in S tangens ipsius L. Nam L in
bt~ praeter b nullo puncto gaudet (§14.)"), first part: in S, the perpendicular bt to the axis bn
meets no point c ≠ b corresponding to b.  For c ≏ b the angle bcq would equal cbn = R, and the
pair bn ∥ cq would have angle sum 2R, against §14 (in space: `bolyai_14_space`).
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem bolyai_19 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {B N T C Q : P} (pT : G.Per T B N) (hTB : T ≠ B) (cC : G.Col B T C)
    (hCB : C ≠ B) (h : G.Corr C Q B N) : False := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have pCBN : G.Per C B N := per_col h1 h2 h3 h4 h5 h6 h7 pT hTB cC
  have pBCQ : G.Per B C Q := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 h.2) pCBN
  obtain ⟨A0, B0, M0, N0, p0, l0⟩ := hS
  obtain ⟨X0, bX0, hX0C, lt0⟩ := bolyai_14_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p0 l0 h.1
  have pX0 : G.Per X0 C Q := per_col h1 h2 h3 h4 h5 h6 h7 pBCQ (Ne.symm hCB) (Or.inr (Or.inr (bs bX0)))
  have hNB : N ≠ B := Ne.symm (ne_of_not_col h3 h4 h6 h7 h.1.1)
  exact per_not_lta3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn pCBN pX0 hCB hNB hX0C h.1.2.1 lt0

/-- §19 for F: in S, the only point of F (of the axis bn) on the perpendicular bt is b.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem bolyai_19_F (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {B N T : P} (pT : G.Per T B N) (hTB : T ≠ B) :
    ∀ X, G.Col B T X → G.FSurf B N X → X = B := by
  rintro X cX (e | ⟨Q, hX⟩)
  · exact e
  · by_contra hXB
    exact bolyai_19 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS pT hTB cX hXB hX

/-- **§16, S, in space**: in S no three points a, b, c of F (b ≏ a, c ≏ a, b ≠ c) are on one
line — the planar theorem in the plane of am and b, which then holds c and its axis.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem bolyai_16_S3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {A M B N C Q : P} (h : G.Corr B N A M) (h' : G.Corr C Q A M) (hBC : B ≠ C) :
    ¬ G.Col A B C := by
  intro k
  have nAMB := h.1.1
  have hAB : A ≠ B := fun e => nAMB (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have hC : G.Cong C P0 C Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 k hAB hA hB
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h.1
  have hQ := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hC h'.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB nAMB
  have sA : G.BolyaiPar A M B N := par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1
  obtain ⟨A0, B0, M0, N0, p0, l0⟩ := hS
  obtain ⟨X, bX, hXA, lX⟩ := bolyai_14_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p0 l0 sA
  have hX : G.Cong X P0 X Q0 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl bX) (Ne.symm hAB) hB hA
  have nAXM : ¬ G.Col A X M := fun k' =>
    nAMB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (Or.inr (Or.inl (bet_trivial h3 h4 X A))) k' (Or.inr (Or.inr bX)))
  have hST : (G.planeG P0 Q0).SPar :=
    ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨M, hM⟩, ⟨N, hN⟩,
      par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h.1,
      ⟨⟨X, hX⟩, bX, fun e => hXA (congrArg Subtype.val e),
        lta_to_T h1 h2 h3 h4 h5 h6 h7 (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) (c := ⟨N, hN⟩) (d := ⟨X, hX⟩) (e := ⟨A, hA⟩)
          (f := ⟨M, hM⟩) nAXM lX⟩⟩
  have cB : (G.planeG P0 Q0).Corr ⟨B, hB⟩ ⟨N, hN⟩ ⟨A, hA⟩ ⟨M, hM⟩ :=
    ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h.1,
      (conga_T h1 h2 h3 h4 h5 h6 h7).2 h.2⟩
  have cC : (G.planeG P0 Q0).Corr ⟨C, hC⟩ ⟨Q, hQ⟩ ⟨A, hA⟩ ⟨M, hM⟩ :=
    ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨C, hC⟩) (n := ⟨Q, hQ⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h'.1,
      (conga_T h1 h2 h3 h4 h5 h6 h7).2 h'.2⟩
  exact bolyai_16_S a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 hST cB cC
    (fun e => hBC (congrArg Subtype.val e)) k

/-- In S, one ray from a point o of am, perpendicular to am, holds at most one point of F.
Otherwise turn one of them, z, onto the opposite ray (`corr_copy3`): w, y, z would be three points
of F on one line (§12 makes w a base point, `bolyai_16_S3`).
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem foot_unique3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {A M O Y N Z Q : P} (hY : G.Corr Y N A M)
    (hZ : G.Corr Z Q A M) (cO : G.Col A M O) (fZ : ∀ U, G.Col A M U → G.Per U O Z)
    (o : G.Out O Y Z) : Y = Z := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  by_contra hne
  have hZO : Z ≠ O := o.2.1
  obtain ⟨Zr, mZ⟩ := reflect_exists h1 h2 h4 O Z
  have hZrO : Zr ≠ O := by intro e; rw [e] at mZ; exact hZO (h3 Z O O mZ.2)
  have fZr : ∀ U, G.Col A M U → G.Per U O Zr := fun U k =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (fZ U k)) hZO (Or.inr (Or.inr (bs mZ.1))))
  obtain ⟨W, NW, oW, -, hW⟩ := corr_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hZ cO fZ fZr hZrO
  have bW : G.Bet W O Z := bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 (out_symm oW) (bs mZ.1)
  have hWO : W ≠ O := oW.1
  have hZW : Z ≠ W := by intro e; rw [e] at bW; exact hWO (h6 W O bW)
  have hYW : Y ≠ W := by
    intro e; rw [← e] at bW; exact hZO (h6 Z O (bet_of_out_bet h1 h2 h3 h4 h5 h6 h7 o bW))
  have e12 := bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hW
  obtain ⟨NY, cY⟩ : ∃ NY, G.Corr Y NY W NW := by
    rcases (e12 Y).1 (Or.inr ⟨N, hY⟩) with e | r
    · exact (hYW e).elim
    · exact r
  obtain ⟨NZ, cZ⟩ : ∃ NZ, G.Corr Z NZ W NW := by
    rcases (e12 Z).1 (Or.inr ⟨Q, hZ⟩) with e | r
    · exact (hZW e).elim
    · exact r
  have cWYZ : G.Col W Y Z := col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZO) (Or.inr (Or.inr bW))
    (swap23 (col_of_out h3 h4 h6 h7 o)) (Or.inl (bet_trivial h3 h4 O Z))
  exact bolyai_16_S3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS cY cZ hne cWYZ

/-- **Bolyai, Appendix §17** ("L est etiam in S linea, et F superficies. Nam quodvis planum ad
axem am … ⊥re, secat ipsum F in peripheria circuli"): in S, the points of F whose foot on am is
one point o are all equally far from o — the plane through o perpendicular to am cuts F in a
circle about o.  Turn y about am onto the ray oz (`corr_copy3`); by `foot_unique3` it lands on z.
(If o = a, only a itself is in F there: §19.)
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem bolyai_17 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {A M O Y Z : P} (cO : G.Col A M O)
    (fY : ∀ U, G.Col A M U → G.Per U O Y) (fZ : ∀ U, G.Col A M U → G.Per U O Z)
    (hY : G.FSurf A M Y) (hZ : G.FSurf A M Z) : G.Cong O Y O Z := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have cA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  -- a point of F with foot at a is a itself (§19)
  have atA : ∀ {X Q : P}, G.Corr X Q A M → (∀ U, G.Col A M U → G.Per U O X) → O = A → False :=
    fun {X Q} cX fX hOA => by
      have hXA : X ≠ A := fun e => cX.1.1 (by rw [e]; exact cA)
      have p := fX M cM
      rw [hOA] at p
      exact bolyai_19 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS (per_symm h1 h2 h3 h4 h5 h6 h7 p) hXA (Or.inl (bet_trivial h3 h4 A X))
        hXA cX
  have footA : ∀ {X : P}, X = A → (∀ U, G.Col A M U → G.Per U O X) → O = A := fun {X} eX fX => by
    rw [eX] at fX
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 (fX A cA) (Or.inr (Or.inl (bet_trivial h3 h4 O A))) with e | e
    · exact e.symm
    · exact e.symm
  rcases hY with eY | ⟨N, cYc⟩
  · rcases hZ with eZ | ⟨Q, cZc⟩
    · rw [eY, eZ]; exact cong_refl h1 h2 O A
    · exact (atA cZc fZ (footA eY fY)).elim
  · rcases hZ with eZ | ⟨Q, cZc⟩
    · exact (atA cYc fY (footA eZ fZ)).elim
    · have hZO : Z ≠ O := fun e => cZc.1.1 (by rw [e]; exact cO)
      obtain ⟨Y', N', oY', eY', cY'⟩ := corr_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn cYc cO fY fZ hZO
      have e := foot_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS cY' cZc cO fZ oY'
      rw [e] at eY'
      exact cong_symm h1 h2 eY'

/-- **Bolyai, Appendix §17, turning F** ("Revolvatur F circa bn; manebit quodvis punctum ipsius F
in F"): F may be turned about any of its axes bn (b in F, bn ≏ am).  If x ≠ b is in F with foot
o on bn, and oz ⊥ bn, the point x' of the ray oz with ox' ≡ ox is in F too.  By §12 F is the F of
bn (`bolyai_12`); there turn x about bn (`corr_copy3`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_17_turn (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N X O Z : P} (hB : G.Corr B N A M) (hX : G.FSurf A M X)
    (hXB : X ≠ B) (cO : G.Col B N O) (fX : ∀ U, G.Col B N U → G.Per U O X)
    (fZ : ∀ U, G.Col B N U → G.Per U O Z) (hZO : Z ≠ O) :
    ∃ X', G.Out O X' Z ∧ G.Cong O X' O X ∧ G.FSurf A M X' := by
  have e12 := bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB
  rcases (e12 X).1 hX with e | ⟨R, cX⟩
  · exact (hXB e).elim
  · obtain ⟨X', N', oX', eX', cX'⟩ := corr_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn cX cO fX fZ hZO
    exact ⟨X', oX', eX', (e12 X').2 (Or.inr ⟨N', cX'⟩)⟩

/-- **§17, converse**: if y ≏ a has its foot o on am, every z with the same foot and oz ≡ oy is in
F too — y turned about am onto the ray oz (`corr_copy3`) lands on z.  With `bolyai_17`: in S the
plane through o perpendicular to am meets F exactly in the circle about o through y.  No continuity
and no parallel hypothesis.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem bolyai_17_conv (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A M O Y N Z : P}
    (hY : G.Corr Y N A M) (cO : G.Col A M O) (fY : ∀ U, G.Col A M U → G.Per U O Y)
    (fZ : ∀ U, G.Col A M U → G.Per U O Z) (hZO : Z ≠ O) (e : G.Cong O Z O Y) :
    ∃ Q, G.Corr Z Q A M := by
  obtain ⟨Y', N', oY', eY', cY'⟩ := corr_copy3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hY cO fY fZ hZO
  have e' : Y' = Z := out_construct_unique h1 h2 h3 h4 h5 h6 h7 h8 oY' (out_refl h3 h4 hZO) eY' e
  rw [e'] at cY'
  exact ⟨N', cY'⟩

/-- **Bolyai, Appendix §18** ("Cujusvis plani, per punctum a ipsius F ad axem am oblique positi,
sectio cum F in S peripheria circuli est"): in S, let a plane hold a, b, c of F (b ≏ a, c ≏ a,
b ≠ c) but not m.  Then some point h of the plane is equally far from every point of F in the
plane, and every point of the plane at that distance is in F: the section is exactly a circle.
Bolyai's proof: the planes bisecting ab and ac meet (§10) in an
axis fs of F, with fb = fa = fc; h is the foot of a on fs.  Every point of fs is equally far from
a, b and c, so ahf, bhf, chf are right angles and the plane is perpendicular to fs at h; by §17
(about the axis fs, §12) and its converse `bolyai_17_conv`, F meets it in the circle about h
through a.
Footprint: A1–A8, A11, `Upper3`, `Normal3` and S. -/
theorem bolyai_18 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    (hS : G.SPar) {A M B N C Q P0 Q0 : P} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0) (hC : G.Cong C P0 C Q0)
    (nM : ¬ G.Cong M P0 M Q0) (h : G.Corr B N A M) (h' : G.Corr C Q A M) (hBC : B ≠ C) :
    ∃ H, G.Cong H P0 H Q0 ∧ ∀ X, G.Cong X P0 X Q0 → (G.FSurf A M X ↔ G.Cong H X H A) := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1.1
  have hAB : A ≠ B := fun e => h.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M B)))
  have hAC : A ≠ C := fun e => h'.1.1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M C)))
  have nABC : ¬ G.Col A B C := bolyai_16_S3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS h h' hBC
  -- f, the common point of the bisecting planes, and its axis fs₁ in both
  obtain ⟨P1, Q1, hPQ1, hA1, hM1, hB1⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have nC1 : ¬ G.Cong C P1 C Q1 := fun hC1 =>
    nABC (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA hB hC hA1 hB1 hC1 hM1 nM)
  obtain ⟨F, eFB, eFC⟩ := bisectMeet_of_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn (bisectMeetRight_holds h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn) A M B N C Q P1 Q1 hPQ1 hA1
    hM1 hB1 nC1 h h'
  obtain ⟨P2, Q2, hPQ2, hA2, hM2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
  obtain ⟨D, X, hD0, hX0, hDab, hXab, pDX, -⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hB1 h
  obtain ⟨E, Y, -, -, hEac, hYac, pEY, -⟩ := corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ2 hA2 hM2 hC2 h'
  have nAAB : ¬ G.Cong A A A B := fun e => hAB (h3 A B A (cong_symm h1 h2 e))
  have nAAC : ¬ G.Cong A A A C := fun e => hAC (h3 A C A (cong_symm h1 h2 e))
  have nF : ¬ G.Col A M F := fun k =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hD0 pDX
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hDab hXab eFB hD0 hX0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA1 hM1) hA1 nAAB) k
  obtain ⟨S1, hS1ab, p1⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAB hDab hXab eFB pDX nF
  obtain ⟨S2, hS2ac, p2⟩ := omega_in_plane h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hAC hEac hYac eFC pEY nF
  have hS1ac : G.Cong S1 A S1 C :=
    in_of_out h1 h2 h3 h4 h5 h6 h7 (omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn p1 p2) eFC hS2ac
  have hFS : F ≠ S1 := Ne.symm p1.2.1
  -- h, the foot of a on fs₁, and a point u ≠ h of that line
  have nFSA : ¬ G.Col F S1 A := fun k => nAAB (plane_col h1 h2 h3 h4 h5 h6 h7 k hFS eFB hS1ab)
  obtain ⟨H, cH, fH⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nFSA
  have hHab : G.Cong H A H B := plane_col h1 h2 h3 h4 h5 h6 h7 cH hFS eFB hS1ab
  have hHac : G.Cong H A H C := plane_col h1 h2 h3 h4 h5 h6 h7 cH hFS eFC hS1ac
  obtain ⟨U, cU, hUH, eUab, eUac⟩ :
      ∃ U, G.Col F S1 U ∧ U ≠ H ∧ G.Cong U A U B ∧ G.Cong U A U C := by
    by_cases e : F = H
    · exact ⟨S1, Or.inl (bet_trivial h3 h4 F S1), by rw [← e]; exact Ne.symm hFS, hS1ab, hS1ac⟩
    · exact ⟨F, Or.inr (Or.inl (bet_trivial h3 h4 S1 F)), e, eFB, eFC⟩
  have hAH : A ≠ H := fun e => nFSA (by rw [e]; exact cH)
  have hBH : B ≠ H := fun e => by rw [← e] at hHab; exact hAB (h3 B A B hHab).symm
  have hCH : C ≠ H := fun e => by rw [← e] at hHac; exact hAC (h3 C A C hHac).symm
  -- ahu, bhu, chu are right angles
  have pA : G.Per A H U := per_symm h1 h2 h3 h4 h5 h6 h7 (fH U cU)
  have pB : G.Per B H U := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8
    (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAH) (out_refl h3 h4 hUH) (out_refl h3 h4 hBH)
      (out_refl h3 h4 hUH) hHab (cong_refl h1 h2 H U) (cong_comm h1 h2 eUab)) pA
  have pC : G.Per C H U := per_of_conga h1 h2 h3 h4 h5 h6 h7 h8
    (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAH) (out_refl h3 h4 hUH) (out_refl h3 h4 hCH)
      (out_refl h3 h4 hUH) hHac (cong_refl h1 h2 H U) (cong_comm h1 h2 eUac)) pA
  -- so the plane is the plane perpendicular to hu at h
  obtain ⟨U', mU⟩ := reflect_exists h1 h2 h4 H U
  have toU : ∀ {Z : P}, G.Per Z H U → G.Cong Z U Z U' := fun {Z} pZ => by
    obtain ⟨U'', m'', e''⟩ := pZ
    rw [reflect_unique h1 h2 h3 h5 m'' mU] at e''; exact e''
  have hUU' : U ≠ U' := by intro e; rw [← e] at mU; exact hUH (h6 U H mU.1)
  have perX : ∀ {Z : P}, G.Cong Z P0 Z Q0 → G.Per Z H U := fun {Z} hZ =>
    ⟨U', mU, plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hB hC (toU pA) (toU pB) (toU pC) nABC hZ⟩
  have hHp : G.Cong H P0 H Q0 :=
    plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hUU' (toU pA) (toU pB) (toU pC) hA hB hC nABC (cong_left_comm h1 h2 mU.2)
  -- the point g of F on fs₁, whose axis runs along fs₁ (§11, §12)
  obtain ⟨⟨G0, cG0, fG0⟩, -⟩ := bolyai_11 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p1
  obtain ⟨NG, cG⟩ : ∃ NG, G.Corr G0 NG A M := by
    rcases fG0 with e | r
    · exact (nFSA (by rw [← e]; exact cG0)).elim
    · exact r
  have cNG : G.Col F S1 NG := omega_on_line h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn p1 cG0 cG.1
  have hGN : G0 ≠ NG := Ne.symm cG.1.2.1
  have cGF : G.Col G0 NG F := col3 h1 h2 h3 h4 h5 h6 h7 h8 hFS cG0 cNG (Or.inr (Or.inl (bet_trivial h3 h4 S1 F)))
  have cGS : G.Col G0 NG S1 := col3 h1 h2 h3 h4 h5 h6 h7 h8 hFS cG0 cNG (Or.inl (bet_trivial h3 h4 F S1))
  have onL : ∀ {V : P}, G.Col G0 NG V → G.Col F S1 V := fun {V} k => col3 h1 h2 h3 h4 h5 h6 h7 h8 hGN cGF cGS k
  have cO : G.Col G0 NG H := col3 h1 h2 h3 h4 h5 h6 h7 h8 hFS cG0 cNG cH
  have fP : ∀ {Z : P}, G.Cong Z P0 Z Q0 → ∀ V, G.Col G0 NG V → G.Per V H Z := fun {Z} hZ V k =>
    per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (perX hZ)) hUH (col3 h1 h2 h3 h4 h5 h6 h7 h8 hFS cH cU (onL k))
  have e12 := bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn cG
  -- a, with the same foot h, is in F of the axis g
  obtain ⟨NA, cA⟩ : ∃ NA, G.Corr A NA G0 NG := by
    rcases (e12 A).1 (Or.inl rfl) with e | r
    · exact (nFSA (by rw [e]; exact cG0)).elim
    · exact r
  refine ⟨H, hHp, fun Z hZ => ⟨fun hZF => bolyai_17 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hS cO (fP hZ) (fP hA)
    ((e12 Z).1 hZF) ((e12 A).1 (Or.inl rfl)), fun eZ => ?_⟩⟩
  have hZH : Z ≠ H := fun e => by
    rw [e] at eZ; exact hAH (h3 H A H (cong_symm h1 h2 eZ)).symm
  obtain ⟨QZ, cZ⟩ := bolyai_17_conv h1 h2 h3 h4 h5 h6 h7 h8 hup hn cA cO (fP hA) (fP hZ) hZH eZ
  exact (e12 Z).2 (Or.inr ⟨QZ, cZ⟩)

/-! ### §19, second half: the limiting perpendicular -/

/-- **Feet move out along a ray**: for x₁ before x₂ on the ray bn (b, q, n not collinear) with
feet k₁, k₂ on the ray bq, k₁ is strictly before k₂.  Otherwise the perpendiculars at k₁ and k₂
would cross (inner Pasch in the triangle b k₁ x₂) — two perpendiculars to one line.
Footprint: A1–A9. -/
theorem feet_mono (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {B Q N X1 X2 K1 K2 : P} (nN : ¬ G.Col B Q N)
    (o1 : G.Out B X1 N) (b12 : G.Bet B X1 X2) (h12 : X1 ≠ X2)
    (oK1 : G.Out B K1 Q) (pK1 : ∀ U, G.Col B Q U → G.Per U K1 X1)
    (oK2 : G.Out B K2 Q) (pK2 : ∀ U, G.Col B Q U → G.Per U K2 X2) :
    G.Bet B K1 K2 ∧ K1 ≠ K2 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have cK1 : G.Col B Q K1 := swap23 (col_of_out h3 h4 h6 h7 oK1)
  have cK2 : G.Col B Q K2 := swap23 (col_of_out h3 h4 h6 h7 oK2)
  have cB : G.Col B Q B := Or.inr (Or.inl (bet_trivial h3 h4 Q B))
  have hX1B : X1 ≠ B := o1.1
  have hX2B : X2 ≠ B := by intro e; rw [e] at b12; exact hX1B (h6 B X1 b12).symm
  have nX1 : ¬ G.Col B Q X1 := fun k =>
    nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1B) (Or.inr (Or.inl (bet_trivial h3 h4 X1 B)))
      (swap23 k) (col_of_out h3 h4 h6 h7 o1))
  have nX2 : ¬ G.Col B Q X2 := fun k =>
    nX1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX2B) (Or.inr (Or.inl (bet_trivial h3 h4 X2 B)))
      (swap23 k) (swap23 (Or.inl b12)))
  have hX1K1 : X1 ≠ K1 := by intro e; rw [e] at nX1; exact nX1 cK1
  have hX2K2 : X2 ≠ K2 := by intro e; rw [e] at nX2; exact nX2 cK2
  have hK1K2 : K1 ≠ K2 := by
    intro e; rw [← e] at pK2
    have k : G.Col X1 X2 K1 :=
      per_per_col h1 h2 h3 h5 h6 h9 (per_symm h1 h2 h3 h4 h5 h6 h7 (pK1 B cB))
        (per_symm h1 h2 h3 h4 h5 h6 h7 (pK2 B cB)) oK1.1
    have cBX1K1 : G.Col B X1 K1 :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 h12 (Or.inr (Or.inr b12))
        (Or.inr (Or.inl (bet_trivial h3 h4 X2 X1))) k
    exact nX1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oK1.1) (Or.inr (Or.inl (bet_trivial h3 h4 K1 B)))
      (col_of_out h3 h4 h6 h7 oK1) (swap23 cBX1K1))
  refine ⟨?_, hK1K2⟩
  rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oK1 (out_symm oK2)).2.2 with b | b
  · exact b
  · exfalso
    obtain ⟨Z, z1, z2⟩ := h7 K1 X2 B K2 X1 (bs b) (bs b12)
    have pa : G.Per Z K1 K2 :=
      per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pK1 K2 cK2)) hX1K1 (Or.inr (Or.inl z2))
    have pb : G.Per Z K2 K1 :=
      per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (pK2 K1 cK1)) hX2K2 (Or.inr (Or.inl (bs z1)))
    exact hK1K2 (per_per_eq h1 h2 h3 h4 h5 h6 h7 pa pb)

/-- **The limiting perpendicular** (Dedekind): if bnq is acute and the perpendicular to bq at
some point y of the ray bq misses the ray bn, there is a point k of the ray bq whose
perpendicular kp (on n's side) is parallel to bn.  The feet on bq of the points of bn move out
with them (`feet_mono`) and stay before y; Dedekind's axiom cuts the ray bq at k after all of
them.  The perpendicular at k misses bn (a point of it would have its foot at k, and points
beyond it feet beyond k); and a ray from k turning towards b crosses the perpendicular at a foot
k' just before k, then the ray bn (Pasch, on whichever side of the foot's point x' it crosses).
Footprint: A1–A9 and A11. -/
theorem limit_perp (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {B Q N Y : P} (nN : ¬ G.Col B Q N)
    (ac : G.Acute N B Q) (oY : G.Out B Y Q) (miss : ∀ X, G.Out B X N → ¬ G.Per B Y X) :
    ∃ K Pp, G.Out B K Q ∧ G.Per B K Pp ∧ G.OS B Q Pp N ∧ G.BolyaiPar K Pp B N := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hBQ : B ≠ Q := ne_of_not_col h3 h4 h6 h7 nN
  have cB : G.Col B Q B := Or.inr (Or.inl (bet_trivial h3 h4 Q B))
  have cQ : G.Col B Q Q := Or.inl (bet_trivial h3 h4 B Q)
  have onL : ∀ {P1 P2 Z : P}, P1 ≠ P2 → G.Col B Q P1 → G.Col B Q P2 → G.Col P1 P2 Z → G.Col B Q Z :=
    fun {P1 P2 Z} h c1 c2 k => col3 h1 h2 h3 h4 h5 h6 h7 h8 h
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ c1 c2 cB) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ c1 c2 cQ) k
  have colOut : ∀ {Z : P}, G.Out B Z Q → G.Col B Q Z := fun o => swap23 (col_of_out h3 h4 h6 h7 o)
  have hNB : N ≠ B := by intro e; rw [e] at nN; exact nN cB
  -- points of the ray bn are off bq
  have offN : ∀ {X : P}, G.Out B X N → ¬ G.Col B Q X := fun {X} o k =>
    nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm o.1) (Or.inr (Or.inl (bet_trivial h3 h4 X B)))
      (swap23 k) (col_of_out h3 h4 h6 h7 o))
  let IsFt : P → P → Prop := fun K X => G.Out B K Q ∧ ∀ U, G.Col B Q U → G.Per U K X
  have footEx : ∀ X, G.Out B X N → ∃ K, IsFt K X := fun X o => by
    obtain ⟨K, oK, -, pK, -⟩ := ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nN ac o
    exact ⟨K, oK, pK⟩
  -- the perpendicular at y meets bq only at y
  have hYB : Y ≠ B := oY.1
  have cY : G.Col B Q Y := colOut oY
  obtain ⟨T, pT, osT⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k : G.Col Y B N =>
    nN (onL (Ne.symm hYB) cB cY (col_swap h3 h4 h6 h7 k)))
  have hTY : T ≠ Y := by
    intro e; rw [e] at osT; obtain ⟨_, -, t⟩ := osT
    exact t.1 (Or.inr (Or.inl (bet_trivial h3 h4 B Y)))
  have perpY : ∀ Z, G.Col Y T Z → G.Per B Y Z := fun Z k =>
    per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pT) hTY k)
  have meetY : ∀ Z, G.Col Y T Z → G.Col B Q Z → Z = Y := fun Z k1 k2 => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 (perpY Z k1)
      (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ cB cY k2) with e | e
    · exact (hYB e.symm).elim
    · exact e
  -- every foot lies strictly before y
  have feetBefore : ∀ X K, G.Out B X N → IsFt K X → G.Bet B K Y ∧ K ≠ Y := fun X K oX iK => by
    have hKY : K ≠ Y := by
      intro e; rw [e] at iK; exact miss X oX (iK.2 B cB)
    refine ⟨?_, hKY⟩
    rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 iK.1 (out_symm oY)).2.2 with b | b
    · exact b
    · exfalso
      have cK : G.Col B Q K := colOut iK.1
      have nYTB : ¬ G.Col Y T B := fun k => hYB.symm (meetY B k cB)
      have nYTK : ¬ G.Col Y T K := fun k => hKY (meetY K k cK)
      have nYTX : ¬ G.Col Y T X := fun k => miss X oX (perpY X k)
      have hXK : X ≠ K := by intro e; rw [e] at oX; exact offN oX cK
      have osXK : G.OS Y T X K := by
        rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nYTX nYTK with ⟨-, -, S, cS, bS⟩ | os
        · exfalso
          have pa : G.Per S Y K :=
            per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (perpY S cS) (Ne.symm hYB)
              (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ cY cB cK))
          have pb : G.Per S K Y :=
            per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (iK.2 Y cY)) hXK
              (Or.inr (Or.inl bS))
          exact hKY (per_per_eq h1 h2 h3 h4 h5 h6 h7 pa pb).symm
        · exact os
      have ts : G.TS Y T K B := ⟨nYTK, nYTB, Y, Or.inr (Or.inl (bet_trivial h3 h4 T Y)), bs b⟩
      obtain ⟨-, -, V, cV, bV⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 ts (os_symm osXK)
      have hVB : V ≠ B := by intro e; rw [e] at cV; exact nYTB cV
      exact miss V (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hVB, oX.1, Or.inl (bs bV)⟩ oX) (perpY V cV)
  -- the Dedekind cut on the segment b y
  let Before : P → Prop := fun K => ∃ X K1, G.Out B X N ∧ IsFt K1 X ∧ G.Bet B K K1
  let Xs : Set P := {K | G.Bet B K Y ∧ Before K}
  let Ys : Set P := {K | G.Bet B K Y ∧ ¬ Before K}
  have order : ∀ x ∈ Xs, ∀ y ∈ Ys, G.Bet B x y := by
    intro x hx y hy
    rcases l5_3 h1 h2 h3 h4 h5 h6 h7 h8 hx.1 hy.1 with b | b
    · exact b
    · obtain ⟨X, K1, oX, iK, bK⟩ := hx.2
      exact (hy.2 ⟨X, K1, oX, iK, bet_exch3 h1 h2 h3 h4 h5 h6 h7 b bK⟩).elim
  obtain ⟨K0, hK0⟩ := h11 Xs Ys ⟨B, order⟩
  obtain ⟨K1, iK1⟩ := footEx N (out_refl h3 h4 hNB)
  have BX : B ∈ Xs := ⟨bet_trivial_left h3 h4 h6 h7 B Y, N, K1, out_refl h3 h4 hNB, iK1,
    bet_trivial_left h3 h4 h6 h7 B K1⟩
  have YY : Y ∈ Ys := ⟨bet_trivial h3 h4 B Y, fun ⟨X, Kx, oX, iX, b⟩ => by
    obtain ⟨b', hne⟩ := feetBefore X Kx oX iX
    exact hne (bet_antisymm h6 h7 (bs b) (bs b'))⟩
  have bBK0Y : G.Bet B K0 Y := hK0 B BX Y YY
  have feetLe : ∀ X Kx, G.Out B X N → IsFt Kx X → G.Bet B Kx K0 := fun X Kx oX iX => by
    have b' := (feetBefore X Kx oX iX).1
    exact bet_inner_trans h3 h4 h6 h7 b' (hK0 Kx ⟨b', X, Kx, oX, iX, bet_trivial h3 h4 B Kx⟩ Y YY)
  have beforeIn : ∀ Pp, G.Bet B Pp K0 → Pp ≠ K0 → Before Pp := fun Pp b hne => by
    by_contra hn
    have hY' : Pp ∈ Ys := ⟨bet_exch3 h1 h2 h3 h4 h5 h6 h7 b bBK0Y, hn⟩
    exact hne (bet_antisymm h6 h7 (bs (hK0 B BX Pp hY')) (bs b))
  have notFoot : ∀ X, G.Out B X N → ¬ IsFt K0 X := fun X oX iX => by
    obtain ⟨X2, b2, e2⟩ := h4 B X B X
    have hX2X : X2 ≠ X := by
      intro e; rw [e] at e2; exact oX.1 (eq_of_cong_null h1 h2 h3 e2).symm
    have oX2 : G.Out B X2 N :=
      out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨fun e => by rw [e] at b2; exact oX.1 (h6 B X b2).symm,
        oX.1, Or.inr b2⟩ oX
    obtain ⟨K2, iK2⟩ := footEx X2 oX2
    obtain ⟨b, hne⟩ := feet_mono h1 h2 h3 h4 h5 h6 h7 h8 h9 nN oX b2 (Ne.symm hX2X) iX.1 iX.2 iK2.1 iK2.2
    exact hne (bet_antisymm h6 h7 (bs (feetLe X2 K2 oX2 iK2)) (bs b))
  have hK0B : K0 ≠ B := by
    intro e
    have b := feetLe N K1 (out_refl h3 h4 hNB) iK1
    rw [e] at b; exact iK1.1.1 (h6 B K1 b).symm
  have oK0 : G.Out B K0 Q := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hK0B, hYB, Or.inl bBK0Y⟩ oY
  have cK0 : G.Col B Q K0 := colOut oK0
  -- the perpendicular at k
  obtain ⟨Pp, pP, osP⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k : G.Col K0 B N =>
    nN (onL hK0B cK0 cB k))
  have nP : ¬ G.Col K0 B Pp := by obtain ⟨_, -, t⟩ := osP; exact t.1
  have hPK : Pp ≠ K0 := by intro e; rw [e] at nP; exact nP (Or.inr (Or.inl (bet_trivial h3 h4 B K0)))
  have osPN : G.OS B Q Pp N :=
    os_symm (os_sub h1 h2 h3 h4 h5 h6 h7 h8 hBQ cK0 cB hK0B osP)
  have perpK : ∀ Z, G.Col K0 Pp Z → ∀ U, G.Col B Q U → G.Per U K0 Z := fun Z k U hU =>
    per_col h1 h2 h3 h4 h5 h6 h7
      (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pP) hPK k))
      (Ne.symm hK0B) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ cK0 cB hU)
  have nBNK : ¬ G.Col B N K0 := fun k => nN (onL (Ne.symm hK0B) cB cK0 (swap23 k))
  refine ⟨K0, Pp, oK0, pP, osPN, nBNK, hPK, ?_, ?_⟩
  · -- the perpendicular at k misses bn
    rintro ⟨V, rK, rB⟩
    rcases rK with e | oV
    · rcases rB with e' | o'
      · exact hK0B (e.symm.trans e')
      · rw [e] at o'; exact offN o' cK0
    · have cV : G.Col K0 Pp V := swap23 (col_of_out h3 h4 h6 h7 oV)
      rcases rB with e' | o'
      · rw [e'] at cV
        rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pP (col_rot (col_rot cV)) with e | e
        · exact hK0B e.symm
        · exact hPK e
      · exact notFoot V o' ⟨oK0, perpK V cV⟩
  · -- every ray from k turning towards b meets bn
    intro Z inZ noZ
    obtain ⟨-, -, -, W, bW, hW⟩ := id inZ
    rcases hW with e | oW
    · rw [e] at bW; exact (nP (Or.inr (Or.inr (bs bW)))).elim
    by_cases hWB : W = B
    · rw [hWB] at oW; exact ⟨B, Or.inr oW, Or.inl rfl⟩
    have hPB : Pp ≠ B := by intro e; rw [e] at nP; exact nP (Or.inl (bet_trivial h3 h4 K0 B))
    have oBW : G.Out B W Pp := ⟨hWB, hPB, Or.inl bW⟩
    have osW : G.OS B Q W N := os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osPN) cB (out_symm oBW))
    have nW : ¬ G.Col B Q W := by obtain ⟨_, t, -⟩ := osW; exact t.1
    have hWK : W ≠ K0 := by intro e; rw [e] at nW; exact nW cK0
    -- the angle b k w is acute
    have noW : ¬ G.Out K0 W Pp := fun o => noZ (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oW) o)
    have ltW : G.LtA B K0 W B K0 Pp :=
      lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8
        ⟨Ne.symm hK0B, hPK, hWK, W, bW, Or.inr (out_refl h3 h4 hWK)⟩ noW
    have acW : G.Acute W K0 B :=
      ⟨B, K0, Pp, pP, Ne.symm hK0B, hPK, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hWK (Ne.symm hK0B)) ltW⟩
    have nKBW : ¬ G.Col K0 B W := fun k => nW (onL hK0B cK0 cB k)
    obtain ⟨Kw, oKw, cKw, pKw, -⟩ :=
      ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nKBW acW (out_refl h3 h4 hWK)
    have cKwQ : G.Col B Q Kw := onL hK0B cK0 cB cKw
    have hKwK : Kw ≠ K0 := oKw.1
    have hWKw : W ≠ Kw := by intro e; rw [e] at nW; exact nW cKwQ
    -- a foot k' strictly between kw and k
    obtain ⟨m, mm⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 Kw K0
    have hmK : m ≠ K0 := by intro e; rw [e] at mm; exact hKwK (h3 Kw K0 K0 mm.2)
    have oKm : G.Out K0 m B := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hmK, hKwK, Or.inl (bs mm.1)⟩ oKw
    obtain ⟨X', K', oX', iK', bK', hK'Kw, hK'K0⟩ : ∃ X' K', G.Out B X' N ∧ IsFt K' X' ∧
        G.Bet Kw K' K0 ∧ K' ≠ Kw ∧ K' ≠ K0 := by
      rcases oKm.2.2 with b | b
      · obtain ⟨X', K', oX', iK', bmK'⟩ := beforeIn m (bs b) hmK
        have bK'K0 := feetLe X' K' oX' iK'
        have hK'K0 : K' ≠ K0 := fun e => notFoot X' oX' (by rw [← e]; exact iK')
        have bmK'K0 : G.Bet m K' K0 := bs (bet_inner_trans h3 h4 h6 h7 (bs bK'K0) (bs bmK'))
        refine ⟨X', K', oX', iK', bet_exch2 h1 h2 h3 h4 h5 h6 h7 mm.1 bmK'K0, fun e => ?_, hK'K0⟩
        rw [e] at bmK'K0
        have e2 : m = Kw := bet_antisymm h6 h7 bmK'K0 mm.1
        rw [e2] at mm; exact hKwK (eq_of_cong_null h1 h2 h3 mm.2)
      · have bK1K0 := feetLe N K1 (out_refl h3 h4 hNB) iK1
        have hK1K0 : K1 ≠ K0 := fun e => notFoot N (out_refl h3 h4 hNB) (by rw [← e]; exact iK1)
        have hK1B : K1 ≠ B := iK1.1.1
        have bK0K1Kw : G.Bet K0 K1 Kw :=
          bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs bK1K0) b) (bs mm.1)
        refine ⟨N, K1, out_refl h3 h4 hNB, iK1, bs bK0K1Kw, fun e => ?_, hK1K0⟩
        have bK0BKw : G.Bet K0 B Kw := bet_exch3 h1 h2 h3 h4 h5 h6 h7 b (bs mm.1)
        rw [e] at bK1K0
        exact hK1B (e.trans (bet_antisymm h6 h7 bK1K0 (bs bK0BKw)).symm)
    have cK' : G.Col B Q K' := colOut iK'.1
    have bBK'K0 : G.Bet B K' K0 := feetLe X' K' oX' iK'
    have hX'K' : X' ≠ K' := by intro e; rw [e] at oX'; exact offN oX' cK'
    have nX' : ¬ G.Col B Q X' := offN oX'
    -- the perpendicular k'x' meets bq only at k', and never the perpendicular kw w
    have meetK' : ∀ Zz, G.Col K' X' Zz → G.Col B Q Zz → Zz = K' := fun Zz k1 k2 => by
      rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 (iK'.2 Zz k2) (col_rot (col_rot k1)) with e | e
      · exact e
      · exact (hX'K' e).elim
    have noMeetW : ∀ Tt, G.Col K' X' Tt → G.Col Kw W Tt → False := fun Tt k1 k2 => by
      have pa : G.Per Tt K' Kw :=
        per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 (iK'.2 Kw cKwQ)) hX'K' k1
      have pb : G.Per Tt Kw K' :=
        per_col h1 h2 h3 h4 h5 h6 h7
          (per_symm h1 h2 h3 h4 h5 h6 h7 (pKw K' (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ cK0 cB cK'))) hWKw k2
      exact hK'Kw (per_per_eq h1 h2 h3 h4 h5 h6 h7 pa pb)
    have nK0 : ¬ G.Col K' X' K0 := fun k => hK'K0 (meetK' K0 k cK0).symm
    have nKw : ¬ G.Col K' X' Kw := fun k => hK'Kw (meetK' Kw k cKwQ).symm
    have nWl : ¬ G.Col K' X' W := fun k => noMeetW W k (Or.inl (bet_trivial h3 h4 Kw W))
    have tsK : G.TS K' X' Kw K0 := ⟨nKw, nK0, K', Or.inr (Or.inl (bet_trivial h3 h4 X' K')), bK'⟩
    have osKwW : G.OS K' X' Kw W := by
      rcases ts_or_os h1 h2 h3 h4 h5 h6 h7 h8 h9 nKw nWl with ⟨-, -, Tt, cT, bT⟩ | os
      · exact (noMeetW Tt cT (Or.inr (Or.inl (bs bT)))).elim
      · exact os
    obtain ⟨-, -, W', cW', bW'⟩ := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tsK osKwW
    have hW'K' : W' ≠ K' := by
      intro e; rw [e] at bW'
      exact nW (onL hK'K0 cK' cK0 (Or.inr (Or.inr bW')))
    have hW'K0 : W' ≠ K0 := by intro e; rw [e] at cW'; exact nK0 cW'
    have oW'W : G.Out K0 W' W := ⟨hW'K0, hWK, Or.inl (bs bW')⟩
    have offW' : ¬ G.Col B Q W' := fun k => hW'K' (meetK' W' cW' k)
    -- w' and x' lie on one ray from k'
    have os1 : G.OS B Q N W := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osPN) cB (out_symm oBW)
    have os2 : G.OS B Q W X' := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm os1) cB (out_symm oX')
    have os3 : G.OS B Q X' W' := os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm os2) cK0 (out_symm oW'W)
    have oKWX : G.Out K' W' X' := by
      rcases bet_or_out h3 h4 h6 h7 hW'K' hX'K' (col_rot (col_rot cW')) with b | o
      · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 ⟨offW', nX', K', cK', b⟩ (os_symm os3)).elim
      · exact o
    rcases oKWX.2.2 with b | b
    · -- w' before x': the line k w' crosses bx'
      have nBX'K' : ¬ G.Col B X' K' := fun k =>
        nX' (onL (Ne.symm iK'.1.1) cB cK' (swap23 k))
      obtain ⟨V, bV1, bV2⟩ := outer_pasch h1 h2 h3 h4 h5 h6 h7 h8 (A := B) (B := X') (C := K')
        (Pp := K0) (Q := W') nBX'K' bBK'K0 (bs b)
      have hVB : V ≠ B := by
        intro e; rw [e] at bV2
        exact offW' (onL hK0B cK0 cB (Or.inr (Or.inl (bs bV2))))
      have hVK0 : V ≠ K0 := by
        intro e; rw [e] at bV1
        exact nX' (onL (Ne.symm hK0B) cB cK0 (Or.inl bV1))
      have oV : G.Out B V N := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hVB, oX'.1, Or.inl bV1⟩ oX'
      have oVZ : G.Out K0 V Z :=
        out_trans h1 h2 h3 h4 h5 h6 h7 h8
          (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨hW'K0, hVK0, Or.inl bV2⟩) oW'W) oW
      exact ⟨V, Or.inr oVZ, Or.inr oV⟩
    · -- x' before w': the ray bx' crosses k w'
      have nK0W'K' : ¬ G.Col K0 W' K' := fun k =>
        offW' (onL (Ne.symm hK'K0) cK0 cK' (swap23 k))
      obtain ⟨V, bV1, bV2⟩ := outer_pasch h1 h2 h3 h4 h5 h6 h7 h8 (A := K0) (B := W') (C := K')
        (Pp := B) (Q := X') nK0W'K' (bs bBK'K0) (bs b)
      have hVB : V ≠ B := by
        intro e; rw [e] at bV1
        exact offW' (onL hK0B cK0 cB (Or.inl bV1))
      have hVK0 : V ≠ K0 := by
        intro e; rw [e] at bV2
        exact nX' (onL (Ne.symm hK0B) cB cK0 (Or.inr (Or.inl (bs bV2))))
      have oV : G.Out B V N :=
        out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm ⟨oX'.1, hVB, Or.inl bV2⟩) oX'
      have oVZ : G.Out K0 V Z :=
        out_trans h1 h2 h3 h4 h5 h6 h7 h8
          (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hVK0, hW'K0, Or.inl bV1⟩ oW'W) oW
      exact ⟨V, Or.inr oVZ, Or.inr oV⟩

/-- A line reflection keeps parallelism: the mirror images of bn ∥ am are parallel.
Footprint: A1–A8. -/
theorem reflectL_bolyai_par (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {U V B N A M B' N' A' M' : P} (hUV : U ≠ V)
    (rB : G.ReflectL U V B B') (rN : G.ReflectL U V N N') (rA : G.ReflectL U V A A')
    (rM : G.ReflectL U V M M') (h : G.BolyaiPar B N A M) : G.BolyaiPar B' N' A' M' := by
  have sy : ∀ {X X' : P}, G.ReflectL U V X X' → G.ReflectL U V X' X := fun r =>
    reflectL_symm h1 h2 h3 h4 h6 h7 r
  have ne : ∀ {X X' Y Y' : P}, G.ReflectL U V X X' → G.ReflectL U V Y Y' → X ≠ Y → X' ≠ Y' :=
    fun {X X' Y Y'} rX rY hXY e => by
      have c := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rX rY
      rw [e] at c
      exact hXY (h3 X Y Y' c)
  have onray : ∀ {O O' R R' Z Z' : P}, G.ReflectL U V O O' → G.ReflectL U V R R' →
      G.ReflectL U V Z Z' → G.OnRay O R Z → G.OnRay O' R' Z' :=
    fun {O O' R R' Z Z'} rO rR rZ k => by
      rcases k with e | o
      · rw [e] at rZ; exact Or.inl (reflectL_unique h1 h2 h3 h4 h5 h6 h7 rZ rO)
      · exact Or.inr (reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hUV rO rZ rR o)
  have inang : ∀ {Pp Pp' A0 A0' O O' C0 C0' : P}, G.ReflectL U V Pp Pp' →
      G.ReflectL U V A0 A0' → G.ReflectL U V O O' → G.ReflectL U V C0 C0' →
      G.InAngle Pp A0 O C0 → G.InAngle Pp' A0' O' C0' :=
    fun {Pp Pp' A0 A0' O O' C0 C0'} rP rA0 rO rC0 k => by
      obtain ⟨hA0, hC0, hP, X, bX, hX⟩ := k
      obtain ⟨X', rX⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V X
      refine ⟨ne rA0 rO hA0, ne rC0 rO hC0, ne rP rO hP, X',
        reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV rA0 rX rC0 bX, ?_⟩
      rcases hX with e | o
      · rw [e] at rX; exact Or.inl (reflectL_unique h1 h2 h3 h4 h5 h6 h7 rX rO)
      · exact Or.inr (reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hUV rO rX rP o)
  obtain ⟨nB, hNB, nomeet, rays⟩ := h
  refine ⟨fun k => nB (reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hUV (sy rA) (sy rM) (sy rB) k),
    ne rN rB hNB, ?_, ?_⟩
  · rintro ⟨X, x1, x2⟩
    obtain ⟨Y, rX⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V X
    exact nomeet ⟨Y, onray (sy rB) (sy rN) rX x1, onray (sy rA) (sy rM) rX x2⟩
  · intro Pp hin hno
    obtain ⟨Q, rP⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V Pp
    obtain ⟨X, x1, x2⟩ := rays Q (inang rP (sy rA) (sy rB) (sy rN) hin)
      (fun o => hno (reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hUV rB (sy rP) rN o))
    obtain ⟨X', rX⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V X
    exact ⟨X', onray rB (sy rP) rX x1, onray rA rM rX x2⟩

/-! ### §17: F slides onto itself

A line reflection `ReflectL U V` needs no dimension axiom: in space it is the half-turn about
the line uv, a motion (`reflectL_exists`, `reflectL_unique`, `l10_10`).  It carries rays, angles
and parallels along; the half-turn about the perpendicular bisector of ab in the plane of am and
b swaps a and b, takes am to bn, and so takes F onto itself. -/

/-- A line reflection keeps points apart.  Footprint: A1–A8. -/
theorem reflectL_ne (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V X X' Y Y' : P} (hUV : U ≠ V) (rX : G.ReflectL U V X X')
    (rY : G.ReflectL U V Y Y') (hXY : X ≠ Y) : X' ≠ Y' := by
  intro e
  have c := l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rX rY
  rw [e] at c
  exact hXY (h3 X Y Y' c)

/-- An angle and its mirror image are equal.  Footprint: A1–A8. -/
theorem reflectL_conga_img (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {U V A A' B B' C C' : P} (hUV : U ≠ V)
    (rA : G.ReflectL U V A A') (rB : G.ReflectL U V B B') (rC : G.ReflectL U V C C')
    (hA : A ≠ B) (hC : C ≠ B) : G.CongA A B C A' B' C' :=
  l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hA) (out_refl h3 h4 hC)
    (out_refl h3 h4 (reflectL_ne h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rB hA))
    (out_refl h3 h4 (reflectL_ne h1 h2 h3 h4 h5 h6 h7 h8 hUV rC rB hC))
    (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rA) (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rC)
    (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rC)

/-- A line reflection keeps equal angles equal.  Footprint: A1–A8. -/
theorem reflectL_conga (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V A A' B B' C C' D D' E E' F F' : P} (hUV : U ≠ V)
    (rA : G.ReflectL U V A A') (rB : G.ReflectL U V B B') (rC : G.ReflectL U V C C')
    (rD : G.ReflectL U V D D') (rE : G.ReflectL U V E E') (rF : G.ReflectL U V F F')
    (h : G.CongA A B C D E F) : G.CongA A' B' C' D' E' F' :=
  conga_trans h1 h2 h3 h4 h5 h6 h7 h8
    (conga_symm h1 h2 (reflectL_conga_img h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rB rC h.1 h.2.1))
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 h
      (reflectL_conga_img h1 h2 h3 h4 h5 h6 h7 h8 hUV rD rE rF h.2.2.1 h.2.2.2.1))

/-- A line reflection keeps opposite sides of a line.  Footprint: A1–A8. -/
theorem reflectL_ts (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V K K' L L' X X' Y Y' : P} (hUV : U ≠ V)
    (rK : G.ReflectL U V K K') (rL : G.ReflectL U V L L') (rX : G.ReflectL U V X X')
    (rY : G.ReflectL U V Y Y') (h : G.TS K L X Y) : G.TS K' L' X' Y' := by
  have sy : ∀ {Z Z' : P}, G.ReflectL U V Z Z' → G.ReflectL U V Z' Z := fun r =>
    reflectL_symm h1 h2 h3 h4 h6 h7 r
  obtain ⟨nX, nY, T, cT, bT⟩ := h
  obtain ⟨T', rT⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V T
  exact ⟨fun k => nX (reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hUV (sy rK) (sy rL) (sy rX) k),
    fun k => nY (reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hUV (sy rK) (sy rL) (sy rY) k), T',
    reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hUV rK rL rT cT,
    reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV rX rT rY bT⟩

/-- A line reflection keeps the same side of a line.  Footprint: A1–A8. -/
theorem reflectL_os (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V K K' L L' X X' Y Y' : P} (hUV : U ≠ V)
    (rK : G.ReflectL U V K K') (rL : G.ReflectL U V L L') (rX : G.ReflectL U V X X')
    (rY : G.ReflectL U V Y Y') (h : G.OS K L X Y) : G.OS K' L' X' Y' := by
  obtain ⟨C, t1, t2⟩ := h
  obtain ⟨C', rC⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V C
  exact ⟨C', reflectL_ts h1 h2 h3 h4 h5 h6 h7 h8 hUV rK rL rX rC t1,
    reflectL_ts h1 h2 h3 h4 h5 h6 h7 h8 hUV rK rL rY rC t2⟩

/-- A line reflection keeps corresponding parallels corresponding.  Footprint: A1–A8. -/
theorem reflectL_corr (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {U V B B' N N' A A' M M' : P} (hUV : U ≠ V)
    (rB : G.ReflectL U V B B') (rN : G.ReflectL U V N N') (rA : G.ReflectL U V A A')
    (rM : G.ReflectL U V M M') (h : G.Corr B N A M) : G.Corr B' N' A' M' :=
  ⟨reflectL_bolyai_par h1 h2 h3 h4 h5 h6 h7 h8 hUV rB rN rA rM h.1,
    reflectL_conga h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rB rN rB rA rM h.2⟩

/-- Parallel to a ray means parallel to every ray it contains or extends (any m' with am' = am
as rays).  Footprint: A1–A8. -/
theorem bolyai_par_tgt_out (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {B N A M M' : P} (h : G.BolyaiPar B N A M)
    (o : G.Out A M M') : G.BolyaiPar B N A M' := by
  obtain ⟨nB, hNB, nomeet, rays⟩ := h
  have fw : ∀ Z, G.OnRay A M Z → G.OnRay A M' Z := fun Z k =>
    k.elim Or.inl (fun oZ => Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oZ o))
  have bw : ∀ Z, G.OnRay A M' Z → G.OnRay A M Z := fun Z k =>
    k.elim Or.inl (fun oZ => Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oZ (out_symm o)))
  refine ⟨fun k => nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm o.2.1)
      (Or.inr (Or.inl (bet_trivial h3 h4 M' A))) (col_of_out h3 h4 h6 h7 (out_symm o)) k),
    hNB, fun ⟨X, x1, x2⟩ => nomeet ⟨X, x1, bw X x2⟩, fun Pp hin hno => ?_⟩
  obtain ⟨X, x1, x2⟩ := rays Pp hin hno
  exact ⟨X, x1, fw X x2⟩

/-- **The half-turn that swaps two corresponding points**: for bn ≏ am, the half-turn about the
perpendicular dx to ab at its midpoint, in the plane of am and b (`corr_bisector`), takes a to b
and every point x of the ray am to a point of the ray bn.  It keeps x's side of ab, so the image
m' of m is on m's side, and abm' ≡ bam ≡ abn puts it on bn (`conga_os_out3`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_halfturn (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N : P} (hB : G.Corr B N A M) :
    ∃ U V, U ≠ V ∧ G.ReflectL U V A B ∧
      ∀ X X', G.Out A X M → G.ReflectL U V X X' → G.Out B X' N := by
  have sy : ∀ {U V Z Z' : P}, G.ReflectL U V Z Z' → G.ReflectL U V Z' Z := fun r =>
    reflectL_symm h1 h2 h3 h4 h6 h7 r
  have hAB : A ≠ B := by
    intro e; apply hB.1.1; rw [← e]; exact Or.inr (Or.inl (bet_trivial h3 h4 M A))
  obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  obtain ⟨D, Xd, -, -, eD, eX, pDX, mD⟩ :=
    corr_bisector h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA0 hM0 hB0 hB
  have hDX : D ≠ Xd := Ne.symm pDX.2.1
  have rA : G.ReflectL D Xd A B :=
    ⟨D, Or.inr (Or.inl (bet_trivial h3 h4 Xd D)), mD, fun W hW =>
      l4_17 h1 h2 h3 h4 h5 h6 h7 hW hDX eD eX⟩
  have rB : G.ReflectL D Xd B A := sy rA
  have rX : G.ReflectL D Xd Xd Xd :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inl (bet_trivial h3 h4 D Xd))
  obtain ⟨M', rM⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 D Xd M
  -- m' lies on m's side of ab
  obtain ⟨nADX, osD⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 pDX
  have osXM : G.OS A B Xd M :=
    os_sub h1 h2 h3 h4 h5 h6 h7 h8 hAB (Or.inr (Or.inl (bet_trivial h3 h4 B A)))
      (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 mD.1))) (ne_of_not_col h3 h4 h6 h7 nADX) osD
  have osXM' : G.OS A B Xd M' :=
    os_swap h3 h4 h6 h7 (reflectL_os h1 h2 h3 h4 h5 h6 h7 h8 hDX rA rB rX rM osXM)
  obtain ⟨-, osN⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hB.1
  have osNM' : G.OS A B N M' :=
    os_trans h1 h2 h3 h4 h5 h6 h7 h8 osN (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osXM) osXM')
  -- abm' ≡ bam ≡ abn
  have hMA : M ≠ A := by
    intro e; apply hB.1.1; rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 B A))
  have ang : G.CongA A B N A B M' :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 hB.2
      (reflectL_conga_img h1 h2 h3 h4 h5 h6 h7 h8 hDX rB rA rM (Ne.symm hAB) hMA)
  have oNM' : G.Out B N M' :=
    conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn ang (os_swap h3 h4 h6 h7 osNM')
  exact ⟨D, Xd, hDX, rA, fun X X' o r => out_trans h1 h2 h3 h4 h5 h6 h7 h8
    (reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hDX rA r rM o) (out_symm oNM')⟩

/-- **Bolyai, Appendix §17, F slides onto itself** ("ita sibi congruere poterit, ut a in b
cadat"): if b is a point of F (bn ≏ am), the half-turn about the perpendicular dx to ab at its
midpoint, in the plane of am and b (`corr_bisector`), takes a to b and F onto F.  It is a motion
of space (`ReflectL`: unique, `reflectL_unique`; distance-keeping, `l10_10`).  Proof: it keeps
x on the side of ab where m lies, so the image m' of m lies there too; it takes the angle bam to
abm' ≡ abn, so bm' is the ray bn (`conga_os_out3`).  A point x ≏ a of F goes to x' ≏ b on bn
(`reflectL_corr`), which by §12 is in F (`bolyai_12`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_17_slide (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N : P} (hB : G.Corr B N A M) :
    ∃ U V, U ≠ V ∧ G.ReflectL U V A B ∧
      ∀ X X', G.ReflectL U V X X' → (G.FSurf A M X ↔ G.FSurf A M X') := by
  have sy : ∀ {U V Z Z' : P}, G.ReflectL U V Z Z' → G.ReflectL U V Z' Z := fun r =>
    reflectL_symm h1 h2 h3 h4 h6 h7 r
  have hMA : M ≠ A := by
    intro e; apply hB.1.1; rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 B A))
  obtain ⟨D, Xd, hDX, rA, hOut⟩ := corr_halfturn h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB
  obtain ⟨M', rM⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 D Xd M
  have oNM' : G.Out B N M' := out_symm (hOut M M' (out_refl h3 h4 hMA) rM)
  have e12 := bolyai_12 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB
  have fwd : ∀ X X', G.ReflectL D Xd X X' → G.FSurf A M X → G.FSurf A M X' := by
    intro X X' r hX
    rcases hX with e | ⟨R, c⟩
    · rw [e] at r
      rw [reflectL_unique h1 h2 h3 h4 h5 h6 h7 r rA]
      exact Or.inr ⟨N, hB⟩
    · obtain ⟨R', rR⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 D Xd R
      have c' : G.Corr X' R' B M' := reflectL_corr h1 h2 h3 h4 h5 h6 h7 h8 hDX r rR rA rM c
      have hBX : B ≠ X' := c'.2.1
      have hRX : R' ≠ X' := c'.2.2.1
      have hXB : X' ≠ B := c'.2.2.2.1
      exact (e12 X').2 (Or.inr ⟨R', bolyai_par_tgt_out h1 h2 h3 h4 h5 h6 h7 h8 c'.1 (out_symm oNM'),
        conga_out h1 h2 h3 h4 h5 h6 h7 h8 c'.2 (out_refl h3 h4 hBX) (out_refl h3 h4 hRX)
          (out_refl h3 h4 hXB) oNM'⟩)
  exact ⟨D, Xd, hDX, rA, fun X X' r => ⟨fwd X X' r, fwd X' X (sy r)⟩⟩

/-- **Bolyai, Appendix §19, second half, planar step** (bq inside tbn meets L): if the angle
nbq is acute and one perpendicular to bq misses the ray bn, then the ray bq carries a point
c ≠ b corresponding to b.  The limiting perpendicular kp at k (`limit_perp`) is parallel to bn.
The reflection in kp sends b to the point c of bq with k the midpoint of bc and bn to a ray cr;
it carries kp ∥ bn to kp ∥ cr and the angle cbn to bcr; §7 (`bolyai_7`) then gives cr ∥ bn.
In the plane of bn and bq, c is the point of L on bq.  No S needed here: S enters only to
supply a perpendicular that misses (Hilbert's common parallel, not yet done).  Footprint: A1–A9 and A11. -/
theorem perp_miss_corr (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {B Q N Y : P} (nN : ¬ G.Col B Q N)
    (ac : G.Acute N B Q) (oY : G.Out B Y Q) (miss : ∀ X, G.Out B X N → ¬ G.Per B Y X) :
    ∃ C R, G.Out B C Q ∧ G.Corr C R B N := by
  obtain ⟨K, Pp, oK, pK, -, par⟩ := limit_perp h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nN ac oY miss
  have hKB : K ≠ B := oK.1
  have hPK : Pp ≠ K := par.2.1
  have hKP : K ≠ Pp := Ne.symm hPK
  have hNB : N ≠ B := by
    intro e; rw [e] at nN; exact nN (Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
  obtain ⟨C, mC⟩ := reflect_exists h1 h2 h4 K B
  have bBKC : G.Bet B K C := mC.1
  have hCB : C ≠ B := by
    intro e; rw [e] at bBKC; exact hKB (h6 B K bBKC).symm
  have pPKB : G.Per Pp K B := per_symm h1 h2 h3 h4 h5 h6 h7 pK
  have rB : G.ReflectL K Pp B C :=
    ⟨K, Or.inr (Or.inl (bet_trivial h3 h4 Pp K)), mC, fun W hW => by
      obtain ⟨C', m', e'⟩ := per_col h1 h2 h3 h4 h5 h6 h7 pPKB hPK hW
      rw [reflect_unique h1 h2 h3 h5 m' mC] at e'
      exact e'⟩
  have rC : G.ReflectL K Pp C B := reflectL_symm h1 h2 h3 h4 h6 h7 rB
  have rK : G.ReflectL K Pp K K :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr (Or.inl (bet_trivial h3 h4 Pp K)))
  have rP : G.ReflectL K Pp Pp Pp :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inl (bet_trivial h3 h4 K Pp))
  obtain ⟨R, rN⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 K Pp N
  have par' : G.BolyaiPar K Pp C R :=
    reflectL_bolyai_par h1 h2 h3 h4 h5 h6 h7 h8 hKP rK rP rB rN par
  have nCRB : ¬ G.Col C R B := fun k =>
    par'.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hCB (Or.inr (Or.inl (bet_trivial h3 h4 B C)))
      (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (Or.inr (Or.inl bBKC)))
  have par2 : G.BolyaiPar C R B N :=
    bolyai_7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 par')
      (bolyai_par_symm h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 par) nCRB
  have ang : G.CongA B C R C B N :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hCB)) (out_refl h3 h4 par2.2.1)
      (out_refl h3 h4 hCB) (out_refl h3 h4 hNB)
      (cong_right_comm h1 h2 (cong_refl h1 h2 C B))
      (cong_symm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hKP rB rN))
      (cong_symm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hKP rC rN))
  exact ⟨C, R, out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hCB, hKB, Or.inr bBKC⟩ oK, par2, ang⟩

/-! ### Angle addition (towards §19 in S: the defect of a triangle)

For §19 in S the defect of a triangle is doubled until it would exceed 2R (Legendre's
argument).  That needs sums of angles.  `SumA` adds two angles that together are at most a
straight angle: the second is laid off along the second arm of the first, on the far side, and
the first arm and the new arm span the sum. -/

/-- abc + def = ghi: some j has c inside the angle abj, cbj ≡ def and abj ≡ ghi.  (Sums up to
a straight angle; that is all the triangle arguments need.) -/
abbrev SumA (G : Tarski P) (A B C D E F G0 H I : P) : Prop :=
  ∃ J, G.InAngle C A B J ∧ G.CongA C B J D E F ∧ G.CongA A B J G0 H I

/-- Equal angles are both proper or both degenerate: if def is proper, so is any angle equal to
it.  Footprint: A1–A8. -/
theorem ncol_of_conga (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F : P} (h : G.CongA A B C D E F)
    (n : ¬ G.Col E D F) : ¬ G.Col B A C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hs := conga_symm h1 h2 h
  intro k
  rcases k with b | b | b
  · exact n (col_of_out h3 h4 h6 h7
      (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 hs ⟨h.1, h.2.1, Or.inl b⟩))
  · exact n (col_of_out h3 h4 h6 h7
      (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 hs ⟨h.1, h.2.1, Or.inr (bs b)⟩))
  · exact n (Or.inr (Or.inr (bs (conga_bet h1 h2 h3 h4 h5 h6 h7 h8 h (bs b)))))

/-- If the ray bc is inside the angle abj (a and j off the line bc), then a and j are on
opposite sides of bc.  Footprint: A3, A4, A6, A7. -/
theorem inangle_ts (h3 : G.A3) (h4 : G.A4) (h6 : G.A6) (h7 : G.A7) {A B C J : P}
    (nA : ¬ G.Col B C A) (nJ : ¬ G.Col B C J) (h : G.InAngle C A B J) : G.TS B C A J := by
  obtain ⟨-, -, -, X, bX, hX⟩ := h
  refine ⟨nA, nJ, X, ?_, bX⟩
  rcases hX with e | o
  · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 C B))
  · exact col_of_out h3 h4 h6 h7 (out_symm o)

/-- **The sum exists** when it is less than a straight angle: if def is smaller than the
supplement cba' of abc, lay def off along bc on the far side from a.  The sum abj is proper.
Footprint: A1–A8. -/
theorem sumA_exists (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F A' : P} (nC : ¬ G.Col B A C)
    (hA : G.Bet A B A') (hA'B : A' ≠ B) (lt : G.LtA D E F C B A') :
    ∃ J, G.InAngle C A B J ∧ G.CongA C B J D E F ∧ ¬ G.Col B A J := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hBA : B ≠ A := ne_of_not_col h3 h4 h6 h7 nC
  have hBA' : B ≠ A' := Ne.symm hA'B
  obtain ⟨J, inJ, noJ, cJ⟩ := lt
  have cJ' : G.CongA C B J D E F := conga_symm h1 h2 cJ
  have cBA'B : G.Col B A' B := Or.inr (Or.inl (bet_trivial h3 h4 A' B))
  have cBA'A' : G.Col B A' A' := Or.inl (bet_trivial h3 h4 B A')
  have cBA'A : G.Col B A' A := Or.inr (Or.inr hA)
  -- j is off the line ba'
  have nBA'J : ¬ G.Col B A' J := by
    intro k
    obtain ⟨-, -, hJB, X, bX, hX⟩ := inJ
    rcases hX with e | o
    · rw [e] at bX
      exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBA' cBA'B cBA'A (Or.inr (Or.inr bX)))
    · have cBJX : G.Col B J X := col_of_out h3 h4 h6 h7 (out_symm o)
      have cBJB : G.Col B J B := Or.inr (Or.inl (bet_trivial h3 h4 J B))
      have cX : G.Col B A' X := col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hJB) cBJB (swap23 k) cBJX
      by_cases hXA' : X = A'
      · rw [hXA'] at o; exact noJ (out_symm o)
      · have hA'X : A' ≠ X := Ne.symm hXA'
        have k1 : G.Col A' X B := col_rot cX
        have k2 : G.Col A' X C := Or.inl (bs bX)
        have k3 : G.Col A' X A := col3 h1 h2 h3 h4 h5 h6 h7 h8 hBA' cBA'A' cX cBA'A
        exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hA'X k1 k3 k2)
  refine ⟨J, inangle_supp h1 h2 h3 h4 h5 h6 h7 h8 nBA'J (inangle_symm h3 h4 h6 h7 inJ) (bs hA)
    (Ne.symm hBA), cJ', fun k => nBA'J ?_⟩
  exact col3 h1 h2 h3 h4 h5 h6 h7 h8 hBA (Or.inr (Or.inl (bet_trivial h3 h4 A B)))
    (Or.inr (Or.inr (bs hA))) k

/-- **The sum is unique** (up to equal angles): two rays j, j' laid off along bc beyond it at
the angle def are on the same side of bc, hence the same ray.  Footprint: A1–A9. -/
theorem sumA_unique (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I G1 H1 I1 : P}
    (nC : ¬ G.Col B A C) (nF : ¬ G.Col E D F) (s : G.SumA A B C D E F G0 H I)
    (s' : G.SumA A B C D E F G1 H1 I1) : G.CongA G0 H I G1 H1 I1 := by
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  obtain ⟨J', inJ', cJ', gJ'⟩ := s'
  have nJ : ¬ G.Col B C J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ nF
  have nJ' : ¬ G.Col B C J' := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ' nF
  have nA : ¬ G.Col B C A := fun k => nC (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have t := inangle_ts h3 h4 h6 h7 nA nJ inJ
  have t' := inangle_ts h3 h4 h6 h7 nA nJ' inJ'
  have os : G.OS B C J J' := ⟨A, ts_symm h3 h4 h6 h7 t, ts_symm h3 h4 h6 h7 t'⟩
  have o : G.Out B J J' :=
    conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cJ (conga_symm h1 h2 cJ')) os
  have hAB : A ≠ B := inJ.1
  have hJB : J ≠ B := inJ.2.1
  have c : G.CongA A B J A B J' :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hAB hJB)
      (out_refl h3 h4 hAB) (out_refl h3 h4 hJB) (out_refl h3 h4 hAB) (out_symm o)
  exact conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 gJ) (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c gJ')

/-- The second summand may be replaced by an equal angle.  Footprint: A1–A8. -/
theorem sumA_conga_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F D' E' F' G0 H I : P} (s : G.SumA A B C D E F G0 H I)
    (c : G.CongA D E F D' E' F') : G.SumA A B C D' E' F' G0 H I := by
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  exact ⟨J, inJ, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cJ c, gJ⟩

/-- A ray inside an angle splits it into two summands.  Footprint: A1–A8. -/
theorem sumA_of_inangle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C J : P} (h : G.InAngle C A B J) : G.SumA A B C C B J A B J :=
  ⟨J, h, conga_refl h1 h2 h3 h4 h5 h6 h7 h8 h.2.2.1 h.2.1, conga_refl h1 h2 h3 h4 h5 h6 h7 h8 h.1 h.2.1⟩

/-- **A sum of proper angles exceeds each summand**: abc < ghi when abc + def = ghi with def
and ghi proper.  Footprint: A1–A8. -/
theorem sumA_lta (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F G0 H I : P} (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I)
    (s : G.SumA A B C D E F G0 H I) : G.LtA A B C G0 H I := by
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  have nJ : ¬ G.Col B C J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ nF
  have nAJ : ¬ G.Col B A J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ nI
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nAJ
    (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inJ (fun o => nJ (col_of_out h3 h4 h6 h7 o))) gJ

/-- **Equal parts make equal wholes** (SST 11.22a, Euclid's "equals added to equals"): if c is
strictly inside abj and c' inside a'b'j', with abc ≡ a'b'c' and cbj ≡ c'b'j', then
abj ≡ a'b'j'.  Proof: mark ba, bx (x where aj crosses bc), bj on the primed arms as d₀, x', f₀,
and extend d₀x' by xj to f₁.  The five-segment axiom gives b'f₁ ≡ bj; f₁ and f₀ are on the same
side of b'c' (both opposite d₀) and make equal angles there, so f₁ = f₀ (11.21), and segment
addition gives d₀f₀ ≡ aj.  Footprint: A1–A9. -/
theorem conga_add (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C J A' B' C' J' : P}
    (nA : ¬ G.Col B C A) (nJ : ¬ G.Col B C J) (nAJ : ¬ G.Col B A J)
    (in1 : G.InAngle C A B J) (in2 : G.InAngle C' A' B' J')
    (c1 : G.CongA A B C A' B' C') (c2 : G.CongA C B J C' B' J') : G.CongA A B J A' B' J' := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nA' : ¬ G.Col B' C' A' := fun k =>
    ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c1) (fun k' => nA (swap23 k'))
      (swap23 k)
  have nJ' : ¬ G.Col B' C' J' := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c2) nJ
  obtain ⟨hAB, hJB, hCB, X, bAXJ, hX⟩ := in1
  have hA'B' : A' ≠ B' := in2.1
  have hJ'B' : J' ≠ B' := in2.2.1
  have hC'B' : C' ≠ B' := in2.2.2.1
  have oX : G.Out B X C := by
    rcases hX with e | o
    · rw [e] at bAXJ; exact (nAJ (Or.inr (Or.inr (bs bAXJ)))).elim
    · exact o
  have hXB : X ≠ B := oX.1
  have hAX : A ≠ X := fun e => nA (by rw [← e] at oX; exact col_of_out h3 h4 h6 h7 (out_symm oX))
  have hXJ : X ≠ J := fun e => nJ (by rw [e] at oX; exact col_of_out h3 h4 h6 h7 (out_symm oX))
  obtain ⟨D0, oD0, eD0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hA'B' (Ne.symm hAB)
  obtain ⟨X', oX', eX'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hC'B' (Ne.symm hXB)
  obtain ⟨F0, oF0, eF0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hJ'B' (Ne.symm hJB)
  have eAX : G.Cong A X D0 X' :=
    c1.2.2.2.2 A X D0 X' (out_refl h3 h4 hAB) oX oD0 oX' (cs eD0) (cs eX')
  have eXJ : G.Cong X J X' F0 :=
    c2.2.2.2.2 X J X' F0 oX (out_refl h3 h4 hJB) oX' oF0 (cs eX') (cs eF0)
  obtain ⟨F1, bF1, eF1⟩ := h4 D0 X' X J
  have eJF1 : G.Cong J B F1 B' :=
    h5 A X J B D0 X' F1 B' hAX bAXJ bF1 eAX (cs eF1) (cong_comm h1 h2 (cs eD0))
      (cong_comm h1 h2 (cs eX'))
  have eAJ : G.Cong A J D0 F1 := seg_add h1 h2 h3 h4 h5 bAXJ bF1 eAX (cs eF1)
  -- f₁ = f₀
  have eBF : G.Cong B' F0 B' F1 := cong_trans h1 h2 eF0 (cong_comm h1 h2 eJF1)
  have eXF : G.Cong X' F0 X' F1 := cong_trans h1 h2 (cs eXJ) (cs eF1)
  have hX'B' : X' ≠ B' := oX'.1
  have hF0B' : F0 ≠ B' := oF0.1
  have hF1B' : F1 ≠ B' := fun e => hF0B' (by rw [e] at eBF; exact (h3 B' F0 B' eBF).symm)
  have hX'F1 : X' ≠ F1 := fun e => hXJ (by rw [← e] at eF1; exact h3 X J X' (cs eF1))
  have cAng : G.CongA X' B' F0 X' B' F1 :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hX'B') (out_refl h3 h4 hF0B')
      (out_refl h3 h4 hX'B') (out_refl h3 h4 hF1B') (cong_refl h1 h2 B' X') eBF eXF
  have cAng' : G.CongA C' B' F0 C' B' F1 :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 cAng (out_symm oX') (out_refl h3 h4 hF0B')
      (out_symm oX') (out_refl h3 h4 hF1B')
  have cB'C'B' : G.Col B' C' B' := Or.inr (Or.inl (bet_trivial h3 h4 C' B'))
  have cB'C'C' : G.Col B' C' C' := Or.inl (bet_trivial h3 h4 B' C')
  have cX' : G.Col B' C' X' := col_of_out h3 h4 h6 h7 (out_symm oX')
  have t0 : G.TS B' C' A' J' := inangle_ts h3 h4 h6 h7 nA' nJ' in2
  have t1 : G.TS B' C' D0 J' := l9_5 h1 h2 h3 h4 h5 h6 h7 h8 t0 cB'C'B' (out_symm oD0)
  have t2 : G.TS B' C' F0 D0 :=
    l9_5 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 t1) cB'C'B' (out_symm oF0)
  have nD0 : ¬ G.Col B' C' D0 := t2.2.1
  have nF1 : ¬ G.Col B' C' F1 := by
    intro k
    have hB'C' : B' ≠ C' := Ne.symm hC'B'
    have k1 : G.Col X' F1 B' := col3 h1 h2 h3 h4 h5 h6 h7 h8 hB'C' cX' k cB'C'B'
    have k2 : G.Col X' F1 C' := col3 h1 h2 h3 h4 h5 h6 h7 h8 hB'C' cX' k cB'C'C'
    have k3 : G.Col X' F1 D0 := Or.inr (Or.inr bF1)
    exact nD0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hX'F1 k1 k2 k3)
  have t3 : G.TS B' C' D0 F1 := ⟨nD0, nF1, X', cX', bF1⟩
  have osF : G.OS B' C' F0 F1 := ⟨D0, t2, ts_symm h3 h4 h6 h7 t3⟩
  have oF : G.Out B' F0 F1 := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cAng' osF
  have eqF : F0 = F1 := out_cong_eq h1 h2 h3 h4 h5 h6 h7 oF eBF
  rw [← eqF] at eAJ
  exact l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAB) (out_refl h3 h4 hJB) oD0 oF0
    (cs eD0) (cs eF0) eAJ

/-- **The first summand may be replaced by an equal angle.**  Copy the sum abj onto b'a' on c's
side, to a'b'j'.  On the copy mark d₀, f₀ at the distances ba, bj and transfer the point x where
aj crosses bc to x' on d₀f₀ (4.5); then b'x' ≡ bx (4.2), so a'b'x' ≡ abc ≡ a'b'c', and x' is on
c's side, so it lies on the ray b'c' (11.21): c' is inside a'b'j', and c'b'j' ≡ cbj.
Footprint: A1–A9. -/
theorem sumA_conga_left (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I A' B' C' : P}
    (nC : ¬ G.Col B A C) (nI : ¬ G.Col H G0 I)
    (s : G.SumA A B C D E F G0 H I) (c : G.CongA A B C A' B' C') :
    G.SumA A' B' C' D E F G0 H I := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  have nAJ : ¬ G.Col B A J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ nI
  have nA' : ¬ G.Col B' A' C' := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c) nC
  have hA'B' : A' ≠ B' := c.2.2.1
  have hC'B' : C' ≠ B' := c.2.2.2.1
  obtain ⟨J', gJ', osJ⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 nAJ hA'B' nA'
  have hJ'B' : J' ≠ B' := gJ'.2.2.2.1
  obtain ⟨hAB, hJB, hCB, X, bAXJ, hX⟩ := inJ
  have oX : G.Out B X C := by
    rcases hX with e | o
    · rw [e] at bAXJ; exact (nAJ (Or.inr (Or.inr (bs bAXJ)))).elim
    · exact o
  have hXB : X ≠ B := oX.1
  have hAX : A ≠ X := fun e =>
    nC (by rw [← e] at oX; exact col_of_out h3 h4 h6 h7 oX)
  obtain ⟨D0, oD0, eD0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hA'B' (Ne.symm hAB)
  obtain ⟨F0, oF0, eF0⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hJ'B' (Ne.symm hJB)
  have eAJ : G.Cong A J D0 F0 :=
    gJ'.2.2.2.2 A J D0 F0 (out_refl h3 h4 hAB) (out_refl h3 h4 hJB) oD0 oF0 (cs eD0) (cs eF0)
  obtain ⟨X', bX', e3⟩ := transfer h1 h2 h3 h4 h5 h6 h7 h8 bAXJ eAJ
  have eBX : G.Cong X B X' B' :=
    ifsc h1 h2 h3 h4 h5 h6 h7 bAXJ bX' eAJ e3.2.2 (cong_comm h1 h2 (cs eD0))
      (cong_comm h1 h2 (cs eF0))
  have hX'B' : X' ≠ B' := fun e => hXB (by rw [e] at eBX; exact h3 X B B' eBX)
  have hX'D0 : X' ≠ D0 := fun e => hAX (by rw [e] at e3; exact h3 A X D0 e3.1)
  -- a'b'x' ≡ a'b'c'
  have c1 : G.CongA A B X A' B' X' :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hAB) (out_refl h3 h4 hXB) oD0
      (out_refl h3 h4 hX'B') (cs eD0) (cong_comm h1 h2 eBX) e3.1
  have c2 : G.CongA A B X A' B' C' :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 c (out_refl h3 h4 hAB) oX (out_refl h3 h4 hA'B')
      (out_refl h3 h4 hC'B')
  have cc : G.CongA A' B' X' A' B' C' := conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c1) c2
  -- x' is on c's side of b'a'
  have cB'A'B' : G.Col B' A' B' := Or.inr (Or.inl (bet_trivial h3 h4 A' B'))
  have cD0 : G.Col B' A' D0 := col_of_out h3 h4 h6 h7 (out_symm oD0)
  have osF : G.OS B' A' C' F0 :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osJ) cB'A'B' (out_symm oF0)
  have nF0 : ¬ G.Col B' A' F0 := by obtain ⟨Z, -, t⟩ := osF; exact t.1
  have hF0D0 : F0 ≠ D0 := fun e => nF0 (by rw [e]; exact cD0)
  have osX : G.OS B' A' C' X' :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 osF cD0 ⟨hF0D0, hX'D0, Or.inr bX'⟩
  have oX' : G.Out B' X' C' := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cc (os_symm osX)
  -- c' is inside a'b'j'
  have nD0F0 : ¬ G.Col B' D0 F0 := fun k =>
    nF0 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oD0.1) (Or.inr (Or.inl (bet_trivial h3 h4 D0 B')))
      (col_of_out h3 h4 h6 h7 oD0) k)
  have in0 : G.InAngle C' D0 B' F0 := ⟨oD0.1, oF0.1, hC'B', X', bX', Or.inr oX'⟩
  have in1 : G.InAngle C' A' B' F0 := inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nD0F0 in0 oD0
  have in2 : G.InAngle C' A' B' J' := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nF0 in1 oF0
  have c3 : G.CongA C B J C' B' J' :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 oX (out_refl h3 h4 hJB) oX' oF0 (cong_comm h1 h2 eBX)
      (cs eF0) e3.2.2
  exact ⟨J', in2, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 c3) cJ,
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 gJ') gJ⟩

/-- **Angle addition is commutative**: read the figure of abc + def = ghi from the other arm.
Footprint: A1–A9. -/
theorem sumA_comm (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I : P}
    (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I)
    (s : G.SumA A B C D E F G0 H I) : G.SumA D E F A B C G0 H I := by
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  have nCJ : ¬ G.Col B C J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ nF
  have hAB : A ≠ B := inJ.1
  have hCB : C ≠ B := inJ.2.2.1
  have s' : G.SumA J B C A B C G0 H I :=
    ⟨A, inangle_symm h3 h4 h6 h7 inJ, conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hCB hAB,
      conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 gJ)
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 gJ.2.2.2.1 gJ.2.2.1)⟩
  have cJ' : G.CongA J B C D E F :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 cJ)
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 cJ.2.2.2.1 cJ.2.2.1)
  exact sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9
    (fun k => nCJ (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))) nI s' cJ'

/-- The inner ray of an angle may be replaced by any point of it.  Footprint: A1–A8. -/
theorem inangle_out_inner (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C Pp Pp' : P} (h : G.InAngle Pp A B C)
    (o : G.Out B Pp Pp') : G.InAngle Pp' A B C := by
  obtain ⟨hA, hC, -, X, bX, hX⟩ := h
  refine ⟨hA, hC, o.2.1, X, bX, ?_⟩
  rcases hX with e | oX
  · exact Or.inl e
  · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oX o)

/-- **Order of four rays**: if p is inside abc and c is inside abj (c not on bj), then c is
inside pbj — the rays go ba, bp, bc, bj.  Cut ba…bj by the segment aj at x (on bc) and
ba…bx at y (on bp), and apply `inangle_between`.  Footprint: A1–A8. -/
theorem inangle_order (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C J Pp : P} (nC : ¬ G.Col B A C) (nJ : ¬ G.Col B A J)
    (nCJ : ¬ G.Out B C J) (hP : G.InAngle Pp A B C) (hC : G.InAngle C A B J) :
    G.InAngle C Pp B J := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨hAB, hJB, -, X, bAXJ, hX⟩ := hC
  have oX : G.Out B X C := by
    rcases hX with e | o
    · rw [e] at bAXJ; exact (nJ (Or.inr (Or.inr (bs bAXJ)))).elim
    · exact o
  have hXB : X ≠ B := oX.1
  have nX : ¬ G.Col B A X := fun k =>
    nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXB) (Or.inr (Or.inl (bet_trivial h3 h4 X B)))
      (swap23 k) (col_of_out h3 h4 h6 h7 oX))
  obtain ⟨-, -, -, Y, bAYX, hY⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nC hP (out_symm oX)
  have oY : G.Out B Y Pp := by
    rcases hY with e | o
    · rw [e] at bAYX; exact (nX (Or.inr (Or.inr (bs bAYX)))).elim
    · exact o
  have inX : G.InAngle X A B J := ⟨hAB, hJB, hXB, X, bAXJ, Or.inr (out_refl h3 h4 hXB)⟩
  have noXJ : ¬ G.Out B X J := fun o =>
    nCJ (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oX) o)
  have t : G.InAngle X Y B J := inangle_between h1 h2 h3 h4 h5 h6 h7 h8 nX nJ bAYX inX noXJ
  have nYJ : ¬ G.Col B Y J := by
    intro k
    have bAYJ : G.Bet A Y J := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bAYX bAXJ
    by_cases hYJ : Y = J
    · rw [hYJ] at bAYX
      have eJX : J = X := bet_antisymm h6 h7 (bs bAXJ) (bs bAYX)
      exact noXJ (by rw [← eJX]; exact out_refl h3 h4 hJB)
    · exact nJ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hYJ (col_rot k) (Or.inr (Or.inr bAYJ))
        (Or.inl (bet_trivial h3 h4 Y J)))
  exact inangle_out_inner h1 h2 h3 h4 h5 h6 h7 h8
    (inangle_out h1 h2 h3 h4 h5 h6 h7 h8 nYJ t oY) oX

/-- The same order read from the other arm: if p is inside abj and k is inside pbj (p not on
ba), then p is inside abk.  Footprint: A1–A8. -/
theorem inangle_order_left (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B J Pp K : P} (nP : ¬ G.Col B J Pp)
    (nA : ¬ G.Col B J A) (nPA : ¬ G.Out B Pp A) (hP : G.InAngle Pp A B J)
    (hK : G.InAngle K Pp B J) : G.InAngle Pp A B K :=
  inangle_symm h3 h4 h6 h7 (inangle_order h1 h2 h3 h4 h5 h6 h7 h8 nP nA nPA
    (inangle_symm h3 h4 h6 h7 hK) (inangle_symm h3 h4 h6 h7 hP))

/-- A ray strictly inside a proper angle abc (not on bc) is off the line bc.
Footprint: A1–A8. -/
theorem inangle_ncol (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C Pp : P} (nC : ¬ G.Col B A C) (h : G.InAngle Pp A B C)
    (no : ¬ G.Out B Pp C) : ¬ G.Col B C Pp := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨-, -, hPB, X, bX, hX⟩ := h
  intro k
  rcases hX with e | oX
  · rw [e] at bX; exact nC (Or.inr (Or.inr (bs bX)))
  · have cX : G.Col B C X :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hPB) (Or.inr (Or.inl (bet_trivial h3 h4 Pp B)))
        (swap23 k) (col_of_out h3 h4 h6 h7 (out_symm oX))
    by_cases hXC : X = C
    · rw [hXC] at oX; exact no (out_symm oX)
    · exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXC (col_swap h3 h4 h6 h7 (col_rot cX))
        (Or.inr (Or.inr bX)) (Or.inl (bet_trivial h3 h4 X C)))

/-- **Sums grow with the first summand**: if abc < a'b'c', then abc + def < a'b'c' + def.
In the figure of a'b'c' + def = a'b'j', let p inside a'b'c' carry abc.  Then c' is inside
pb'j' (`inangle_order`), so def ≡ c'b'j' < pb'j' and def can be laid off inside pb'j' as pb'k;
abc + def ≡ a'b'p + pb'k = a'b'k < a'b'j'.  Footprint: A1–A9. -/
theorem sumA_lta_left (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I A' B' C' G1 H1 I1 : P}
    (nC : ¬ G.Col B A C) (nC' : ¬ G.Col B' A' C') (nF : ¬ G.Col E D F)
    (nI : ¬ G.Col H G0 I) (nI1 : ¬ G.Col H1 G1 I1)
    (s : G.SumA A B C D E F G0 H I) (s' : G.SumA A' B' C' D E F G1 H1 I1)
    (lt : G.LtA A B C A' B' C') : G.LtA G0 H I G1 H1 I1 := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨J', in', cJ', gJ'⟩ := s'
  obtain ⟨Pp, inP, noP, cP⟩ := lt
  have nCJ' : ¬ G.Col B' C' J' := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ' nF
  have nAJ' : ¬ G.Col B' A' J' := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ' nI1
  have nAP : ¬ G.Col B' A' Pp := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP) nC
  have noCJ : ¬ G.Out B' C' J' := fun o => nCJ' (col_of_out h3 h4 h6 h7 o)
  have hA'B' : A' ≠ B' := in'.1
  have hPB' : Pp ≠ B' := inP.2.2.1
  -- the rays go b'a', b'p, b'c', b'j'
  have t : G.InAngle C' Pp B' J' := inangle_order h1 h2 h3 h4 h5 h6 h7 h8 nC' nAJ' noCJ inP in'
  have inPJ : G.InAngle Pp A' B' J' := inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nC' in' inP
  have l12 : G.LtA A' B' Pp A' B' J' :=
    lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nC' nAJ' (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inP noP)
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 in' noCJ)
  have noPJ : ¬ G.Out B' Pp J' := fun o =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nAJ' l12
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hA'B' hPB')
        (out_refl h3 h4 hA'B') (out_refl h3 h4 hPB') (out_refl h3 h4 hA'B') (out_symm o))
  have nPJ : ¬ G.Col B' J' Pp := inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 nAJ' inPJ noPJ
  -- def < p b' j'
  have l3 : G.LtA J' B' C' J' B' Pp :=
    lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 (inangle_symm h3 h4 h6 h7 t) (fun o => noP (out_symm o))
  have l4 : G.LtA D E F Pp B' J' :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cJ')
      (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 in'.2.2.1 in'.2.1)
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nPJ l3
          (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 in'.2.1 hPB')))
  obtain ⟨K, inK, noK, cK⟩ := l4
  -- abc + def ≡ a'b'k
  have inPK : G.InAngle Pp A' B' K :=
    inangle_order_left h1 h2 h3 h4 h5 h6 h7 h8 nPJ (fun k => nAJ' (swap23 k))
      (fun o => nAP (col_of_out h3 h4 h6 h7 (out_symm o))) inPJ inK
  have s1 : G.SumA A' B' Pp D E F A' B' K :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inPK)
      (conga_symm h1 h2 cK)
  have s0 : G.SumA A' B' Pp D E F G0 H I := sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nC nI s cP
  have cu : G.CongA G0 H I A' B' K := sumA_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 nAP nF s0 s1
  -- a'b'k < a'b'j'
  have inKJ : G.InAngle K A' B' J' :=
    inangle_symm h3 h4 h6 h7 (inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nPJ
      (inangle_symm h3 h4 h6 h7 inPJ) (inangle_symm h3 h4 h6 h7 inK))
  exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nAJ'
    (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cu (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inKJ noK)) gJ'

/-- **A smaller second summand**: if abc + def = ghi and d'e'f' < def (proper), then
abc + d'e'f' exists, is a proper angle abk, and is smaller than ghi.  Lay d'e'f' off inside cbj
from bc; k is on j's side of bc, so on the far side from a, and inside abj.
Footprint: A1–A8. -/
theorem sumA_lta_right_ex (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {A B C D E F G0 H I D' E' F' : P}
    (nC : ¬ G.Col B A C) (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I) (nF' : ¬ G.Col E' D' F')
    (s : G.SumA A B C D E F G0 H I) (lt : G.LtA D' E' F' D E F) :
    ∃ K, G.SumA A B C D' E' F' A B K ∧ G.LtA A B K G0 H I ∧ ¬ G.Col B A K := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  obtain ⟨J, inJ, cJ, gJ⟩ := s
  have nCJ : ¬ G.Col B C J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ nF
  have nAJ : ¬ G.Col B A J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ nI
  have lt' : G.LtA D' E' F' C B J :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nF lt (conga_symm h1 h2 cJ)
  obtain ⟨K, inK, noK, cK⟩ := lt'
  have nCK : ¬ G.Col B C K := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cK) nF'
  have inCK : G.InAngle C A B K :=
    inangle_order_left h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nCJ (swap23 k)) (fun k => nAJ (swap23 k))
      (fun o => nC (col_of_out h3 h4 h6 h7 (out_symm o))) inJ inK
  have s1 : G.SumA A B C D' E' F' A B K :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inCK)
      (conga_symm h1 h2 cK)
  have inKJ : G.InAngle K A B J :=
    inangle_symm h3 h4 h6 h7 (inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nCJ (swap23 k))
      (inangle_symm h3 h4 h6 h7 inJ) (inangle_symm h3 h4 h6 h7 inK))
  have lt2 : G.LtA A B K G0 H I :=
    lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nAJ (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inKJ noK) gJ
  -- abk is proper: a and k are on opposite sides of bc, and k is inside abj
  have nA : ¬ G.Col B C A := fun k => nC (swap23 k)
  have tJ : G.TS B C A J := inangle_ts h3 h4 h6 h7 nA nCJ inJ
  have osK : G.OS B C K J := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nCJ inK nCK
  have tK : G.TS B C K A := l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 (ts_symm h3 h4 h6 h7 tJ) (os_symm osK)
  have nAK : ¬ G.Col B A K := by
    intro k
    obtain ⟨-, -, T, cT, bKTA⟩ := tK
    have hKA : K ≠ A := by
      intro e; rw [e] at bKTA
      have eAT : A = T := h6 A T bKTA
      rw [← eAT] at cT; exact nA cT
    have cBAT : G.Col B A T :=
      col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hKA) (col_rot k)
        (Or.inr (Or.inl (bet_trivial h3 h4 K A))) (Or.inr (Or.inl bKTA))
    have hTB : T = B := by
      by_contra hTB
      exact nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hTB) (Or.inr (Or.inl (bet_trivial h3 h4 T B)))
        (swap23 cBAT) (swap23 cT))
    rw [hTB] at bKTA
    have hKB : K ≠ B := inK.2.2.1
    obtain ⟨-, -, -, X, bAXJ, hX⟩ := inKJ
    rcases hX with e | oX
    · rw [e] at bAXJ; exact nAJ (Or.inr (Or.inr (bs bAXJ)))
    · have cX : G.Col B A X :=
        col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hKB) (Or.inr (Or.inl (bet_trivial h3 h4 K B)))
          (swap23 k) (col_of_out h3 h4 h6 h7 (out_symm oX))
      by_cases hXA : X = A
      · rw [hXA] at oX
        rcases oX.2.2 with b | b
        · exact oX.1 (bet_antisymm h6 h7 (bs bKTA) b)
        · exact hKB (bet_antisymm h6 h7 bKTA b)
      · exact nAJ (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXA) (col_rot cX)
          (Or.inr (Or.inl (bet_trivial h3 h4 X A))) (Or.inl bAXJ))
  exact ⟨K, s1, lt2, nAK⟩

/-- **The Archimedean property for angles, in doubling form**: angles at b measured from the arm
bu by points of the crossbar uv.  A set of such points that contains a proper angle and, with
each proper angle ubz, contains an angle at least 2·ubz, is impossible.  Dedekind's axiom gives
the supremum z* of the set; bisect ubz* at m.  Some member z lies beyond m, and then
ubz* = 2·ubm < 2·ubz, which is at most the largest member — but no member lies beyond z*.
Footprint: A1–A9 and A11. -/
theorem angle_dbl_bound (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {U B V Z0 : P}
    (nV : ¬ G.Col B U V) (S : Set P) (hS : ∀ Z ∈ S, G.Bet U Z V) (hZ0 : Z0 ∈ S) (hZ0U : Z0 ≠ U)
    (dbl : ∀ Z ∈ S, Z ≠ U → ∃ Z' W, Z' ∈ S ∧ G.Bet U W Z' ∧ W ≠ U ∧ G.SumA U B Z U B Z U B W) :
    False := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hBU : B ≠ U := ne_of_not_col h3 h4 h6 h7 nV
  have hUB : U ≠ B := Ne.symm hBU
  have hUV : U ≠ V := fun e => nV (by rw [e]; exact Or.inl (bet_trivial h3 h4 B V))
  have nc : ∀ X, G.Bet U X V → X ≠ U → ¬ G.Col B U X := fun X b hXU k =>
    nV (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXU) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 X U))) (Or.inl b))
  have nc2 : ∀ X Y, G.Bet U X V → G.Bet U Y V → X ≠ Y → ¬ G.Col B X Y :=
    fun X Y bX bY hXY k => by
      have cX : G.Col U V X := Or.inr (Or.inl (bs bX))
      have cY : G.Col U V Y := Or.inr (Or.inl (bs bY))
      have k1 : G.Col X Y U :=
        col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV cX cY (Or.inr (Or.inl (bet_trivial h3 h4 V U)))
      have k2 : G.Col X Y V := col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV cX cY (Or.inl (bet_trivial h3 h4 U V))
      exact nV (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY (col_rot k) k1 k2)
  have neB : ∀ X, G.Bet U X V → X ≠ U → X ≠ B := fun X b hXU e =>
    nc X b hXU (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 U B)))
  -- the supremum
  obtain ⟨Zs, hZs⟩ := h11 S {y | ∀ Z ∈ S, G.Bet U Z y} ⟨U, fun x hx y hy => hy x hx⟩
  have hVY : V ∈ {y | ∀ Z ∈ S, G.Bet U Z y} := fun Z hZ => hS Z hZ
  have below : ∀ Z ∈ S, G.Bet U Z Zs := fun Z hZ =>
    bet_inner_trans h3 h4 h6 h7 (hS Z hZ) (hZs Z hZ V hVY)
  have bUZsV : G.Bet U Zs V :=
    bs (bet_exch3 h1 h2 h3 h4 h5 h6 h7 (bs (hZs Z0 hZ0 V hVY)) (bs (hS Z0 hZ0)))
  have hZsU : Zs ≠ U := fun e => hZ0U (by
    have b := below Z0 hZ0
    rw [e] at b; exact (h6 U Z0 b).symm)
  have nZs : ¬ G.Col B U Zs := nc Zs bUZsV hZsU
  -- bisect u b z*
  obtain ⟨K, C', oC', mK, hKB, rK, -⟩ :=
    bisect_refl h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nZs (col_swap h3 h4 h6 h7 k))
  have hC'B : C' ≠ B := oC'.1
  obtain ⟨-, -, -, eR⟩ := rK
  have e1 : G.Cong B U B C' := eR B (Or.inr (Or.inl (bet_trivial h3 h4 K B)))
  have e2 : G.Cong K U K C' := eR K (Or.inl (bet_trivial h3 h4 B K))
  have c0 : G.CongA U B K C' B K :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hUB) (out_refl h3 h4 hKB)
      (out_refl h3 h4 hC'B) (out_refl h3 h4 hKB) e1 (cong_refl h1 h2 B K) (cong_comm h1 h2 e2)
  have nUC' : ¬ G.Col B U C' := fun k =>
    nZs (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hC'B) (Or.inr (Or.inl (bet_trivial h3 h4 C' B)))
      (col_swap h3 h4 h6 h7 (col_rot (col_rot k))) (col_of_out h3 h4 h6 h7 oC'))
  have inK0 : G.InAngle K U B C' := ⟨hUB, hC'B, hKB, K, mK.1, Or.inr (out_refl h3 h4 hKB)⟩
  obtain ⟨-, -, -, M, bUMZs, hM⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nUC' inK0 oC'
  have oM : G.Out B M K := by
    rcases hM with e | o
    · rw [e] at bUMZs; exact (nZs (Or.inr (Or.inr (bs bUMZs)))).elim
    · exact o
  have cMZ : G.CongA M B Zs U B M := by
    have c1 : G.CongA K B C' U B K :=
      conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_comm h1 h2 (conga_symm h1 h2 c0))
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hKB hUB)
    exact conga_out h1 h2 h3 h4 h5 h6 h7 h8 c1 oM (out_symm oC') (out_refl h3 h4 hUB) oM
  have hZsB : Zs ≠ B := neB Zs bUZsV hZsU
  have hMU : M ≠ U := fun e => by
    rw [e] at cMZ
    exact nZs (col_of_out h3 h4 h6 h7
      (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cMZ (out_refl h3 h4 hUB)))
  have hMZs : M ≠ Zs := fun e => by
    rw [e] at cMZ
    exact nZs (col_of_out h3 h4 h6 h7
      (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cMZ) (out_refl h3 h4 hZsB)))
  have bUMV : G.Bet U M V := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bUMZs bUZsV
  have hMB : M ≠ B := neB M bUMV hMU
  have sBis : G.SumA U B M U B M U B Zs :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8
      (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8
        ⟨hUB, hZsB, hMB, M, bUMZs, Or.inr (out_refl h3 h4 hMB)⟩) cMZ
  -- some member lies beyond m
  obtain ⟨Z, hZ, nZM⟩ : ∃ Z ∈ S, ¬ G.Bet U Z M := by
    by_contra hc
    have hMY : M ∈ {y | ∀ Z ∈ S, G.Bet U Z y} := fun Z hZ => by
      by_contra hb; exact hc ⟨Z, hZ, hb⟩
    have b1 : G.Bet Z0 Zs M := hZs Z0 hZ0 M hMY
    have b2 : G.Bet Z0 M Zs := bet_trans_right h3 h4 h6 h7 (hMY Z0 hZ0) bUMZs
    exact hMZs (bet_antisymm h6 h7 (bs b1) (bs b2))
  have bUMZ : G.Bet U M Z := (l5_3 h1 h2 h3 h4 h5 h6 h7 h8 bUMZs (below Z hZ)).resolve_right nZM
  have hZM : Z ≠ M := fun e => nZM (by rw [e]; exact bet_trivial h3 h4 U M)
  have hZU : Z ≠ U := fun e => hMU (by rw [e] at bUMZ; exact (h6 U M bUMZ).symm)
  have bUZV : G.Bet U Z V := hS Z hZ
  have hZB : Z ≠ B := neB Z bUZV hZU
  obtain ⟨Z', W, hZ', bUWZ', hWU, sW⟩ := dbl Z hZ hZU
  have bUWZs : G.Bet U W Zs := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bUWZ' (below Z' hZ')
  have bUWV : G.Bet U W V := bet_exch3 h1 h2 h3 h4 h5 h6 h7 bUWZs bUZsV
  have hWB : W ≠ B := neB W bUWV hWU
  have nM := nc M bUMV hMU
  have nZ := nc Z bUZV hZU
  have nW := nc W bUWV hWU
  -- ubm < ubz
  have ltMZ : G.LtA U B M U B Z :=
    lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨hUB, hZB, hMB, M, bUMZ, Or.inr (out_refl h3 h4 hMB)⟩
      (fun o => nc2 M Z bUMV bUZV (Ne.symm hZM) (col_of_out h3 h4 h6 h7 o))
  -- z* = m + m < z + m < z + z ≤ w
  obtain ⟨K1, sZM, ltK1, nK1⟩ :=
    sumA_lta_right_ex h1 h2 h3 h4 h5 h6 h7 h8 nZ nZ nW nM sW ltMZ
  have lt1 : G.LtA U B Zs U B K1 :=
    sumA_lta_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nM nZ nM nZs nK1 sBis sZM ltMZ
  have lt2 : G.LtA U B Zs U B W := lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nK1 nW lt1 ltK1
  by_cases hWZs : W = Zs
  · rw [hWZs] at lt2; exact lta_irrefl h1 h2 h3 h4 h5 h6 h7 h8 h9 nZs lt2
  · exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nW nZs
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨hUB, hZsB, hWB, W, bUWZs, Or.inr (out_refl h3 h4 hWB)⟩
        (fun o => nc2 W Zs bUWV bUZsV hWZs (col_of_out h3 h4 h6 h7 o))) lt2

/-- **Angle addition is associative**: if abc + def = ghi, ghi + jkl = mno and def + jkl = pqr
(all proper), then abc + pqr = mno.  Build (a + b) + c in one figure at b: the rays go ba, bc, bj,
bk; bj is inside cbk (`inangle_order`), so cbk = def + jkl ≡ pqr, and abk = abc + cbk.
Footprint: A1–A9. -/
theorem sumA_assoc (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9)
    {A B C D E F G0 H I J0 K0 L M N O P0 Q R : P}
    (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I) (nL : ¬ G.Col K0 J0 L) (nO : ¬ G.Col N M O)
    (s1 : G.SumA A B C D E F G0 H I) (s2 : G.SumA G0 H I J0 K0 L M N O)
    (s3 : G.SumA D E F J0 K0 L P0 Q R) : G.SumA A B C P0 Q R M N O := by
  obtain ⟨J, inJ, cJ, gJ⟩ := s1
  obtain ⟨K, inK, cK, gK⟩ :=
    sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nI nO s2 (conga_symm h1 h2 gJ)
  have nAJ : ¬ G.Col B A J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ nI
  have nCJ : ¬ G.Col B C J := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cJ nF
  have nJK : ¬ G.Col B J K := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 cK nL
  have nAK : ¬ G.Col B A K := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gK nO
  have hAB : A ≠ B := inJ.1
  have hCB : C ≠ B := inJ.2.2.1
  have noCJ : ¬ G.Out B C J := fun o => nCJ (col_of_out h3 h4 h6 h7 o)
  have noJK : ¬ G.Out B J K := fun o => nJK (col_of_out h3 h4 h6 h7 o)
  -- bc is strictly inside abk, and bj inside cbk
  have inC : G.InAngle C A B K := inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nAJ inK inJ
  have l12 : G.LtA A B C A B K :=
    lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nAJ nAK (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inJ noCJ)
      (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inK noJK)
  have noCK : ¬ G.Out B C K := fun o =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nAK l12
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hAB hCB)
        (out_refl h3 h4 hAB) (out_refl h3 h4 hCB) (out_refl h3 h4 hAB) (out_symm o))
  have nCK : ¬ G.Col B C K := fun k =>
    inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 nAK inC noCK (col_swap h3 h4 h6 h7 (col_rot (col_rot k)))
  have t : G.InAngle J C B K := inangle_order h1 h2 h3 h4 h5 h6 h7 h8 nAJ nAK noJK inJ inK
  -- cbk = def + jkl ≡ pqr
  have s4 : G.SumA D E F J0 K0 L C B K :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8
      (sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nCJ nCK
        (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 t) cJ) cK
  have cu : G.CongA P0 Q R C B K := sumA_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nL s3 s4
  exact ⟨K, inC, conga_symm h1 h2 cu, gK⟩

/-! ### Saccheri–Legendre for right triangles -/

/-- **The hinge theorem** (Euclid I.24): if ab ≡ de and ac ≡ df but the angle edf is smaller than
bac, then ef < bc.  Lay edf off inside bac as bap₁ with ap₁ ≡ ac, so ef ≡ bp₁.  The bisector of
the isosceles angle p₁ac is the perpendicular bisector of p₁c; it crosses bc at g, and gp₁ ≡ gc,
so bp₁ ≤ bg + gp₁ = bc (I.20); equality would make bap₁ ≡ bac (SSS).  Footprint: A1–A9. -/
theorem hinge (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nC : ¬ G.Col B A C)
    (eB : G.Cong A B D E) (eC : G.Cong A C D F) (lt : G.LtA E D F B A C) : G.Lt E F B C := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have nC' : ¬ G.Col A B C := fun k => nC (col_swap h3 h4 h6 h7 k)
  have hBA : B ≠ A := ne_of_not_col h3 h4 h6 h7 nC
  have hCA : C ≠ A := fun e => nC (by rw [e]; exact Or.inl (bet_trivial h3 h4 B A))
  obtain ⟨Pp, inP, noP, cP⟩ := lt
  have hPA : Pp ≠ A := inP.2.2.1
  obtain ⟨P1, oP1, eP1⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hPA (Ne.symm hCA)
  have hP1A : P1 ≠ A := oP1.1
  have cP1 : G.CongA E D F B A P1 :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 cP (out_refl h3 h4 cP.1) (out_refl h3 h4 cP.2.1)
      (out_refl h3 h4 hBA) oP1
  have eEF : G.Cong E F B P1 :=
    cP1.2.2.2.2 E F B P1 (out_refl h3 h4 cP.1) (out_refl h3 h4 cP.2.1) (out_refl h3 h4 hBA)
      (out_refl h3 h4 hP1A) (cs eB) (cong_trans h1 h2 (cs eC) (cs eP1))
  -- p₁ is strictly inside bac
  have inP1 : G.InAngle P1 B A C := inangle_out_inner h1 h2 h3 h4 h5 h6 h7 h8 inP (out_symm oP1)
  have noP1 : ¬ G.Out A P1 C := fun o =>
    noP (out_trans h1 h2 h3 h4 h5 h6 h7 h8 (out_symm oP1) o)
  have ltP1 : G.LtA B A P1 B A C := lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inP1 noP1
  have nP1 : ¬ G.Col A C P1 := inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 nC' inP1 noP1
  -- the perpendicular bisector of p₁c through a
  obtain ⟨M, mM⟩ := midpoint_exists h1 h2 h3 h4 h5 h6 h7 h8 P1 C
  have mM' : G.Midpoint M C P1 := ⟨bs mM.1, cong_comm h1 h2 (cs mM.2)⟩
  have hAM : A ≠ M := fun e => nP1 (by rw [e]; exact Or.inr (Or.inr mM.1))
  have pM : G.Per A M C := ⟨P1, mM', cs eP1⟩
  have inM : G.InAngle M B A C :=
    inangle_symm h3 h4 h6 h7 (inangle_trans h1 h2 h3 h4 h5 h6 h7 h8 nP1
      (inangle_symm h3 h4 h6 h7 inP1)
      ⟨hCA, hP1A, Ne.symm hAM, M, mM'.1, Or.inr (out_refl h3 h4 (Ne.symm hAM))⟩)
  obtain ⟨-, -, -, Gp, bBGC, hG⟩ := inM
  have oG : G.Out A Gp M := by
    rcases hG with e | o
    · rw [e] at bBGC; exact (nC (Or.inl bBGC)).elim
    · exact o
  have cG : G.Col M A Gp := col_rot (col_rot (col_of_out h3 h4 h6 h7 oG))
  obtain ⟨C2, mC2, eG⟩ := per_col h1 h2 h3 h4 h5 h6 h7 pM hAM cG
  rw [reflect_unique h1 h2 h3 h5 mC2 mM'] at eG
  -- bp₁ ≤ bg + gp₁ = bc
  have le : G.Le B P1 B C := tri_ineq h1 h2 h3 h4 h5 h6 h7 h8 h9 bBGC eG
  have nE : ¬ G.Cong B P1 B C := fun e =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nC' ltP1
      (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hBA) (out_refl h3 h4 hP1A)
        (out_refl h3 h4 hBA) (out_refl h3 h4 hCA) (cong_refl h1 h2 A B) eP1 e)
  exact ⟨le_cong h1 h2 h3 h4 h5 h6 h7 h8 le (cs eEF) (cong_refl h1 h2 B C),
    fun e => nE (cong_trans h1 h2 (cs eEF) e)⟩

/-- **Saccheri–Legendre for a right triangle**: in the triangle acb with a right angle at c, the
angle at b is at most the complement dab of the angle at a (ad ⟂ ac, d on b's side) — the two
acute angles together are at most a right angle.  Erect ad₁ ≡ cb: acbd₁ is a Saccheri
quadrilateral, so the base ac is at most the summit d₁b (`sacc_summit_ge`); if dab < abc, the
hinge theorem in the triangles d₁ab and cba would make d₁b < ca.  Footprint: A1–A9 and A11. -/
theorem right_tri_le (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A B C D : P} (nT : ¬ G.Col A C B)
    (pC : G.Per A C B) (pA : G.Per D A C) (hDA : D ≠ A) (os : G.OS A C B D) :
    ¬ G.LtA D A B A B C := by
  intro lt
  have hCB : C ≠ B := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 A B))
  have hBA : B ≠ A := fun e => nT (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 C A)))
  have nCBA : ¬ G.Col C B A := fun k => nT (col_rot (col_rot k))
  have nBAC : ¬ G.Col B A C := fun k => nT (col_rot k)
  obtain ⟨D1, oD1, eD1⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hDA hCB
  have hD1A : D1 ≠ A := oD1.1
  have s : G.Saccheri A C B D1 :=
    ⟨per_col h1 h2 h3 h4 h5 h6 h7 pA hDA (col_of_out h3 h4 h6 h7 (out_symm oD1)), pC, eD1,
      os_out h1 h2 h3 h4 h5 h6 h7 h8 os (Or.inr (Or.inl (bet_trivial h3 h4 C A))) (out_symm oD1)⟩
  obtain ⟨y, bY, ey⟩ := sacc_summit_ge h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 s
  have lt' : G.LtA D1 A B C B A :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hDA hBA) oD1
        (out_refl h3 h4 hBA) (out_refl h3 h4 hDA) (out_refl h3 h4 hBA))
      (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nBAC lt
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hBA) hCB))
  have h := hinge h1 h2 h3 h4 h5 h6 h7 h8 h9 nCBA (cong_left_comm h1 h2 (cong_symm h1 h2 eD1))
    (cong_right_comm h1 h2 (cong_refl h1 h2 B A)) lt'
  exact h.2 (le_antisymm h1 h2 h3 h4 h5 h6 h7 h8 h.1 ⟨y, bY, cong_left_comm h1 h2 ey⟩)

/-- Not smaller means larger or equal (proper angles, by trichotomy).  Footprint: A1–A9. -/
theorem not_lta_cases (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nC : ¬ G.Col B A C)
    (nF : ¬ G.Col E D F) (n : ¬ G.LtA A B C D E F) : G.LtA D E F A B C ∨ G.CongA D E F A B C := by
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nC nF with l | c | l
  · exact (n l).elim
  · exact Or.inr (conga_symm h1 h2 c)
  · exact Or.inl l

/-- **A second summand at most def**: if abc + def = ghi and d'e'f' ≤ def, then abc + d'e'f' is a
proper angle abk at most ghi.  Footprint: A1–A8. -/
theorem sumA_le_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F G0 H I D' E' F' : P}
    (nC : ¬ G.Col B A C) (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I) (nF' : ¬ G.Col E' D' F')
    (s : G.SumA A B C D E F G0 H I) (le : G.LtA D' E' F' D E F ∨ G.CongA D' E' F' D E F) :
    ∃ K, G.SumA A B C D' E' F' A B K ∧ (G.LtA A B K G0 H I ∨ G.CongA A B K G0 H I) ∧
      ¬ G.Col B A K := by
  rcases le with lt | c
  · obtain ⟨K, sK, ltK, nK⟩ := sumA_lta_right_ex h1 h2 h3 h4 h5 h6 h7 h8 nC nF nI nF' s lt
    exact ⟨K, sK, Or.inl ltK, nK⟩
  · obtain ⟨J, inJ, cJ, gJ⟩ := s
    exact ⟨J, ⟨J, inJ, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 cJ (conga_symm h1 h2 c),
      conga_refl h1 h2 h3 h4 h5 h6 h7 h8 inJ.1 inJ.2.1⟩, Or.inr gJ,
      ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 gJ nI⟩

/-- **A first summand at most abc**: if abc + def = ghi and a'b'c' ≤ abc, then a'b'c' + def is a
proper angle at most ghi.  Footprint: A1–A9. -/
theorem sumA_le_left (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I A' B' C' : P}
    (nC : ¬ G.Col B A C) (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I) (nC' : ¬ G.Col B' A' C')
    (s : G.SumA A B C D E F G0 H I) (le : G.LtA A' B' C' A B C ∨ G.CongA A' B' C' A B C) :
    ∃ G1 H1 I1, G.SumA A' B' C' D E F G1 H1 I1 ∧
      (G.LtA G1 H1 I1 G0 H I ∨ G.CongA G1 H1 I1 G0 H I) ∧ ¬ G.Col H1 G1 I1 := by
  obtain ⟨K, sK, lK, nK⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nF nC nI nC'
    (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nI s) le
  exact ⟨D, E, K, sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nC' nK sK, lK, nK⟩

/-- **The altitude between two acute angles**: if the triangle pqr has acute angles at q and r,
the foot of the perpendicular from p to qr lies strictly between q and r (it is on the ray qr by
the angle at q and on the ray rq by the angle at r, `ray_foot`, `foot_eq`).
Footprint: A1–A9. -/
theorem foot_between (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {Pt Q R : P} (nT : ¬ G.Col Q R Pt)
    (aQ : G.Acute Pt Q R) (aR : G.Acute Pt R Q) :
    ∃ F, G.Bet Q F R ∧ F ≠ Q ∧ F ≠ R ∧ ∀ U, G.Col Q R U → G.Per U F Pt := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hPQ : Pt ≠ Q := fun e => nT (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R Q)))
  have hPR : Pt ≠ R := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 Q R))
  have hQR : Q ≠ R := fun e => nT (by rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 Pt R)))
  obtain ⟨F1, oF1, cF1, pF1, -⟩ :=
    ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 nT aQ (out_refl h3 h4 hPQ)
  obtain ⟨F2, oF2, cF2, pF2, -⟩ :=
    ray_foot h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nT (col_swap h3 h4 h6 h7 k)) aR
      (out_refl h3 h4 hPR)
  have e : F1 = F2 := foot_eq h1 h2 h3 h4 h5 h6 h7 cF1 pF1 (col_swap h3 h4 h6 h7 cF2)
    (fun U c => pF2 U (col_swap h3 h4 h6 h7 c))
  rw [← e] at oF2
  refine ⟨F1, ?_, oF1.1, oF2.1, pF1⟩
  rcases oF1.2.2 with b | b
  · exact b
  · rcases oF2.2.2 with b' | b'
    · exact bs b'
    · exact (hQR (bet_antisymm h6 h7 b b')).elim

/-- **A leg's angle against the perpendicular**: in the right triangle p f x (right at f), the
ray px lies inside the right angle f p d for the perpendicular pd on x's side (the angle fpx is
acute, `per_acute`).  Footprint: A1–A9. -/
theorem perp_inangle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {Pt F X D : P} (pX : G.Per Pt F X) (hXF : X ≠ F)
    (hPF : Pt ≠ F) (pD : G.Per F Pt D) (os : G.OS Pt F X D) (nDX : ¬ G.Col Pt D X) :
    G.InAngle X F Pt D := by
  have nX : ¬ G.Col Pt F X := by obtain ⟨_, t1, -⟩ := os; exact t1.1
  have nD : ¬ G.Col Pt F D := by obtain ⟨_, -, t2⟩ := os; exact t2.1
  have hDPt : D ≠ Pt := fun e => nD (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 F Pt)))
  have hXPt : X ≠ Pt := fun e => nX (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 F Pt)))
  rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nX nD os with o | i | i
  · exact (nDX (col_of_out h3 h4 h6 h7 (out_symm o))).elim
  · exact i
  · exfalso
    have l1 : G.LtA F Pt D F Pt X :=
      lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 i (fun o => nDX (col_of_out h3 h4 h6 h7 o))
    have l2 : G.LtA X Pt F X F Pt :=
      per_acute h1 h2 h3 h4 h5 h6 h7 h8 (per_symm h1 h2 h3 h4 h5 h6 h7 pX) hXF hPF
    have l3 : G.LtA F Pt X F Pt D :=
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hPF) hXPt)
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nX (col_rot (col_rot k))) l2
          (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hXF hPF (Ne.symm hPF) hDPt
            (per_symm h1 h2 h3 h4 h5 h6 h7 pX) pD))
    exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nX nD l3 l1

/-- **Saccheri–Legendre for a triangle with two acute angles**: if the triangle pqr has acute
angles at q and r and p' is beyond p on rp, then the angles at q and r together are at most the
exterior angle qpp'.  Drop the altitude pf (f between q and r, `foot_between`) and raise the
perpendicular d₁d₂ to pf at p (d₁ on q's side): in the right triangles pfq and pfr the angles at
q and r are at most qpd₁ and rpd₂ (`right_tri_le`), and qpd₁ + rpd₂ ≡ qpd₁ + d₁pp' = qpp' (rpd₂
and d₁pp' are vertical, and d₁ is inside qpp').  Footprint: A1–A9 and A11. -/
theorem tri_le_acute (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {Pt Q R P' : P} (nT : ¬ G.Col Q R Pt)
    (aQ : G.Acute Pt Q R) (aR : G.Acute Pt R Q) (bP' : G.Bet R Pt P') (hP'Pt : P' ≠ Pt) :
    ∃ G0 H I, G.SumA Pt Q R Q R Pt G0 H I ∧ (G.LtA G0 H I Q Pt P' ∨ G.CongA G0 H I Q Pt P') ∧
      ¬ G.Col H G0 I := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have hPQ : Pt ≠ Q := fun e => nT (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 R Q)))
  have hPR : Pt ≠ R := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 Q R))
  have hRQ : R ≠ Q := fun e => nT (by rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 Pt Q)))
  obtain ⟨F, bQFR, hFQ, hFR, pF⟩ := foot_between h1 h2 h3 h4 h5 h6 h7 h8 h9 nT aQ aR
  have pQF : G.Per Pt F Q :=
    per_symm h1 h2 h3 h4 h5 h6 h7 (pF Q (Or.inr (Or.inl (bet_trivial h3 h4 R Q))))
  have pRF : G.Per Pt F R := per_symm h1 h2 h3 h4 h5 h6 h7 (pF R (Or.inl (bet_trivial h3 h4 Q R)))
  have hFPt : F ≠ Pt := fun e => nT (by rw [← e]; exact Or.inr (Or.inl (bs bQFR)))
  have nQ : ¬ G.Col Pt F Q := fun k =>
    nT (col3 h1 h2 h3 h4 h5 h6 h7 h8 hFQ (Or.inl (bet_trivial h3 h4 F Q)) (Or.inr (Or.inr (bs bQFR)))
      (col_rot k))
  have nR : ¬ G.Col Pt F R := fun k =>
    nT (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hFR (Or.inl (bet_trivial h3 h4 F R))
      (Or.inr (Or.inr bQFR)) (col_rot k)))
  -- the perpendicular d₁d₂ to pf at p, d₁ on q's side
  obtain ⟨D1, pD1, osD1⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nQ
  have nD1 : ¬ G.Col Pt F D1 := by obtain ⟨_, -, t⟩ := osD1; exact t.1
  have hD1 : D1 ≠ Pt := fun e => nD1 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 F Pt)))
  have pD1' : G.Per D1 Pt F := per_symm h1 h2 h3 h4 h5 h6 h7 pD1
  obtain ⟨D2, bD, hD2⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 D1 Pt
  have hD2' : D2 ≠ Pt := Ne.symm hD2
  have pD2 : G.Per D2 Pt F := per_col h1 h2 h3 h4 h5 h6 h7 pD1' hD1 (Or.inr (Or.inr (bs bD)))
  have nD2 : ¬ G.Col Pt F D2 := fun k =>
    nD1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hD2 (Or.inr (Or.inl (bet_trivial h3 h4 D2 Pt))) (swap23 k)
      (Or.inr (Or.inr bD)))
  have tQR : G.TS Pt F Q R := ⟨nQ, nR, F, Or.inl (bet_trivial h3 h4 Pt F), bQFR⟩
  have tD : G.TS Pt F D1 D2 := ⟨nD1, nD2, Pt, Or.inr (Or.inl (bet_trivial h3 h4 F Pt)), bD⟩
  have osD2 : G.OS Pt F R D2 :=
    l9_8_1 (ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tQR osD1)) (ts_symm h3 h4 h6 h7 tD)
  have nPD1Q : ¬ G.Col Pt D1 Q := fun k =>
    hFPt (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pD1' hD1 k)
      (per_symm h1 h2 h3 h4 h5 h6 h7 pQF)).symm
  have nPD2R : ¬ G.Col Pt D2 R := fun k =>
    hFPt (per_per_eq h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 pD2 hD2' k)
      (per_symm h1 h2 h3 h4 h5 h6 h7 pRF)).symm
  -- Saccheri–Legendre in the right triangles pfq and pfr
  have nQPF : ¬ G.Col Q Pt F := fun k => nQ (col_rot k)
  have nRPF : ¬ G.Col R Pt F := fun k => nR (col_rot k)
  have le1 := not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 nPD1Q nQPF
    (right_tri_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nQ pQF pD1' hD1 osD1)
  have le2 := not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 nPD2R nRPF
    (right_tri_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nR pRF pD2 hD2' osD2)
  -- d₁ lies inside the exterior angle q p p'
  have inQ : G.InAngle Q F Pt D1 :=
    perp_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 pQF (Ne.symm hFQ) (Ne.symm hFPt) pD1 osD1 nPD1Q
  have inR : G.InAngle R F Pt D2 :=
    perp_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 pRF (Ne.symm hFR) (Ne.symm hFPt)
      (per_symm h1 h2 h3 h4 h5 h6 h7 pD2) osD2 nPD2R
  have nPD1F : ¬ G.Col Pt D1 F := fun k => nD1 (swap23 k)
  have nPD1R : ¬ G.Col Pt D1 R := fun k =>
    nPD2R (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hD1) (Or.inr (Or.inl (bet_trivial h3 h4 D1 Pt)))
      (Or.inr (Or.inr (bs bD))) k)
  have nPD1P' : ¬ G.Col Pt D1 P' := fun k =>
    nPD1R (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hP'Pt) (Or.inr (Or.inl (bet_trivial h3 h4 P' Pt)))
      (swap23 k) (Or.inr (Or.inr bP')))
  have osQF : G.OS Pt D1 Q F :=
    inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nPD1F (inangle_symm h3 h4 h6 h7 inQ) nPD1Q
  have inF : G.InAngle F D1 Pt R :=
    inangle_supp h1 h2 h3 h4 h5 h6 h7 h8 nPD2R (inangle_symm h3 h4 h6 h7 inR) (bs bD) hD1
  have osFR : G.OS Pt D1 F R := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nPD1R inF nPD1F
  have tRP' : G.TS Pt D1 R P' :=
    ⟨nPD1R, nPD1P', Pt, Or.inr (Or.inl (bet_trivial h3 h4 D1 Pt)), bP'⟩
  have tQP' : G.TS Pt D1 Q P' :=
    l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tRP' (os_symm (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osQF osFR))
  have nPQD1 : ¬ G.Col Pt Q D1 := fun k => nPD1Q (swap23 k)
  have nPQF : ¬ G.Col Pt Q F := fun k => nQ (swap23 k)
  have nPQR : ¬ G.Col Pt Q R := fun k => nT (col_rot k)
  have nPQP' : ¬ G.Col Pt Q P' := fun k =>
    nT (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hP'Pt) (swap23 k) (Or.inr (Or.inr bP'))
      (Or.inr (Or.inl (bet_trivial h3 h4 P' Pt))))
  have tFD1 : G.TS Pt Q F D1 := inangle_ts h3 h4 h6 h7 nPQF nPQD1 inQ
  have osFR' : G.OS Pt Q F R :=
    os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nPQF)
      (Or.inl (bet_trivial h3 h4 Pt Q)) ⟨hFQ, hRQ, Or.inl bQFR⟩
  have tRP'' : G.TS Pt Q R P' := ⟨nPQR, nPQP', Pt, Or.inr (Or.inl (bet_trivial h3 h4 Q Pt)), bP'⟩
  have osD1P' : G.OS Pt Q D1 P' :=
    l9_8_1 (ts_symm h3 h4 h6 h7 (l9_8_2 h1 h2 h3 h4 h5 h6 h7 h8 tFD1 osFR'))
      (ts_symm h3 h4 h6 h7 tRP'')
  have inD1 : G.InAngle D1 Q Pt P' := by
    rcases os_inangle h1 h2 h3 h4 h5 h6 h7 h8 h9 nPQD1 nPQP' osD1P' with o | i | i
    · exact (nPD1P' (col_of_out h3 h4 h6 h7 o)).elim
    · exact i
    · exact (l9_9 h1 h2 h3 h4 h5 h6 h7 h8 tQP' (os_symm
        (inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nPD1Q (inangle_symm h3 h4 h6 h7 i) nPD1P'))).elim
  -- qpd₁ + rpd₂ ≡ qpd₁ + d₁pp' = qpp'
  have s0 : G.SumA Q Pt D1 D2 Pt R Q Pt P' :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inD1)
      (conga_symm h1 h2 (l11_14 h1 h2 h3 h4 h5 h6 h7 h8 (bs bD) bP' hD2' (Ne.symm hPR) hD1 hP'Pt))
  obtain ⟨K, sK, lK, nK⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nPQD1 nPD2R nPQP' nRPF s0 le2
  have le1' : G.LtA Pt Q F Q Pt D1 ∨ G.CongA Pt Q F Q Pt D1 := by
    have c : G.CongA D1 Pt Q Q Pt D1 :=
      conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hD1 (Ne.symm hPQ)
    rcases le1 with l | c'
    · exact Or.inl (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nPD1Q l c)
    · exact Or.inr (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c' c)
  obtain ⟨G1, H1, I1, sG, lG, nG⟩ := sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nPQD1 nRPF nK nQPF sK le1'
  have lfin : G.LtA G1 H1 I1 Q Pt P' ∨ G.CongA G1 H1 I1 Q Pt P' := by
    rcases lG with l | c <;> rcases lK with l' | c'
    · exact Or.inl (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nK nPQP' l l')
    · exact Or.inl (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nK l c')
    · exact Or.inl (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c l')
    · exact Or.inr (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c c')
  -- back to the angles of the triangle
  have cQ : G.CongA Pt Q F Pt Q R :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hPQ hFQ)
      (out_refl h3 h4 hPQ) (out_refl h3 h4 hFQ) (out_refl h3 h4 hPQ) ⟨hRQ, hFQ, Or.inr bQFR⟩
  have cR : G.CongA Pt R F Q R Pt :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hPR hFR)
        (out_refl h3 h4 hPR) (out_refl h3 h4 hFR) (out_refl h3 h4 hPR)
        ⟨Ne.symm hRQ, hFR, Or.inr (bs bQFR)⟩)
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hPR (Ne.symm hRQ))
  exact ⟨G1, H1, I1,
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nQPF nG sG cQ) cR,
    lfin, nG⟩

/-! ### The algebra of the doubling -/

/-- "At most" (smaller or equal) is transitive, through any mix of the strict and equal cases.
Footprint: A1–A8. -/
theorem lec_trans (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {A B C D E F G0 H I : P} (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I)
    (l1 : G.LtA A B C D E F ∨ G.CongA A B C D E F) (l2 : G.LtA D E F G0 H I ∨ G.CongA D E F G0 H I) :
    G.LtA A B C G0 H I ∨ G.CongA A B C G0 H I := by
  rcases l1 with l | c <;> rcases l2 with l' | c'
  · exact Or.inl (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nF nI l l')
  · exact Or.inl (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nF l c')
  · exact Or.inl (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c l')
  · exact Or.inr (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c c')

/-- **Cancellation**: if abc + def ≤ a'b'c' + def then abc ≤ a'b'c' (otherwise the sums would be
in the reverse order, `sumA_lta_left`).  Footprint: A1–A9. -/
theorem sumA_le_cancel (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I A' B' C' G1 H1 I1 : P}
    (nC : ¬ G.Col B A C) (nC' : ¬ G.Col B' A' C') (nF : ¬ G.Col E D F) (nI : ¬ G.Col H G0 I)
    (nI1 : ¬ G.Col H1 G1 I1) (s : G.SumA A B C D E F G0 H I) (s' : G.SumA A' B' C' D E F G1 H1 I1)
    (le : G.LtA G0 H I G1 H1 I1 ∨ G.CongA G0 H I G1 H1 I1) :
    G.LtA A B C A' B' C' ∨ G.CongA A B C A' B' C' := by
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nC nC' with l | c | l
  · exact Or.inl l
  · exact Or.inr c
  · exfalso
    have l2 : G.LtA G1 H1 I1 G0 H I :=
      sumA_lta_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nC' nC nF nI1 nI s' s l
    rcases le with l1 | c1
    · exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nI nI1 l1 l2
    · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nI l2 (conga_symm h1 h2 c1)

/-- **The doubling, as angle algebra**: with γ₁ + δ₁ = ε, γ₂ + δ₂ = ε and ε + γ₂ ≤ γ₁ + γ₁
(all angles proper), δ₁ + δ₁ exists and is at most δ₂.  With t = δ₁ + γ₂:
γ₁ + t = ε + γ₂ ≤ γ₁ + γ₁, so t ≤ γ₁; with u = t + δ₁ ≤ γ₁ + δ₁ = ε and d = δ₁ + δ₁:
γ₂ + d = u ≤ ε = γ₂ + δ₂, so d ≤ δ₂.  Footprint: A1–A9. -/
theorem defect_double (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9)
    {Ea Eb Ec Pa Pb Pc Qa Qb Qc Da Db Dc Fa Fb Fc Ga Gb Gc Ka Kb Kc : P}
    (nE : ¬ G.Col Eb Ea Ec) (nP : ¬ G.Col Pb Pa Pc) (nQ : ¬ G.Col Qb Qa Qc)
    (nD : ¬ G.Col Db Da Dc) (nF : ¬ G.Col Fb Fa Fc) (nG : ¬ G.Col Gb Ga Gc)
    (nK : ¬ G.Col Kb Ka Kc)
    (s1 : G.SumA Pa Pb Pc Da Db Dc Ea Eb Ec) (s2 : G.SumA Qa Qb Qc Fa Fb Fc Ea Eb Ec)
    (s3 : G.SumA Pa Pb Pc Pa Pb Pc Ga Gb Gc) (s4 : G.SumA Ea Eb Ec Qa Qb Qc Ka Kb Kc)
    (le : G.LtA Ka Kb Kc Ga Gb Gc ∨ G.CongA Ka Kb Kc Ga Gb Gc) :
    ∃ Xa Xb Xc, G.SumA Da Db Dc Da Db Dc Xa Xb Xc ∧
      (G.LtA Xa Xb Xc Fa Fb Fc ∨ G.CongA Xa Xb Xc Fa Fb Fc) ∧ ¬ G.Col Xb Xa Xc := by
  -- δ₁ < ε
  have lD : G.LtA Da Db Dc Ea Eb Ec :=
    sumA_lta h1 h2 h3 h4 h5 h6 h7 h8 nP nE (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nD nE s1)
  -- t = δ₁ + γ₂, and γ₁ + t = ε + γ₂
  obtain ⟨Ta, Tb, Tc, sT, -, nT⟩ :=
    sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nE nQ nK nD s4 (Or.inl lD)
  have sA : G.SumA Pa Pb Pc Ta Tb Tc Ka Kb Kc :=
    sumA_assoc h1 h2 h3 h4 h5 h6 h7 h8 h9 nD nE nQ nK s1 s4 sT
  -- t ≤ γ₁
  have lT : G.LtA Ta Tb Tc Pa Pb Pc ∨ G.CongA Ta Tb Tc Pa Pb Pc :=
    sumA_le_cancel h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nP nP nK nG
      (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nK sA) s3 le
  -- u = t + δ₁ ≤ ε
  obtain ⟨Ua, Ub, Uc, sU, lU, nU⟩ :=
    sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nP nD nE nT s1 lT
  -- d = δ₁ + δ₁ (δ₁ < t)
  obtain ⟨Xa, Xb, Xc, sX, -, nX⟩ :=
    sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nD nU nD sU
      (Or.inl (sumA_lta h1 h2 h3 h4 h5 h6 h7 h8 nQ nT sT))
  -- γ₂ + d = u
  have sB : G.SumA Qa Qb Qc Xa Xb Xc Ua Ub Uc :=
    sumA_assoc h1 h2 h3 h4 h5 h6 h7 h8 h9 nD nT nD nU
      (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ nT sT) sU sX
  -- d ≤ δ₂
  exact ⟨Xa, Xb, Xc, sX,
    sumA_le_cancel h1 h2 h3 h4 h5 h6 h7 h8 h9 nX nF nQ nU nE
      (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nX nU sB)
      (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nE s2) lU, nX⟩

/-- **Cancelling from equal sums**: if abc + def ≡ abc + d'e'f' then def ≡ d'e'f'.
Footprint: A1–A9. -/
theorem sumA_cancel_conga (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F G0 H I D' E' F' G1 H1 I1 : P}
    (nC : ¬ G.Col B A C) (nF : ¬ G.Col E D F) (nF' : ¬ G.Col E' D' F') (nI : ¬ G.Col H G0 I)
    (nI1 : ¬ G.Col H1 G1 I1) (s : G.SumA A B C D E F G0 H I) (s' : G.SumA A B C D' E' F' G1 H1 I1)
    (c : G.CongA G0 H I G1 H1 I1) : G.CongA D E F D' E' F' := by
  have t := sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nI s
  have t' := sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nF' nI1 s'
  have l1 := sumA_le_cancel h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nF' nC nI nI1 t t' (Or.inr c)
  have l2 := sumA_le_cancel h1 h2 h3 h4 h5 h6 h7 h8 h9 nF' nF nC nI1 nI t' t
    (Or.inr (conga_symm h1 h2 c))
  rcases l1 with l | c1
  · rcases l2 with l' | c2
    · exact (lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nF nF' l l').elim
    · exact (lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nF' l (conga_symm h1 h2 c2)).elim
  · exact c1

/-- **The figure of the doubling** (Legendre's step, in the figure of §19): b, y₁, y₂ on a line
with y₁ the midpoint of by₂; x₁, x₂ on a ray from b with x₁ between b and x₂, and right angles
at y₁, y₂.  Let α = y₁bx₁ and ε its complement (α + ε = R).  The triangle bx₁y₂ is isosceles, so
bx₁y₂ = 2·bx₁y₁ and by₂x₁ = α, hence x₁y₂x₂ ≡ ε; the triangle x₁y₂x₂ has acute angles at y₂
and x₂, so ε + bx₂y₂ ≤ 2·bx₁y₁ (`tri_le_acute`).  Footprint: A1–A9 and A11. -/
theorem doubling_geom (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {B Y1 Y2 X1 X2 Ea Eb Ec Ra Rb Rc : P}
    (nT : ¬ G.Col B Y1 X1) (m : G.Midpoint Y1 B Y2) (p1 : G.Per B Y1 X1) (p2 : G.Per B Y2 X2)
    (b12 : G.Bet B X1 X2) (h12 : X1 ≠ X2) (nE : ¬ G.Col Eb Ea Ec)
    (sE : G.SumA Y1 B X1 Ea Eb Ec Ra Rb Rc) (pR : G.Per Ra Rb Rc) :
    ∃ G0 H I, G.SumA B X1 Y1 B X1 Y1 B X1 Y2 ∧ G.SumA Ea Eb Ec B X2 Y2 G0 H I ∧
      (G.LtA G0 H I B X1 Y2 ∨ G.CongA G0 H I B X1 Y2) ∧ ¬ G.Col H G0 I ∧
      ¬ G.Col X1 B Y2 ∧ ¬ G.Col X2 B Y2 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have mB : G.Bet B Y1 Y2 := m.1
  have hBY1 : B ≠ Y1 := fun e => nT (by rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 X1 Y1)))
  have hBX1 : B ≠ X1 := fun e => nT (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y1 X1)))
  have hX1Y1 : X1 ≠ Y1 := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 B Y1))
  have hBY2 : B ≠ Y2 := fun e => hBY1 (by rw [← e] at mB; exact h6 B Y1 mB)
  -- the isosceles triangle b x₁ y₂
  have eX : G.Cong X1 B X1 Y2 := by
    obtain ⟨B', mB', e⟩ := per_symm h1 h2 h3 h4 h5 h6 h7 p1
    rw [reflect_unique h1 h2 h3 h5 mB' m] at e
    exact e
  have nY : ¬ G.Col B Y2 X1 := fun k =>
    nT (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBY2 (Or.inr (Or.inl (bet_trivial h3 h4 Y2 B)))
      (Or.inr (Or.inl (bs mB))) k)
  have hX1Y2 : X1 ≠ Y2 := fun e => nY (by rw [e]; exact Or.inl (bet_trivial h3 h4 B Y2))
  have hX2Y2 : X2 ≠ Y2 := fun e => nY (by rw [← e]; exact Or.inr (Or.inl (bs b12)))
  have hX2X1 : X2 ≠ X1 := Ne.symm h12
  have hY2X2 : Y2 ≠ X2 := Ne.symm hX2Y2
  have hBX2 : B ≠ X2 := fun e => hBX1 (by rw [← e] at b12; exact h6 B X1 b12)
  have nX2 : ¬ G.Col B Y2 X2 := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 p2 k with e | e
    · exact hBY2 e
    · exact hX2Y2 e
  have nT2 : ¬ G.Col Y2 X2 X1 := fun k =>
    nY (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hX2X1 (col_rot k)
      (Or.inl (bs b12)) (Or.inl (bet_trivial h3 h4 X2 X1))))
  have nQ : ¬ G.Col X2 B Y2 := fun k => nX2 (col_rot k)
  have nG : ¬ G.Col X1 B Y2 := fun k => nY (col_rot k)
  have nY2BX1 : ¬ G.Col Y2 B X1 := fun k => nY (col_swap h3 h4 h6 h7 k)
  have nY2BX2 : ¬ G.Col Y2 B X2 := fun k => nX2 (col_swap h3 h4 h6 h7 k)
  have nY2X1X2 : ¬ G.Col Y2 X1 X2 := fun k => nT2 (swap23 k)
  -- by₂x₁ ≡ y₁bx₁ = α, so x₁y₂x₂ ≡ ε
  have inX1 : G.InAngle X1 B Y2 X2 :=
    ⟨hBY2, hX2Y2, hX1Y2, X1, b12, Or.inr (out_refl h3 h4 hX1Y2)⟩
  have sY : G.SumA B Y2 X1 X1 Y2 X2 B Y2 X2 := sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inX1
  have cA : G.CongA B Y2 X1 Y1 B X1 :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8
      (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 hBY2) (out_refl h3 h4 hX1Y2)
        (out_refl h3 h4 hBY2.symm) (out_refl h3 h4 hBX1.symm)
        (cong_right_comm h1 h2 (cong_refl h1 h2 Y2 B)) (cong_comm h1 h2 (cs eX))
        (cong_comm h1 h2 eX))
      (out_refl h3 h4 hBY2) (out_refl h3 h4 hX1Y2) ⟨hBY1.symm, hBY2.symm, Or.inl mB⟩
      (out_refl h3 h4 hBX1.symm)
  have sY' : G.SumA Y1 B X1 X1 Y2 X2 B Y2 X2 :=
    sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nY2BX1 nY2BX2 sY cA
  obtain ⟨_, -, -, gR⟩ := id sE
  have cRight : G.CongA B Y2 X2 Ra Rb Rc :=
    l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hBY2 hX2Y2 gR.2.2.1 gR.2.2.2.1 p2 pR
  have nR : ¬ G.Col Rb Ra Rc := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cRight) nY2BX2
  have cER : G.CongA X1 Y2 X2 Ea Eb Ec :=
    sumA_cancel_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nY2X1X2 nE nY2BX2 nR sY' sE cRight
  -- the triangle x₁ y₂ x₂ has acute angles at y₂ and x₂
  have aQ : G.Acute X1 Y2 X2 :=
    ⟨B, Y2, X2, p2, hBY2, hX2Y2,
      sumA_lta h1 h2 h3 h4 h5 h6 h7 h8 nY2BX1 nY2BX2
        (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nY2X1X2 nY2BX2 sY)⟩
  have cX : G.CongA X1 X2 Y2 B X2 Y2 :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX2X1) hY2X2)
      (out_refl h3 h4 (Ne.symm hX2X1)) (out_refl h3 h4 hY2X2)
      ⟨hBX2, Ne.symm hX2X1, Or.inr (bs b12)⟩
      (out_refl h3 h4 hY2X2)
  have aR : G.Acute X1 X2 Y2 :=
    ⟨B, Y2, X2, p2, hBY2, hX2Y2,
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cX (per_acute h1 h2 h3 h4 h5 h6 h7 h8 p2 hBY2 hX2Y2)⟩
  obtain ⟨G0, H, I, sT, lT, nK⟩ :=
    tri_le_acute h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nT2 aQ aR (bs b12) hBX1
  -- ε + γ₂ ≤ 2γ₁
  have s4 : G.SumA Ea Eb Ec B X2 Y2 G0 H I :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8
      (sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nY2X1X2 nK sT cER)
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hY2X2 (Ne.symm hX2X1)) cX)
  have cI : G.CongA Y1 X1 Y2 B X1 Y1 :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hX1Y1)) (out_refl h3 h4 (Ne.symm hX1Y2))
        (out_refl h3 h4 (Ne.symm hX1Y1)) (out_refl h3 h4 hBX1) (cong_refl h1 h2 X1 Y1) (cs eX)
        (cong_right_comm h1 h2 (cs m.2)))
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1Y1) hBX1)
  have s3 : G.SumA B X1 Y1 B X1 Y1 B X1 Y2 :=
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8
      (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8
        ⟨hBX1, Ne.symm hX1Y2, Ne.symm hX1Y1, Y1, mB, Or.inr (out_refl h3 h4 (Ne.symm hX1Y1))⟩) cI
  have le : G.LtA G0 H I B X1 Y2 ∨ G.CongA G0 H I B X1 Y2 :=
    lec_trans h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nY (col_swap h3 h4 h6 h7 (col_rot k))) nG lT
      (Or.inr (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1Y2) hBX1))
  exact ⟨G0, H, I, s3, s4, le, nK, nG, nQ⟩

/-- **The defect doubles**: in the figure of `doubling_geom`, with γₖ = bxₖyₖ and γₖ + δₖ = ε
(δₖ the defect of the right triangle b yₖ xₖ), δ₁ + δ₁ ≤ δ₂ (`defect_double`).
Footprint: A1–A9 and A11. -/
theorem defect_doubling (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {B Y1 Y2 X1 X2 Ea Eb Ec Ra Rb Rc Da Db Dc Fa Fb Fc : P}
    (nT : ¬ G.Col B Y1 X1) (m : G.Midpoint Y1 B Y2) (p1 : G.Per B Y1 X1) (p2 : G.Per B Y2 X2)
    (b12 : G.Bet B X1 X2) (h12 : X1 ≠ X2)
    (nE : ¬ G.Col Eb Ea Ec) (nD : ¬ G.Col Db Da Dc) (nF : ¬ G.Col Fb Fa Fc)
    (sE : G.SumA Y1 B X1 Ea Eb Ec Ra Rb Rc) (pR : G.Per Ra Rb Rc)
    (s1 : G.SumA B X1 Y1 Da Db Dc Ea Eb Ec) (s2 : G.SumA B X2 Y2 Fa Fb Fc Ea Eb Ec) :
    ∃ Xa Xb Xc, G.SumA Da Db Dc Da Db Dc Xa Xb Xc ∧
      (G.LtA Xa Xb Xc Fa Fb Fc ∨ G.CongA Xa Xb Xc Fa Fb Fc) ∧ ¬ G.Col Xb Xa Xc := by
  obtain ⟨G0, H, I, s3, s4, le, nK, nG, nQ⟩ :=
    doubling_geom h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nT m p1 p2 b12 h12 nE sE pR
  exact defect_double h1 h2 h3 h4 h5 h6 h7 h8 h9 nE (fun k => nT (col_rot k)) nQ nD nF nG nK
    s1 s2 s3 s4 le

/-- **The angle at x₂ stays below ε**: in the figure of `doubling_geom`, if the first triangle has
a proper defect (bx₁y₁ + δ₁ = ε), then bx₂y₂ < ε.  Otherwise ε + ε ≤ ε + γ₂ ≤ 2γ₁ < ε + γ₁ ≤
ε + ε.  Footprint: A1–A9 and A11. -/
theorem gamma_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11)
    {B Y1 Y2 X1 X2 Ea Eb Ec Ra Rb Rc Da Db Dc : P}
    (nT : ¬ G.Col B Y1 X1) (m : G.Midpoint Y1 B Y2) (p1 : G.Per B Y1 X1) (p2 : G.Per B Y2 X2)
    (b12 : G.Bet B X1 X2) (h12 : X1 ≠ X2) (nE : ¬ G.Col Eb Ea Ec) (nD : ¬ G.Col Db Da Dc)
    (sE : G.SumA Y1 B X1 Ea Eb Ec Ra Rb Rc) (pR : G.Per Ra Rb Rc)
    (s1 : G.SumA B X1 Y1 Da Db Dc Ea Eb Ec) : G.LtA B X2 Y2 Ea Eb Ec := by
  obtain ⟨G0, H, I, s3, s4, le, nK, nG, nQ⟩ :=
    doubling_geom h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nT m p1 p2 b12 h12 nE sE pR
  have nP : ¬ G.Col X1 B Y1 := fun k => nT (col_rot k)
  have l1 : G.LtA B X1 Y1 Ea Eb Ec := sumA_lta h1 h2 h3 h4 h5 h6 h7 h8 nD nE s1
  by_contra hn
  have le2 := not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ nE hn
  obtain ⟨K1, sK1, lK1, nK1⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nE nQ nK nE s4 le2
  obtain ⟨K2, sK2, lK2, nK2⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nE nE nK1 nP sK1 (Or.inl l1)
  have lt3 : G.LtA B X1 Y2 Ea Eb K2 :=
    sumA_lta_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nP nE nP nG nK2 s3 sK2 l1
  rcases lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nK nG (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nK1 nK lK2 lK1) le
    with a | c
  · exact lta_asym h1 h2 h3 h4 h5 h6 h7 h8 h9 nK2 nG a lt3
  · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nK2 lt3 (conga_symm h1 h2 c)

/-! ### Legendre's far-point lemma -/

/-- An angle at most ubv is marked by a point w of the crossbar uv: ubw ≡ it.
Footprint: A1–A8. -/
theorem place_crossbar (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {B U V A0 B0 C0 : P} (nV : ¬ G.Col B U V) (nX : ¬ G.Col B0 A0 C0)
    (le : G.LtA A0 B0 C0 U B V ∨ G.CongA A0 B0 C0 U B V) :
    ∃ W, G.Bet U W V ∧ W ≠ U ∧ G.CongA A0 B0 C0 U B W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  rcases le with ⟨Pp, inP, -, cP⟩ | c
  · obtain ⟨hUB, -, -, X, bX, hX⟩ := inP
    have oX : G.Out B X Pp := by
      rcases hX with e | o
      · rw [e] at bX; exact (nV (Or.inr (Or.inr (bs bX)))).elim
      · exact o
    have cW : G.CongA A0 B0 C0 U B X :=
      conga_out h1 h2 h3 h4 h5 h6 h7 h8 cP (out_refl h3 h4 cP.1) (out_refl h3 h4 cP.2.1)
        (out_refl h3 h4 hUB) oX
    refine ⟨X, bX, fun e => ?_, cW⟩
    rw [e] at cW
    exact nX (col_of_out h3 h4 h6 h7
      (conga_out_zero h1 h2 h3 h4 h5 h6 h7 h8 cW (out_refl h3 h4 hUB)))
  · have hVU : V ≠ U := fun e => nV (by rw [e]; exact Or.inl (bet_trivial h3 h4 B U))
    exact ⟨V, bet_trivial h3 h4 U V, hVU, c⟩

/-- **Legendre's halving step**: in the right triangle aoy (right at o), go on beyond y to y' with
yy' ≡ ya.  The triangle ayy' is isosceles with acute base angles, so twice oy'a is at most the
exterior angle ayo (`tri_le_acute`): 2·oy'a ≤ oya.  Footprint: A1–A9 and A11. -/
theorem far_step (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A O Y : P} (p : G.Per A O Y)
    (hAO : A ≠ O) (hYO : Y ≠ O) :
    ∃ Y2, G.Bet O Y Y2 ∧ Y2 ≠ Y ∧ ∃ G0 H I, G.SumA O Y2 A O Y2 A G0 H I ∧
      (G.LtA G0 H I O Y A ∨ G.CongA G0 H I O Y A) ∧ ¬ G.Col H G0 I := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have cs : ∀ {X Y Z W : P}, G.Cong X Y Z W → G.Cong Z W X Y := fun h => cong_symm h1 h2 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have nT : ¬ G.Col O Y A := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 p (col_rot (col_rot k)) with e | e
    · exact hAO e
    · exact hYO e
  obtain ⟨Y2, bY, eY⟩ := h4 O Y Y A
  have hY2Y : Y2 ≠ Y := fun e => nT (by
    rw [e] at eY; rw [h3 Y A Y (cs eY)]; exact Or.inl (bet_trivial h3 h4 O A))
  have hY2O : Y2 ≠ O := fun e => hYO (by rw [e] at bY; exact (h6 O Y bY).symm)
  have pY2 : G.Per A O Y2 :=
    per_symm h1 h2 h3 h4 h5 h6 h7
      (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 p) hYO (Or.inl bY))
  have nT2 : ¬ G.Col A Y2 Y := fun k =>
    nT (col3 h1 h2 h3 h4 h5 h6 h7 h8 hY2Y (Or.inl (bs bY)) (Or.inl (bet_trivial h3 h4 Y2 Y))
      (col_rot k))
  have hAY2 : A ≠ Y2 := fun e => nT2 (by rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 Y Y2)))
  have hAY : A ≠ Y := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 O Y))
  have oY : G.Out Y2 Y O := ⟨Ne.symm hY2Y, Ne.symm hY2O, Or.inl (bs bY)⟩
  have c1 : G.CongA Y Y2 A O Y2 A :=
    conga_out h1 h2 h3 h4 h5 h6 h7 h8
      (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hY2Y) hAY2)
      (out_refl h3 h4 (Ne.symm hY2Y)) (out_refl h3 h4 hAY2) (out_symm oY) (out_refl h3 h4 hAY2)
  have lR' : G.LtA Y Y2 A A O Y2 :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
      (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 c1
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hY2O) hAY2))
      (per_acute h1 h2 h3 h4 h5 h6 h7 h8 pY2 hAO hY2O)
  have aR : G.Acute Y Y2 A := ⟨A, O, Y2, pY2, hAO, hY2O, lR'⟩
  have ciso : G.CongA Y A Y2 Y Y2 A :=
    l11_3_bis h1 h2 h3 h4 h5 h6 h7 h8 (out_refl h3 h4 (Ne.symm hAY)) (out_refl h3 h4 (Ne.symm hAY2))
      (out_refl h3 h4 (Ne.symm hY2Y)) (out_refl h3 h4 hAY2) (cong_comm h1 h2 (cs eY))
      (cong_right_comm h1 h2 (cong_refl h1 h2 A Y2)) eY
  have aQ : G.Acute Y A Y2 :=
    ⟨A, O, Y2, pY2, hAO, hY2O, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 ciso lR'⟩
  obtain ⟨G0, H, I, sT, lT, nK⟩ :=
    tri_le_acute h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nT2 aQ aR (bs bY) (Ne.symm hYO)
  have cR : G.CongA A Y2 Y O Y2 A :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hAY2 (Ne.symm hY2Y)) c1
  refine ⟨Y2, bY, hY2Y, G0, H, I,
    sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8
      (sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => nT2 (swap23 k)) nK sT
        (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 ciso c1)) cR,
    lec_trans h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nT (col_rot (col_rot k)))
      (fun k => nT (col_swap h3 h4 h6 h7 k)) lT
      (Or.inr (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hAY (Ne.symm hYO))), nK⟩

/-- **Legendre's far-point lemma**: in a right angle aoq, the angle oya under which oa is seen from
a point y of the ray oq becomes smaller than any given angle ψ.  Otherwise the angles at most
every oya form a set on the crossbar oa (seen from q) that contains ψ and, by the halving step
(`far_step`), with every angle its double — impossible (`angle_dbl_bound`).
Footprint: A1–A9 and A11. -/
theorem far_angle (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) {A O Q Ψa Ψb Ψc : P} (p : G.Per A O Q)
    (hAO : A ≠ O) (hQO : Q ≠ O) (nΨ : ¬ G.Col Ψb Ψa Ψc) :
    ∃ Y, G.Out O Y Q ∧ G.LtA O Y A Ψa Ψb Ψc := by
  by_contra hc
  have ncY : ∀ Y, G.Out O Y Q → G.Per A O Y ∧ ¬ G.Col Y O A := fun Y oY => by
    have pY : G.Per A O Y :=
      per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7
        (per_symm h1 h2 h3 h4 h5 h6 h7 p) hQO (col_of_out h3 h4 h6 h7 (out_symm oY)))
    refine ⟨pY, fun k => ?_⟩
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pY (col_rot (col_rot (col_swap h3 h4 h6 h7 k))) with e | e
    · exact hAO e
    · exact oY.1 e
  have ge : ∀ Y, G.Out O Y Q → G.LtA Ψa Ψb Ψc O Y A ∨ G.CongA Ψa Ψb Ψc O Y A := fun Y oY =>
    not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 (ncY Y oY).2 nΨ (fun l => hc ⟨Y, oY, l⟩)
  have oQ : G.Out O Q Q := out_refl h3 h4 hQO
  have nV : ¬ G.Col Q O A := (ncY Q oQ).2
  obtain ⟨Z0, bZ0, hZ0O, cZ0⟩ := place_crossbar h1 h2 h3 h4 h5 h6 h7 h8 nV nΨ (ge Q oQ)
  refine angle_dbl_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nV
    {Z | G.Bet O Z A ∧ ∀ Y, G.Out O Y Q → (G.LtA O Q Z O Y A ∨ G.CongA O Q Z O Y A)}
    (fun Z hZ => by obtain ⟨b, -⟩ := hZ; exact b)
    ⟨bZ0, fun Y oY => lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nΨ (ncY Y oY).2
      (Or.inr (conga_symm h1 h2 cZ0)) (ge Y oY)⟩ hZ0O ?_
  intro Z hZ hZO
  obtain ⟨bZ, hall⟩ := hZ
  have nZ : ¬ G.Col Q O Z := fun k =>
    nV (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZO) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 Z O))) (Or.inl bZ))
  -- twice oqz is at most every oya
  have twice : ∀ Y, G.Out O Y Q → ∃ K, G.SumA O Q Z O Q Z O Q K ∧
      (G.LtA O Q K O Y A ∨ G.CongA O Q K O Y A) ∧ ¬ G.Col Q O K := fun Y oY => by
    obtain ⟨pY, nY⟩ := ncY Y oY
    obtain ⟨Y2, bY, -, G0, H, I, sG, lG, nK⟩ := far_step h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 pY hAO oY.1
    have oY2 : G.Out O Y2 Q :=
      out_trans h1 h2 h3 h4 h5 h6 h7 h8
        ⟨fun e => oY.1 (by rw [e] at bY; exact (h6 O Y bY).symm), oY.1, Or.inr bY⟩ oY
    have lZ := hall Y2 oY2
    have nY2 : ¬ G.Col Y2 O A := (ncY Y2 oY2).2
    obtain ⟨G1, H1, I1, s1, l1, n1⟩ :=
      sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nY2 nY2 nK nZ sG lZ
    obtain ⟨K, s2, l2, nK2⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nZ nY2 n1 nZ s1 lZ
    exact ⟨K, s2, lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nK nY
      (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 n1 nK l2 l1) lG, nK2⟩
  obtain ⟨K, sK, lK, nKc⟩ := twice Q oQ
  obtain ⟨W, bW, hWO, cW⟩ := place_crossbar h1 h2 h3 h4 h5 h6 h7 h8 nV nKc lK
  refine ⟨W, W, ⟨bW, fun Y oY => ?_⟩, bet_trivial h3 h4 O W, hWO, ?_⟩
  · obtain ⟨K', sK', lK', nK'⟩ := twice Y oY
    exact lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nK' (ncY Y oY).2
      (Or.inr (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cW)
        (sumA_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 nZ nZ sK sK'))) lK'
  · obtain ⟨J, inJ, cJ, gJ⟩ := sK
    exact ⟨J, inJ, cJ, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 gJ cW⟩

/-! ### The seed: S gives a triangle with positive defect -/

/-- A pair cannot have angle sum both 2R and less than 2R.  Footprint: A1–A9. -/
theorem sum2R_not_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A B C D E F : P} (nC : ¬ G.Col B A C)
    (s : G.Sum2R A B C D E F) (l : G.SumLt2R A B C D E F) : False := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  obtain ⟨X, bX, hX, c⟩ := s
  obtain ⟨X', bX', hX', l'⟩ := l
  have hAB : A ≠ B := fun e => nC (by rw [e]; exact Or.inr (Or.inr (bet_trivial h3 h4 C B)))
  have hCB : C ≠ B := c.2.1
  have o : G.Out B X X' := out_of_bet_bet h1 h2 h3 h4 h5 h6 h7 hX hX' hAB (bs bX) (bs bX')
  have c' : G.CongA X' B C D E F :=
    conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hX' hCB)
        (out_refl h3 h4 hX') (out_refl h3 h4 hCB) o (out_refl h3 h4 hCB)) c
  have nX' : ¬ G.Col B X' C := fun k =>
    nC (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX') (Or.inr (Or.inl (bet_trivial h3 h4 X' B)))
      (Or.inr (Or.inr bX')) k)
  exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nX' l' (conga_symm h1 h2 c')

/-- **Feet keep their order**: if y is beyond y₁ on the ray bq and x, x₁ on the ray bn stand
perpendicularly over y, y₁, then x is beyond x₁ (`feet_mono`, `foot_eq`).
Footprint: A1–A9. -/
theorem feet_order (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {B Q N Y1 Y X1 X : P} (nN : ¬ G.Col B Q N)
    (oY1 : G.Out B Y1 Q) (bY : G.Bet B Y1 Y) (hY : Y1 ≠ Y) (o1 : G.Out B X1 N)
    (o2 : G.Out B X N) (p1 : G.Per B Y1 X1) (p2 : G.Per B Y X) : G.Bet B X1 X ∧ X1 ≠ X := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have hBQ : B ≠ Q := ne_of_not_col h3 h4 h6 h7 nN
  have pf : ∀ {K Z : P}, G.Out B K Q → G.Per B K Z → ∀ U, G.Col B Q U → G.Per U K Z :=
    fun {K Z} oK pK U cU =>
      per_col h1 h2 h3 h4 h5 h6 h7 pK (Ne.symm oK.1)
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBQ (col_of_out h3 h4 h6 h7 (out_symm oK))
          (Or.inr (Or.inl (bet_trivial h3 h4 Q B))) cU)
  have hYB : Y ≠ B := fun e => oY1.1 (by rw [e] at bY; exact (h6 B Y1 bY).symm)
  have oY : G.Out B Y Q := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hYB, oY1.1, Or.inr bY⟩ oY1
  have hne : X1 ≠ X := fun e => hY (foot_eq h1 h2 h3 h4 h5 h6 h7
    (col_of_out h3 h4 h6 h7 (out_symm oY1)) (pf oY1 p1) (col_of_out h3 h4 h6 h7 (out_symm oY))
    (by rw [e]; exact pf oY p2))
  rcases (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o1 (out_symm o2)).2.2 with b | b
  · exact ⟨b, hne⟩
  · exfalso
    obtain ⟨b', -⟩ := feet_mono h1 h2 h3 h4 h5 h6 h7 h8 h9 nN o2 b (Ne.symm hne) oY (pf oY p2)
      oY1 (pf oY1 p1)
    exact hY (bet_antisymm h6 h7 (bs b') (bs bY))

/-- **Mixed cancellation**: if a + c ≤ m ≡ d + b and d ≤ c, then a ≤ b.  Footprint: A1–A9. -/
theorem sumA_le_mixed (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9)
    {A B C D E F G0 H I Ma Mb Mc Da Db Dc Ba Bb Bc Na Nb Nc : P}
    (nA : ¬ G.Col B A C) (nC : ¬ G.Col E D F) (nG : ¬ G.Col H G0 I) (nM : ¬ G.Col Mb Ma Mc)
    (nD : ¬ G.Col Db Da Dc) (nB : ¬ G.Col Bb Ba Bc) (nN : ¬ G.Col Nb Na Nc)
    (s : G.SumA A B C D E F G0 H I) (lG : G.LtA G0 H I Ma Mb Mc ∨ G.CongA G0 H I Ma Mb Mc)
    (s' : G.SumA Da Db Dc Ba Bb Bc Na Nb Nc) (cM : G.CongA Ma Mb Mc Na Nb Nc)
    (ldc : G.LtA Da Db Dc D E F ∨ G.CongA Da Db Dc D E F) :
    G.LtA A B C Ba Bb Bc ∨ G.CongA A B C Ba Bb Bc := by
  obtain ⟨K, sK, lK, nK⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nA nC nG nD s ldc
  have lKN : G.LtA A B K Na Nb Nc ∨ G.CongA A B K Na Nb Nc :=
    lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nM nN (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nG nM lK lG)
      (Or.inr cM)
  exact sumA_le_cancel h1 h2 h3 h4 h5 h6 h7 h8 h9 nA nB nD nK nN sK
    (sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nB nN s') lKN

/-- **Complements reverse the order**: if a + e ≡ θ + ψ and e < ψ, then θ < a.
Footprint: A1–A9. -/
theorem compl_lt (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9)
    {A B C E1 E2 E3 Ra Rb Rc T1 T2 T3 S1 S2 S3 Qa Qb Qc : P}
    (nA : ¬ G.Col B A C) (nE : ¬ G.Col E2 E1 E3) (nT : ¬ G.Col T2 T1 T3)
    (nS : ¬ G.Col S2 S1 S3) (nQ : ¬ G.Col Qb Qa Qc)
    (s1 : G.SumA A B C E1 E2 E3 Ra Rb Rc) (s2 : G.SumA T1 T2 T3 S1 S2 S3 Qa Qb Qc)
    (c : G.CongA Ra Rb Rc Qa Qb Qc) (l : G.LtA E1 E2 E3 S1 S2 S3) : G.LtA T1 T2 T3 A B C := by
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nA with l1 | c1 | l1
  · exact l1
  all_goals exfalso
  all_goals
    obtain ⟨K, sK, lK, nK⟩ := sumA_lta_right_ex h1 h2 h3 h4 h5 h6 h7 h8 nT nS nQ nE s2 l
  · obtain ⟨G1, H1, I1, sG, lG, nG⟩ :=
      sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nE nK nA sK (Or.inr (conga_symm h1 h2 c1))
    have cu := sumA_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 nA nE s1 sG
    rcases lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nG nK (Or.inr cu) lG with l2 | c2
    · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nK nQ l2 lK) c
    · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c2 lK) c
  · obtain ⟨G1, H1, I1, sG, lG, nG⟩ :=
      sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nT nE nK nA sK (Or.inl l1)
    have cu := sumA_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 nA nE s1 sG
    rcases lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nG nK (Or.inr cu) lG with l2 | c2
    · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nK nQ l2 lK) c
    · exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nQ (lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 c2 lK) c

/-- **The seed** (S): on an acute angle qbn whose perpendiculars to bq all meet bn, take y₁ on bq
with x₁ above it.  Some triangle b y x of the family has a smaller angle at x than bx₁y₁.
Otherwise the perpendicular x₁t to x₁y₁ would be parallel to bq: a ray x₁p at θ < R from x₁y₁
meets bq, because far out at y the angle y₁yx₁ is smaller than the complement of θ (`far_angle`),
and in the triangle x₁yx (`tri_le_acute`, with the angle at x at least bx₁y₁) the angle y₁x₁y is
at least the complement of y₁yx₁, hence more than θ.  Then x₁t ∥ y₁q would have angle sum 2R,
against S (`bolyai_14`).  Footprint: A1–A9 and A11. -/
theorem seed_defect (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hS : G.SPar) {B Q N Y1 X1 : P}
    (nN : ¬ G.Col B Q N) (oY1 : G.Out B Y1 Q) (oX1 : G.Out B X1 N) (p1 : G.Per B Y1 X1)
    (H : ∀ Y, G.Out B Y Q → ∃ X, G.Out B X N ∧ G.Per B Y X) :
    ∃ Y X, G.Out B Y Q ∧ G.Out B X N ∧ G.Per B Y X ∧ G.LtA B X Y B X1 Y1 := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  by_contra hc
  have hY1B : Y1 ≠ B := oY1.1
  have hX1B : X1 ≠ B := oX1.1
  have nT : ¬ G.Col B Y1 X1 := fun k =>
    nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1B) (Or.inr (Or.inl (bet_trivial h3 h4 X1 B)))
      (swap23 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hY1B)
        (Or.inr (Or.inl (bet_trivial h3 h4 Y1 B))) (col_of_out h3 h4 h6 h7 oY1) k))
      (col_of_out h3 h4 h6 h7 oX1))
  have hX1Y1 : X1 ≠ Y1 := fun e => nT (by rw [e]; exact Or.inl (bet_trivial h3 h4 B Y1))
  -- q₁ beyond y₁, and the perpendicular x₁t on q₁'s side
  obtain ⟨Q1, bQ1, hQ1⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 B Y1
  have nQ1 : ¬ G.Col X1 Y1 Q1 := fun k =>
    nT (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 hQ1 (col_rot k) (Or.inr (Or.inr bQ1))
      (Or.inr (Or.inl (bet_trivial h3 h4 Q1 Y1)))))
  obtain ⟨T, pT, osQT⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nQ1
  have nX1Y1T : ¬ G.Col X1 Y1 T := by obtain ⟨_, -, t⟩ := osQT; exact t.1
  have hTX1 : T ≠ X1 := fun e =>
    nX1Y1T (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Y1 X1)))
  have pQ1 : G.Per Q1 Y1 X1 :=
    per_col h1 h2 h3 h4 h5 h6 h7 p1 (Ne.symm hY1B) (Or.inr (Or.inr (bs bQ1)))
  -- x₁t ∥ y₁q₁
  have par : G.BolyaiPar X1 T Y1 Q1 := by
    refine ⟨fun k => nQ1 (col_rot (col_rot k)), hTX1, ?_, ?_⟩
    · rintro ⟨X, r1, r2⟩
      have c1 : G.Col X1 T X := by
        rcases r1 with e | o
        · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 T X1))
        · exact col_of_out h3 h4 h6 h7 (out_symm o)
      have c2 : G.Col Y1 Q1 X := by
        rcases r2 with e | o
        · rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Q1 Y1))
        · exact col_of_out h3 h4 h6 h7 (out_symm o)
      exact hX1Y1 (per_per_eq h1 h2 h3 h4 h5 h6 h7
        (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 pT) hTX1 c1)
        (per_col h1 h2 h3 h4 h5 h6 h7 pQ1 (Ne.symm hQ1) c2))
    · intro Pp inP noP
      by_cases oP : G.Out X1 Pp Y1
      · exact ⟨Y1, Or.inr (out_symm oP), Or.inl rfl⟩
      have nPT : ¬ G.Col X1 Pp T := fun k =>
        inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 nX1Y1T inP noP (swap23 k)
      have nθ : ¬ G.Col X1 Y1 Pp :=
        inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nX1Y1T (swap23 k))
          (inangle_symm h3 h4 h6 h7 inP) oP
      -- far out on y₁q₁ the angle y₁yx₁ is below the complement p x₁ t of θ
      obtain ⟨Y, oY, lY⟩ := far_angle h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
        (per_symm h1 h2 h3 h4 h5 h6 h7 pQ1) hX1Y1 (Ne.symm hQ1) nPT
      have hYY1 : Y ≠ Y1 := oY.1
      have bY : G.Bet B Y1 Y := by
        rcases oY.2.2 with b | b
        · exact bet_inner_trans h3 h4 h6 h7 bQ1 b
        · exact bet_exch3 h1 h2 h3 h4 h5 h6 h7 bQ1 (bet_outer_trans h1 h2 h3 h4 h5 h6 h7 bQ1 b hQ1)
      have hYB : Y ≠ B := fun e => hY1B (by rw [e] at bY; exact (h6 B Y1 bY).symm)
      have oYQ : G.Out B Y Q :=
        out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hYB, hY1B, Or.inr bY⟩ oY1
      obtain ⟨X, oX, pX⟩ := H Y oYQ
      obtain ⟨bX1X, hX1X⟩ :=
        feet_order h1 h2 h3 h4 h5 h6 h7 h8 h9 nN oY1 bY (Ne.symm hYY1) oX1 oX p1 pX
      -- the triangle x₁ y x
      have nY : ¬ G.Col B Y X1 := fun k =>
        nT (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYB) (Or.inr (Or.inl (bet_trivial h3 h4 Y B)))
          (Or.inr (Or.inl (bs bY))) k)
      have hBY : B ≠ Y := Ne.symm hYB
      have hX1Y : X1 ≠ Y := fun e => nY (by rw [e]; exact Or.inl (bet_trivial h3 h4 B Y))
      have hXB : X ≠ B := oX.1
      have hXY : X ≠ Y := fun e => nY (by rw [← e]; exact Or.inr (Or.inl (bs bX1X)))
      have hYX : Y ≠ X := Ne.symm hXY
      have nXBY : ¬ G.Col X B Y := fun k =>
        nY (col_rot (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXB) (col_swap h3 h4 h6 h7 k)
          (Or.inr (Or.inl (bs bX1X))) (Or.inr (Or.inl (bet_trivial h3 h4 X B))))))
      have ge := not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 nXBY (fun k => nT (col_rot k))
        (fun l => hc ⟨Y, X, oYQ, oX, pX, l⟩)
      have nTr : ¬ G.Col Y X X1 := fun k =>
        nY (col_swap h3 h4 h6 h7 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1X) (col_rot k)
          (Or.inl (bs bX1X)) (Or.inl (bet_trivial h3 h4 X X1))))
      have nYX1X : ¬ G.Col Y X1 X := fun k => nTr (swap23 k)
      have nXYX1 : ¬ G.Col X Y X1 := fun k => nTr (col_swap h3 h4 h6 h7 k)
      have nYBX1 : ¬ G.Col Y B X1 := fun k => nY (col_swap h3 h4 h6 h7 k)
      have nYBX : ¬ G.Col Y B X := fun k => nXBY (col_rot (col_rot (col_swap h3 h4 h6 h7 k)))
      have nX1Y1Y : ¬ G.Col X1 Y1 Y := fun k =>
        nT (col_rot (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hYY1) (col_rot k) (Or.inr (Or.inr bY))
          (Or.inr (Or.inl (bet_trivial h3 h4 Y Y1)))))
      have inX1 : G.InAngle X1 B Y X := ⟨hBY, hXY, hX1Y, X1, bX1X, Or.inr (out_refl h3 h4 hX1Y)⟩
      have sY : G.SumA B Y X1 X1 Y X B Y X := sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inX1
      have sY' : G.SumA X1 Y X B Y X1 B Y X := sumA_comm h1 h2 h3 h4 h5 h6 h7 h8 h9 nYX1X nYBX sY
      have aQ : G.Acute X1 Y X :=
        ⟨B, Y, X, pX, hBY, hXY, sumA_lta h1 h2 h3 h4 h5 h6 h7 h8 nYBX1 nYBX sY'⟩
      have cX : G.CongA X1 X Y B X Y :=
        conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hX1X hYX)
          (out_refl h3 h4 hX1X) (out_refl h3 h4 hYX) ⟨Ne.symm hXB, hX1X, Or.inr (bs bX1X)⟩
          (out_refl h3 h4 hYX)
      have aR : G.Acute X1 X Y :=
        ⟨B, Y, X, pX, hBY, hXY, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 cX
          (per_acute h1 h2 h3 h4 h5 h6 h7 h8 pX hBY hXY)⟩
      obtain ⟨G0, H0, I0, sT, lT, nK⟩ :=
        tri_le_acute h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nTr aQ aR (bs bX1X) (Ne.symm hX1B)
      -- x₁yx ≤ y₁x₁y
      have sM : G.SumA B X1 Y1 Y1 X1 Y B X1 Y :=
        sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8
          ⟨Ne.symm hX1B, Ne.symm hX1Y, Ne.symm hX1Y1, Y1, bY, Or.inr (out_refl h3 h4 (Ne.symm hX1Y1))⟩
      have cBX : G.CongA B X Y Y X X1 :=
        conga_trans h1 h2 h3 h4 h5 h6 h7 h8
          (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hXB) hYX)
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hYX (Ne.symm hXB))
            (out_refl h3 h4 hYX) (out_refl h3 h4 (Ne.symm hXB)) (out_refl h3 h4 hYX)
            ⟨hX1X, Ne.symm hXB, Or.inl (bs bX1X)⟩)
      have lab := sumA_le_mixed h1 h2 h3 h4 h5 h6 h7 h8 h9 nYX1X nXYX1 nK
        (fun k => nY (col_swap h3 h4 h6 h7 (col_rot k))) (fun k => nT (col_rot k)) nX1Y1Y
        (fun k => nY (col_rot k)) sT lT sM
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX1Y) (Ne.symm hX1B))
        (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nXBY nXYX1 ge (Or.inr cBX))
      -- θ < x₁yx ≤ y₁x₁y
      have s1 : G.SumA X1 Y X Y1 Y X1 B Y X :=
        sumA_conga_right h1 h2 h3 h4 h5 h6 h7 h8 sY'
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hBY hX1Y)
            (out_refl h3 h4 hBY) (out_refl h3 h4 hX1Y) ⟨Ne.symm hYY1, hBY, Or.inl (bs bY)⟩
            (out_refl h3 h4 hX1Y))
      have lθ := compl_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 nYX1X
        (fun k => nX1Y1Y (swap23 (col_rot (col_rot k)))) nθ nPT nX1Y1T s1
        (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inP)
        (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hBY hXY (Ne.symm hX1Y1) hTX1 pX pT) lY
      have lθ' : G.LtA Y1 X1 Pp Y1 X1 Y := by
        rcases lab with l | c
        · exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nYX1X nX1Y1Y lθ l
        · exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nYX1X lθ c
      -- so x₁p crosses y₁y
      obtain ⟨P2, inP2, -, cP2⟩ := lθ'
      have nP2 : ¬ G.Col X1 Y1 P2 :=
        ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP2) nθ
      have osPT : G.OS X1 Y1 Pp T := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nX1Y1T inP nθ
      have osQY : G.OS X1 Y1 Q1 Y :=
        os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_refl h1 h2 h3 h4 h5 h6 h7 h8 nQ1)
          (Or.inl (bet_trivial h3 h4 X1 Y1)) (out_symm oY)
      have osYP2 : G.OS X1 Y1 P2 Y := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nX1Y1Y inP2 nP2
      have osPP2 : G.OS X1 Y1 Pp P2 :=
        os_trans h1 h2 h3 h4 h5 h6 h7 h8 osPT
          (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osQT)
            (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osQY (os_symm osYP2)))
      have oPP2 : G.Out X1 Pp P2 := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cP2 osPP2
      obtain ⟨-, -, -, Xc, bXc, hXc⟩ :=
        inangle_out_inner h1 h2 h3 h4 h5 h6 h7 h8 inP2 (out_symm oPP2)
      have oXc : G.Out X1 Xc Pp := by
        rcases hXc with e | o
        · rw [e] at bXc
          exact (nX1Y1Y (Or.inr (Or.inr (bs bXc)))).elim
        · exact o
      refine ⟨Xc, Or.inr oXc, ?_⟩
      by_cases hXY1 : Xc = Y1
      · exact Or.inl hXY1
      · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hXY1, hYY1, Or.inl bXc⟩ oY)
  -- the parallel pair x₁t, y₁q₁ has angle sum 2R — against S
  obtain ⟨X0, bX0, hX0⟩ := extend_distinct h1 h2 h3 h4 h6 h7 h8 Y1 X1
  have s2R : G.Sum2R Y1 X1 T X1 Y1 Q1 :=
    ⟨X0, bX0, Ne.symm hX0,
      l11_16 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hX0) hTX1 hX1Y1 (Ne.symm hQ1)
        (per_col h1 h2 h3 h4 h5 h6 h7 pT (Ne.symm hX1Y1) (Or.inr (Or.inr (bs bX0))))
        (per_symm h1 h2 h3 h4 h5 h6 h7 pQ1)⟩
  obtain ⟨A0, B0, M0, N0, par0, lt0⟩ := hS
  exact sum2R_not_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 nX1Y1T s2R
    (bolyai_14 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 par0 lt0 par)

/-- **In S a perpendicular misses** (§19, the step Bolyai leaves to §18): on an acute angle qbn,
some perpendicular to bq misses the ray bn.  Otherwise mark the defect δ of every right triangle
b y x of the family (x on bn over y on bq) on the crossbar tn of the right angle qbt (bt ⟂ bq):
nbw ≡ bxy, so δ = wbt.  By S some δ is proper (`seed_defect`); doubling by to by₂ at least doubles
it and keeps it proper (`gamma_lt`, `defect_doubling`); and that is impossible by the
Archimedean property of angles (`angle_dbl_bound`).  Footprint: A1–A9, A11 and S. -/
theorem perp_misses_S (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hS : G.SPar) {B Q N : P}
    (nN : ¬ G.Col B Q N) (ac : G.Acute N B Q) :
    ∃ Y, G.Out B Y Q ∧ ∀ X, G.Out B X N → ¬ G.Per B Y X := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm h3 h4 h6 h7 h
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  by_contra hc
  have H : ∀ Y, G.Out B Y Q → ∃ X, G.Out B X N ∧ G.Per B Y X := fun Y oY => by
    by_contra h'
    exact hc ⟨Y, oY, fun X oX pX => h' ⟨X, oX, pX⟩⟩
  have hBQ : B ≠ Q := ne_of_not_col h3 h4 h6 h7 nN
  have hQB : Q ≠ B := Ne.symm hBQ
  have hNB : N ≠ B := fun e => nN (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
  -- the perpendicular bt; ε = nbt is the complement of qbn
  obtain ⟨T, pT, osT⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nN
  have nT0 : ¬ G.Col B Q T := by obtain ⟨_, -, t⟩ := osT; exact t.1
  have hTB : T ≠ B := fun e => nT0 (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 Q B)))
  obtain ⟨X0, Y0, Z0, pR0, hX0, hZ0, l0⟩ := ac
  have nR0 : ¬ G.Col Y0 X0 Z0 := fun k => by
    rcases per_col_eq h1 h2 h3 h4 h5 h6 h7 pR0 (col_swap h3 h4 h6 h7 k) with e | e
    · exact hX0 e
    · exact hZ0 e
  have lQN : G.LtA Q B N Q B T :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hQB hNB)
      (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nR0 l0
        (l11_16 h1 h2 h3 h4 h5 h6 h7 h8 hX0 hZ0 hQB hTB pR0 pT))
  have inN : G.InAngle N Q B T := by
    obtain ⟨P0, inP0, -, cP0⟩ := lQN
    have nP0 : ¬ G.Col B Q P0 := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP0) nN
    have osP0 : G.OS B Q P0 T := inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nT0 inP0 nP0
    have oN : G.Out B N P0 :=
      conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 cP0 (os_trans h1 h2 h3 h4 h5 h6 h7 h8 osT (os_symm osP0))
    exact inangle_out_inner h1 h2 h3 h4 h5 h6 h7 h8 inP0 (out_symm oN)
  have noNT : ¬ G.Out B N T := fun o =>
    lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nT0 lQN
      (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hQB hNB)
        (out_refl h3 h4 hQB) (out_refl h3 h4 hNB) (out_refl h3 h4 hQB) (out_symm o))
  have nTN : ¬ G.Col B T N := inangle_ncol h1 h2 h3 h4 h5 h6 h7 h8 nT0 inN noNT
  have nE : ¬ G.Col B N T := fun k => nTN (swap23 k)
  have sNT : G.SumA Q B N N B T Q B T := sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 inN
  -- points of the crossbar tn
  have hTN : T ≠ N := fun e => nE (by rw [e]; exact Or.inl (bet_trivial h3 h4 B N))
  have nc : ∀ Z, G.Bet T Z N → Z ≠ T → ¬ G.Col B T Z := fun Z b hZ k =>
    nTN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZ) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 Z T))) (Or.inl b))
  have ncN : ∀ Z, G.Bet T Z N → Z ≠ N → ¬ G.Col B N Z := fun Z b hZ k =>
    nE (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm hZ) (col_rot k)
      (Or.inr (Or.inl (bet_trivial h3 h4 Z N))) (Or.inl (bs b)))
  have nc2 : ∀ X Y, G.Bet T X N → G.Bet T Y N → X ≠ Y → ¬ G.Col B X Y :=
    fun X Y bX bY hXY k => by
      have cX : G.Col T N X := Or.inr (Or.inl (bs bX))
      have cY : G.Col T N Y := Or.inr (Or.inl (bs bY))
      exact nTN (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXY (col_rot k)
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hTN cX cY (Or.inr (Or.inl (bet_trivial h3 h4 N T))))
        (col3 h1 h2 h3 h4 h5 h6 h7 h8 hTN cX cY (Or.inl (bet_trivial h3 h4 T N))))
  have neB : ∀ Z, G.Bet T Z N → Z ≠ T → Z ≠ B := fun Z b hZ e =>
    nc Z b hZ (by rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 T B)))
  -- the family of right triangles b y x: bxy ≤ ε, and α + ε = R
  have fam : ∀ Y X, G.Out B Y Q → G.Out B X N → G.Per B Y X →
      ¬ G.Col B Y X ∧ G.SumA Y B X N B T Q B T ∧ (G.LtA B X Y N B T ∨ G.CongA B X Y N B T) :=
    fun Y X oY oX pX => by
      have nYX : ¬ G.Col B Y X := fun k =>
        nN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oX.1) (Or.inr (Or.inl (bet_trivial h3 h4 X B)))
          (swap23 (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oY.1)
            (Or.inr (Or.inl (bet_trivial h3 h4 Y B))) (col_of_out h3 h4 h6 h7 oY) k))
          (col_of_out h3 h4 h6 h7 oX))
      have sE : G.SumA Y B X N B T Q B T :=
        sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nN nT0 sNT
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hQB hNB)
            (out_refl h3 h4 hQB) (out_refl h3 h4 hNB) oY oX)
      have pTY : G.Per T B Y :=
        per_symm h1 h2 h3 h4 h5 h6 h7
          (per_col h1 h2 h3 h4 h5 h6 h7 pT hQB (col_of_out h3 h4 h6 h7 (out_symm oY)))
      have osXT : G.OS B Y X T :=
        os_sub h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oY.1) (Or.inr (Or.inl (bet_trivial h3 h4 Y B)))
          (col_of_out h3 h4 h6 h7 oY) hBQ
          (os_symm (os_out h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osT)
            (Or.inr (Or.inl (bet_trivial h3 h4 Q B))) (out_symm oX)))
      have nBTX : ¬ G.Col B T X := fun k =>
        nTN (col3 h1 h2 h3 h4 h5 h6 h7 h8 (Ne.symm oX.1) (Or.inr (Or.inl (bet_trivial h3 h4 X B)))
          (swap23 k) (col_of_out h3 h4 h6 h7 oX))
      have le1 := not_lta_cases h1 h2 h3 h4 h5 h6 h7 h8 h9 nBTX (fun k => nYX (col_rot k))
        (right_tri_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nYX pX pTY hTB osXT)
      have cTX : G.CongA T B X N B T :=
        conga_trans h1 h2 h3 h4 h5 h6 h7 h8
          (conga_out h1 h2 h3 h4 h5 h6 h7 h8 (conga_refl h1 h2 h3 h4 h5 h6 h7 h8 hTB hNB)
            (out_refl h3 h4 hTB) oX (out_refl h3 h4 hTB) (out_refl h3 h4 hNB))
          (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hTB hNB)
      exact ⟨nYX, sE, lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nBTX nE le1 (Or.inr cTX)⟩
  -- a mark w of tn with nbw ≡ bxy gives bxy + wbt = ε
  have markS : ∀ {W A0 B0 C0 : P}, G.Bet T W N → W ≠ N → G.CongA A0 B0 C0 N B W →
      G.SumA A0 B0 C0 W B T N B T := fun {W A0 B0 C0} bW hWN cW => by
    have hWB : W ≠ B := fun e => nTN (by rw [e] at bW; exact Or.inr (Or.inr (bs bW)))
    exact sumA_conga_left h1 h2 h3 h4 h5 h6 h7 h8 h9 (ncN W bW hWN) nE
      (sumA_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨hNB, hTB, hWB, W, bs bW, Or.inr (out_refl h3 h4 hWB)⟩)
      (conga_symm h1 h2 cW)
  have mark : ∀ Y X, G.Out B Y Q → G.Out B X N → G.Per B Y X →
      ∃ W, G.Bet T W N ∧ W ≠ N ∧ G.CongA B X Y N B W ∧ G.SumA B X Y W B T N B T :=
    fun Y X oY oX pX => by
      obtain ⟨nYX, -, le⟩ := fam Y X oY oX pX
      obtain ⟨W, bW, hWN, cW⟩ := place_crossbar h1 h2 h3 h4 h5 h6 h7 h8 nE (fun k => nYX (col_rot k)) le
      exact ⟨W, bs bW, hWN, cW, markS (bs bW) hWN cW⟩
  -- the seed
  obtain ⟨X1, oX1, p1⟩ := H Q (out_refl h3 h4 hQB)
  obtain ⟨Y, X, oY, oX, pX, lt⟩ :=
    seed_defect h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hS nN (out_refl h3 h4 hQB) oX1 p1 H
  obtain ⟨nQX1, -, le1⟩ := fam Q X1 (out_refl h3 h4 hQB) oX1 p1
  have lε : G.LtA B X Y N B T := by
    rcases le1 with l | c
    · exact lta_trans h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nQX1 (col_rot k)) nE lt l
    · exact lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nQX1 (col_rot k)) lt c
  obtain ⟨W0, bW0, hW0N, cW0, -⟩ := mark Y X oY oX pX
  have hW0T : W0 ≠ T := fun e => by
    rw [e] at cW0; exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nE lε cW0
  refine angle_dbl_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nTN
    {Z | G.Bet T Z N ∧ ∃ Y X W, G.Out B Y Q ∧ G.Out B X N ∧ G.Per B Y X ∧ G.Bet T W N ∧
      W ≠ N ∧ G.CongA B X Y N B W ∧ G.Bet T Z W}
    (fun Z hZ => by obtain ⟨b, -⟩ := hZ; exact b)
    ⟨bW0, Y, X, W0, oY, oX, pX, bW0, hW0N, cW0, bet_trivial h3 h4 T W0⟩ hW0T ?_
  -- the doubling
  intro Z hZ hZT
  obtain ⟨bZ, Y, X, W, oY, oX, pX, bW, hWN, cW, bZW⟩ := hZ
  have hWT : W ≠ T := fun e => hZT (by rw [e] at bZW; exact (h6 T Z bZW).symm)
  obtain ⟨nYX, sE, -⟩ := fam Y X oY oX pX
  have nδ1 : ¬ G.Col B W T := fun k => nc W bW hWT (swap23 k)
  have s1 : G.SumA B X Y W B T N B T := markS bW hWN cW
  obtain ⟨Y2, mY⟩ := reflect_exists h1 h2 h4 Y B
  have bY : G.Bet B Y Y2 := mY.1
  have hYB : Y ≠ B := oY.1
  have hYY2 : Y ≠ Y2 := fun e => hYB (by rw [← e] at mY; exact (h3 B Y Y mY.2).symm)
  have hY2B : Y2 ≠ B := fun e => hYB (by rw [e] at bY; exact (h6 B Y bY).symm)
  have oY2 : G.Out B Y2 Q := out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hY2B, hYB, Or.inr bY⟩ oY
  obtain ⟨X2, oX2, pX2⟩ := H Y2 oY2
  obtain ⟨b12, h12⟩ := feet_order h1 h2 h3 h4 h5 h6 h7 h8 h9 nN oY bY hYY2 oX oX2 pX pX2
  have glt : G.LtA B X2 Y2 N B T :=
    gamma_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nYX mY pX pX2 b12 h12 nE nδ1 sE pT s1
  obtain ⟨W2, bW2, hW2N, cW2, s2⟩ := mark Y2 X2 oY2 oX2 pX2
  have hW2T : W2 ≠ T := fun e => by
    rw [e] at cW2; exact lta_not_conga h1 h2 h3 h4 h5 h6 h7 h8 h9 nE glt cW2
  have nδ2 : ¬ G.Col B W2 T := fun k => nc W2 bW2 hW2T (swap23 k)
  obtain ⟨Da, Db, Dc, sD, lD, nD⟩ :=
    defect_doubling h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nYX mY pX pX2 b12 h12 nE nδ1 nδ2 sE pT s1 s2
  -- tbz ≤ δ₁, so 2·tbz ≤ 2δ₁ ≤ δ₂
  have hWB : W ≠ B := neB W bW hWT
  have hZB : Z ≠ B := neB Z bZ hZT
  have nTZ : ¬ G.Col B T Z := nc Z bZ hZT
  have lZ : G.LtA T B Z W B T ∨ G.CongA T B Z W B T := by
    by_cases hZW : Z = W
    · rw [hZW]; exact Or.inr (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hTB hWB)
    · exact Or.inl (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 (nc W bW hWT)
        (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 ⟨hTB, hWB, hZB, Z, bZW, Or.inr (out_refl h3 h4 hZB)⟩
          (fun o => nc2 Z W bZ bW hZW (col_of_out h3 h4 h6 h7 o)))
        (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 hTB hWB))
  obtain ⟨E1a, E1b, E1c, sE1, lE1, nE1⟩ :=
    sumA_le_left h1 h2 h3 h4 h5 h6 h7 h8 h9 nδ1 nδ1 nD nTZ sD lZ
  obtain ⟨K, sK, lK, nK⟩ := sumA_le_right h1 h2 h3 h4 h5 h6 h7 h8 nTZ nδ1 nE1 nTZ sE1 lZ
  have lK2 : G.LtA T B K T B W2 ∨ G.CongA T B K T B W2 :=
    lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nδ2 (nc W2 bW2 hW2T)
      (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nD nδ2 (lec_trans h1 h2 h3 h4 h5 h6 h7 h8 nE1 nD lK lE1) lD)
      (Or.inr (conga_pseudo_refl h1 h2 h3 h4 h5 h6 h7 h8 (neB W2 bW2 hW2T) hTB))
  obtain ⟨W', bW', hW'T, cW'⟩ := place_crossbar h1 h2 h3 h4 h5 h6 h7 h8 (nc W2 bW2 hW2T) nK lK2
  refine ⟨W2, W', ⟨bW2, Y2, X2, W2, oY2, oX2, pX2, bW2, hW2N, cW2, bet_trivial h3 h4 T W2⟩,
    bW', hW'T, ?_⟩
  obtain ⟨J, inJ, cJ, gJ⟩ := sK
  exact ⟨J, inJ, cJ, conga_trans h1 h2 h3 h4 h5 h6 h7 h8 gJ cW'⟩

/-- **Bolyai, Appendix §19, second half, in S** ("…quaevis alia recta bq … L … secabit"): in S,
every ray bq making an acute angle with the axis bn carries a point c ≠ b corresponding to b —
the point of L on bq.  The perpendicular that misses (`perp_misses_S`) gives the limiting
perpendicular and its mirror image (`perp_miss_corr`).  Footprint: A1–A9, A11 and S. -/
theorem bolyai_19_S (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) (h11 : G.A11) (hS : G.SPar) {B Q N : P}
    (nN : ¬ G.Col B Q N) (ac : G.Acute N B Q) : ∃ C R, G.Out B C Q ∧ G.Corr C R B N := by
  obtain ⟨Y, oY, miss⟩ := perp_misses_S h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hS nN ac
  exact perp_miss_corr h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 nN ac oY miss

/-- **Bolyai, Appendix §20** ("Per quaevis 2 puncta in F linea L determinatur"): for b ≏ a there
is a plane through am and b — it holds the axis bn too, so its L-line passes through a and b with
both axes in its plane — and every plane through a, m and b has the same points.  So two points of
F determine one L-line.  Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem bolyai_20 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3) {A M B N : P} (h : G.Corr B N A M) :
    ∃ P0 Q0, P0 ≠ Q0 ∧ G.LCurve A M P0 Q0 A ∧ G.LCurve A M P0 Q0 B ∧ G.Cong M P0 M Q0 ∧
      G.Cong N P0 N Q0 ∧ ∀ P1 Q1, P1 ≠ Q1 → G.Cong A P1 A Q1 → G.Cong M P1 M Q1 →
        G.Cong B P1 B Q1 → ∀ X, (G.Cong X P0 X Q0 ↔ G.Cong X P1 X Q1) := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  refine ⟨P0, Q0, hPQ, ⟨Or.inl rfl, hA⟩, ⟨Or.inr ⟨N, h⟩, hB⟩, hM,
    par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h.1, fun P1 Q1 hPQ1 hA1 hM1 hB1 X => ⟨fun hX => ?_, fun hX => ?_⟩⟩
  · exact plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hB hA1 hM1 hB1 h.1.1 hX
  · exact plane_eq h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA1 hM1 hB1 hA hM hB h.1.1 hX

/-! ### Toward §21: §9 for any two corresponding parallels

The formalized §9 (`bolyai_9`) puts a at the foot of the perpendicular from b to am.  For two
L-lines through corresponding points a and b, §21 needs it with the plane through am
perpendicular to the plane of am and bn, and with the angle at bn measured anywhere on bn.  The
tools: the parallel may start at any point of am (`par_start3`), the angle of two half-planes is
the same at every point of their common line (`dihedral_move`, from §20's `dihedral_const`), and
the plane through am perpendicular to that plane is the plane perpendicular to ba' at the foot
a' of b (`perp_plane_char`). -/

/-- The parallel bn ∥ am is a parallel to a'm' for any point a' of the line am, with m' on the
line am ahead of a' (`line_ahead`, `bolyai_par_tgt` in the plane of am and b).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem par_start3 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N A' : P} (h : G.BolyaiPar B N A M) (cA' : G.Col A M A') :
    ∃ M', G.BolyaiPar B N A' M' ∧ G.Col A M M' := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hB⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have hN := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA hM hB h
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1
  obtain ⟨W, oW, hE, hWE⟩ := line_ahead h1 h2 h3 h4 h5 h6 h7 h8 hAM cA'
  have cW : G.Col A M W := col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 oW)))
  have hA'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA hM
  have hW0 := plane_col h1 h2 h3 h4 h5 h6 h7 cW hAM hA hM
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA hM hB h.1
  exact ⟨W, par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A', hA'0⟩)
    (m := ⟨W, hW0⟩)
    (bolyai_par_tgt a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (M := ⟨M, hM⟩)
      (N := ⟨N, hN⟩) (E := ⟨A', hA'0⟩) (W := ⟨W, hW0⟩)
      (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB⟩) (n := ⟨N, hN⟩) (a := ⟨A, hA⟩) (m := ⟨M, hM⟩) h)
      ⟨fun e => oW.1 (congrArg Subtype.val e), fun e => oW.2.1 (congrArg Subtype.val e), oW.2.2⟩
      hE (fun e => hWE (congrArg Subtype.val e))), cW⟩

/-- A perpendicular to a line ok of a plane at o, in the plane, on the side of a given point x.
Footprint: A1–A8. -/
theorem perp_at_side (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) {P0 Q0 O K X : P} (hOK : O ≠ K)
    (hO : G.Cong O P0 O Q0) (hK : G.Cong K P0 K Q0) (hX : G.Cong X P0 X Q0)
    (nX : ¬ G.Col O K X) :
    ∃ Q, G.Cong Q P0 Q Q0 ∧ (∀ U, G.Col O K U → G.Per U O Q) ∧ Q ≠ O ∧ G.OS O K X Q := by
  obtain ⟨Q, pQ, osQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nX
  have nQ : ¬ G.Col O K Q := by obtain ⟨_, -, t⟩ := osQ; exact t.1
  refine ⟨Q, os_in_plane h1 h2 h3 h4 h5 h6 h7 hOK hO hK hX (os_symm osQ),
    fun U cU => per_col h1 h2 h3 h4 h5 h6 h7 pQ (Ne.symm hOK) cU, ?_, osQ⟩
  intro e; apply nQ; rw [e]; exact Or.inr (Or.inl (bet_trivial h3 h4 K O))

/-- **The angle of two half-planes is the same at every point of their common line** (§20): with
cy, cz perpendicular to bn at c and c'y', c'z' at c', y' on y's side and z' on z's side of bn,
ycz ≡ y'c'z' (`dihedral_const`; through a third point of bn when c = c').
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem dihedral_move (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {B N C C' Y Z Y' Z' : P} (hBN : B ≠ N) (cC : G.Col B N C) (cC' : G.Col B N C')
    (pY : ∀ U, G.Col B N U → G.Per U C Y) (pZ : ∀ U, G.Col B N U → G.Per U C Z)
    (pY' : ∀ U, G.Col B N U → G.Per U C' Y') (pZ' : ∀ U, G.Col B N U → G.Per U C' Z')
    (hYC : Y ≠ C) (hZC : Z ≠ C) (hY'C' : Y' ≠ C') (hZ'C' : Z' ≠ C')
    (sY : G.OS B N Y Y') (sZ : G.OS B N Z Z') : G.CongA Y C Z Y' C' Z' := by
  have cB : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
  have cN : G.Col B N N := Or.inl (bet_trivial h3 h4 B N)
  have core : ∀ {C1 C2 Y1 Z1 Y2 Z2 : P}, G.Col B N C1 → G.Col B N C2 → C1 ≠ C2 →
      (∀ U, G.Col B N U → G.Per U C1 Y1) → (∀ U, G.Col B N U → G.Per U C1 Z1) →
      (∀ U, G.Col B N U → G.Per U C2 Y2) → (∀ U, G.Col B N U → G.Per U C2 Z2) →
      Y1 ≠ C1 → Z1 ≠ C1 → Y2 ≠ C2 → Z2 ≠ C2 → G.OS B N Y1 Y2 → G.OS B N Z1 Z2 →
      G.CongA Y1 C1 Z1 Y2 C2 Z2 := by
    intro C1 C2 Y1 Z1 Y2 Z2 c1 c2 hC p1 p2 p3 p4 n1 n2 n3 n4 s1 s2
    have l1 : G.Col C1 C2 B := col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN c1 c2 cB
    have l2 : G.Col C1 C2 N := col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN c1 c2 cN
    exact dihedral_const h1 h2 h3 h4 h5 h6 h7 h8 hup hn hC
      (per_symm h1 h2 h3 h4 h5 h6 h7 (p1 C2 c2)) (per_symm h1 h2 h3 h4 h5 h6 h7 (p2 C2 c2))
      (per_symm h1 h2 h3 h4 h5 h6 h7 (p3 C1 c1)) (per_symm h1 h2 h3 h4 h5 h6 h7 (p4 C1 c1))
      n1 n2 n3 n4 (os_sub h1 h2 h3 h4 h5 h6 h7 h8 hC l1 l2 hBN s1)
      (os_sub h1 h2 h3 h4 h5 h6 h7 h8 hC l1 l2 hBN s2)
  by_cases e : C = C'
  · obtain ⟨O, cO, hOC⟩ : ∃ O, G.Col B N O ∧ O ≠ C := by
      by_cases eB : B = C
      · exact ⟨N, cN, fun e' => hBN (eB.trans e'.symm)⟩
      · exact ⟨B, cB, eB⟩
    have perpO : ∀ X, ¬ G.Col B N X → ∃ Q, (∀ U, G.Col B N U → G.Per U O Q) ∧ Q ≠ O ∧
        G.OS B N X Q := by
      intro X nX
      have nOCX : ¬ G.Col O C X := fun k =>
        nX (col3 h1 h2 h3 h4 h5 h6 h7 h8 hOC (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cO cC cB)
          (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cO cC cN) k)
      obtain ⟨Q, pQ, osQ⟩ := l10_15 h1 h2 h3 h4 h5 h6 h7 h8 nOCX
      have nQ : ¬ G.Col O C Q := by obtain ⟨_, -, t⟩ := osQ; exact t.1
      refine ⟨Q, fun U cU => per_col h1 h2 h3 h4 h5 h6 h7 pQ (Ne.symm hOC)
          (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cO cC cU), ?_,
        os_sub h1 h2 h3 h4 h5 h6 h7 h8 hBN cO cC hOC osQ⟩
      intro e'; apply nQ; rw [e']; exact Or.inr (Or.inl (bet_trivial h3 h4 C O))
    have nY : ¬ G.Col B N Y := fun k => hYC (per_self h1 h2 h3 h4 h5 h6 h7 (pY Y k))
    have nZ : ¬ G.Col B N Z := fun k => hZC (per_self h1 h2 h3 h4 h5 h6 h7 (pZ Z k))
    obtain ⟨Y2, pY2, hY2, sY2⟩ := perpO Y nY
    obtain ⟨Z2, pZ2, hZ2, sZ2⟩ := perpO Z nZ
    have hOC' : O ≠ C' := by rw [← e]; exact hOC
    exact conga_trans h1 h2 h3 h4 h5 h6 h7 h8
      (core cC cO (Ne.symm hOC) pY pZ pY2 pZ2 hYC hZC hY2 hZ2 sY2 sZ2)
      (core cO cC' hOC' pY2 pZ2 pY' pZ' hY2 hZ2 hY'C' hZ'C'
        (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm sY2) sY)
        (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm sZ2) sZ))
  · exact core cC cC' e pY pZ pY' pZ' hYC hZC hY'C' hZ'C' sY sZ

/-- **The plane through am perpendicular to the plane of am and b** is the plane perpendicular
to ba' at the foot a' of b on am: every x with ba'x right lies in it.  Both planes hold am and
are perpendicular to the plane of am and b (the second through the normal raised at a' in the
first: `plane_perp_foot`), so they agree (`planePerp_same`).
Footprint: A1–A8, `Upper3` and `Normal3`. -/
theorem perp_plane_char (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 A M B A' X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0)
    (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1) (pτ : G.PlanePerp P1 Q1 P0 Q0)
    (nB : ¬ G.Col A M B) (cA' : G.Col A M A') (fA' : ∀ U, G.Col A M U → G.Per U A' B)
    (pX : G.Per B A' X) : G.Cong X P1 X Q1 := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 nB
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have hA'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA0 hM0
  have hA'1 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA1 hM1
  obtain ⟨K, cK, hKA'⟩ : ∃ K, G.Col A M K ∧ K ≠ A' := by
    by_cases e : A = A'
    · exact ⟨M, cAMM, fun e' => hAM (e.trans e'.symm)⟩
    · exact ⟨A, cAMA, e⟩
  have hA'K : A' ≠ K := Ne.symm hKA'
  have hK0 := plane_col h1 h2 h3 h4 h5 h6 h7 cK hAM hA0 hM0
  have hK1 := plane_col h1 h2 h3 h4 h5 h6 h7 cK hAM hA1 hM1
  have lA : G.Col A' K A := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cK cAMA
  have lM : G.Col A' K M := col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cK cAMM
  have toAM : ∀ {U : P}, G.Col A' K U → G.Col A M U := fun k => col3 h1 h2 h3 h4 h5 h6 h7 h8 hA'K lA lM k
  have fromAM : ∀ {U : P}, G.Col A M U → G.Col A' K U := fun k => col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cA' cK k
  -- a point of τ off α
  have pτ' := pτ
  obtain ⟨Z, Y, U, V, hZ1, -, hY0, hU0, hV0, hZY, nUYV, pU, pV⟩ := pτ'
  have nZ := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hY0 hU0 hV0 nUYV hZY pU pV
  have nZ0 : ¬ G.Cong Z P0 Z Q0 := fun hZ => hZY (per_self h1 h2 h3 h4 h5 h6 h7 (nZ Z hZ))
  have nZl : ¬ G.Col A' K Z := fun k => nZ0 (plane_col h1 h2 h3 h4 h5 h6 h7 (toAM k) hAM hA0 hM0)
  -- the normal at a'
  obtain ⟨Zr, hZr1, pZr, hZrA', -⟩ := perp_at_side h1 h2 h3 h4 h5 h6 h7 h8 hA'K hA'1 hK1 hZ1 nZl
  have nZr0 : ¬ G.Cong Zr P0 Zr Q0 := fun h0 =>
    hZrA' (per_self h1 h2 h3 h4 h5 h6 h7 (pZr Zr (fromAM
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 h0 hA1 hM1 hZr1 hZ1 nZ0))))
  obtain ⟨A'', cA'', fA''⟩ :=
    plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 pτ hA0 hM0 hA1 hM1 hAM hZr1 nZr0
  have eA : A'' = A' := per_per_eq h1 h2 h3 h4 h5 h6 h7 (fA'' A' hA'0)
    (per_symm h1 h2 h3 h4 h5 h6 h7 (pZr A'' (fromAM cA'')))
  rw [eA] at fA''
  -- the plane perpendicular to ba' at a'
  obtain ⟨B', mB⟩ := reflect_exists h1 h2 h4 A' B
  have hBA' : B ≠ A' := by intro e; apply nB; rw [e]; exact cA'
  have hBB' : B ≠ B' := by
    intro e; rw [← e] at mB; exact hBA' (h6 B A' mB.1)
  have toCong : ∀ W, G.Per W A' B → G.Cong W B W B' := fun W ⟨C', m, c⟩ => by
    rw [← reflect_unique h1 h2 h3 h5 mB m] at c; exact c
  have inβ : ∀ U, G.Col A M U → G.Cong U B U B' := fun U k => toCong U (fA' U k)
  have pp : G.PlanePerp B B' P0 Q0 :=
    ⟨Zr, A', B, K, toCong Zr (fA'' B hB0), cong_left_comm h1 h2 mB.2, hA'0, hB0, hK0, hZrA',
      fun k => nB (col3 h1 h2 h3 h4 h5 h6 h7 h8 hA'K lA lM
        (col_rot k)), fA'' B hB0, fA'' K hK0⟩
  exact planePerp_same h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hBB' hPQ1 pp pτ hA0 hM0
    (inβ A cAMA) (inβ M cAMM) hA1 hM1 hAM (toCong X (per_symm h1 h2 h3 h4 h5 h6 h7 pX))

/-- A point a' of the line am is on a's side of the line bn, in the plane of the parallels
(the lines do not meet: `par_line3`).  Footprint: A1–A8 and `Upper3`. -/
theorem line_os (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (hup : G.Upper3) {P0 Q0 A M B N A' : P}
    (hPQ : P0 ≠ Q0) (hA : G.Cong A P0 A Q0) (hM : G.Cong M P0 M Q0) (hB : G.Cong B P0 B Q0)
    (hN : G.Cong N P0 N Q0) (h : G.BolyaiPar B N A M) (cA' : G.Col A M A') :
    G.OS B N A A' := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have hA'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA hM
  have LD : ∀ {Z : P}, G.Col B N Z → G.Col A M Z → False := fun k k' =>
    par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA hM hB h k k'
  rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hB hN hA hA'0 (fun k => LD k cAMA)
      (fun k => LD k cA') with ts | os
  · exfalso
    obtain ⟨-, -, T, cT, bT⟩ := ts
    by_cases e : A = A'
    · rw [← e] at bT
      have eT := h6 A T bT
      rw [← eT] at cT
      exact LD cT cAMA
    · exact LD cT (col3 h1 h2 h3 h4 h5 h6 h7 h8 e (Or.inr (Or.inl (bet_trivial h3 h4 A' A)))
        (col_swap h3 h4 h6 h7 (col_rot (col_rot cA'))) (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 bT))))
  · exact os

/-- **§9 for any two parallels, as §21 uses it** ("amp~, bnd~ secant se invicem (§9.)"): let
bn ∥ am, α the plane of the parallels, τ a plane through am perpendicular to α, and π a plane
through bn making an acute angle with α — the perpendiculars cy (in α, on a's side) and cz (in
π) to bn at a point c of bn form an acute angle.  Then τ and π meet, on z's side of α.
At the foot a' of b on am the parallel bn ∥ a'm' (`par_start3`) has ba'm' right; the angle at bn
is the same at the foot c' of a' (`dihedral_move`), so `bolyai_9` applies, and its half-plane is
τ (`perp_plane_char`).  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_9_gen (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 P2 Q2 A M B N C Y Z : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (hPQ2 : P2 ≠ Q2)
    (h : G.BolyaiPar B N A M) (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (hB0 : G.Cong B P0 B Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (pτ : G.PlanePerp P1 Q1 P0 Q0) (hB2 : G.Cong B P2 B Q2) (hN2 : G.Cong N P2 N Q2)
    (hZ2 : G.Cong Z P2 Z Q2) (nZ0 : ¬ G.Cong Z P0 Z Q0) (cC : G.Col B N C)
    (pY : ∀ U, G.Col B N U → G.Per U C Y) (pZ : ∀ U, G.Col B N U → G.Per U C Z)
    (hYC : Y ≠ C) (hZC : Z ≠ C) (sY : G.OS B N Y A) (ac : G.Acute Y C Z) :
    ∃ X, G.Cong X P1 X Q1 ∧ G.Cong X P2 X Q2 ∧ G.OSP P0 Q0 X Z := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 h.1
  have hBN : B ≠ N := Ne.symm h.2.1
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 h
  have cB : G.Col B N B := Or.inr (Or.inl (bet_trivial h3 h4 N B))
  have cN : G.Col B N N := Or.inl (bet_trivial h3 h4 B N)
  obtain ⟨A', cA', fA'⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 h.1
  obtain ⟨M', pM', cM'⟩ := par_start3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn h cA'
  have hA'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cA' hAM hA0 hM0
  have hM'0 := plane_col h1 h2 h3 h4 h5 h6 h7 cM' hAM hA0 hM0
  have nA'l : ¬ G.Col B N A' := fun k => par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA0 hM0 hB0 h k cA'
  obtain ⟨C', cC', fC'⟩ := perp_foot h1 h2 h3 h4 h5 h6 h7 h8 nA'l
  have hA'C' : A' ≠ C' := by intro e; apply nA'l; rw [e]; exact cC'
  -- the perpendicular c'e' to bn in π, on z's side
  obtain ⟨K, cK, hKC'⟩ : ∃ K, G.Col B N K ∧ K ≠ C' := by
    by_cases e : B = C'
    · exact ⟨N, cN, fun e' => hBN (e.trans e'.symm)⟩
    · exact ⟨B, cB, e⟩
  have hC'K : C' ≠ K := Ne.symm hKC'
  have nZ : ¬ G.Col B N Z := fun k => hZC (per_self h1 h2 h3 h4 h5 h6 h7 (pZ Z k))
  have lB : G.Col C' K B := col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cC' cK cB
  have lN : G.Col C' K N := col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cC' cK cN
  have hC'2 := plane_col h1 h2 h3 h4 h5 h6 h7 cC' hBN hB2 hN2
  have hK2 := plane_col h1 h2 h3 h4 h5 h6 h7 cK hBN hB2 hN2
  obtain ⟨E', hE'2, pE', hE'C', osE⟩ := perp_at_side h1 h2 h3 h4 h5 h6 h7 h8 hC'K hC'2 hK2 hZ2
    (fun k => nZ (col3 h1 h2 h3 h4 h5 h6 h7 h8 hC'K lB lN k))
  have pE'' : ∀ U, G.Col B N U → G.Per U C' E' := fun U k =>
    pE' U (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBN cC' cK k)
  have sE : G.OS B N Z E' := os_sub h1 h2 h3 h4 h5 h6 h7 h8 hBN cC' cK hC'K osE
  have nE'0 : ¬ G.Cong E' P0 E' Q0 := fun h0 =>
    hE'C' (per_self h1 h2 h3 h4 h5 h6 h7 (pE'' E'
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hB0 hN0 h0 hB2 hN2 hE'2 hZ2 nZ0)))
  -- the acute angle moves to c'
  have ang : G.CongA Y C Z A' C' E' :=
    dihedral_move h1 h2 h3 h4 h5 h6 h7 h8 hup hn hBN cC cC' pY pZ fC' pE'' hYC hZC hA'C' hE'C'
      (os_trans h1 h2 h3 h4 h5 h6 h7 h8 sY (line_os h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA0 hM0 hB0 hN0 h cA'))
      sE
  have ac' : G.Acute A' C' E' := by
    obtain ⟨X', Y', Z', pP, n1, n2, lt⟩ := ac
    exact ⟨X', Y', Z', pP, n1, n2, lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 ang) lt⟩
  obtain ⟨X, pX, ospX, osX⟩ := bolyai_9 h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hA'0 hM'0 hB0 hN0 pM'
    (per_symm h1 h2 h3 h4 h5 h6 h7 (fA' M' cM')) cC'
    (fun U k => per_symm h1 h2 h3 h4 h5 h6 h7 (fC' U k)) nE'0 ac'
  exact ⟨X, perp_plane_char h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ1 hA0 hM0 hB0 hA1 hM1 pτ h.1 cA' fA' pX,
    os_in_plane h1 h2 h3 h4 h5 h6 h7 hBN hB2 hN2 hE'2 osX,
    osp_trans h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hA0 hM0 hB0 h.1 ospX
      (os_osp h1 h2 h3 h4 h5 h6 h7 hBN hB0 hN0 nE'0 nZ0 (os_symm sE))⟩

/-- **Bolyai, Appendix §21, an interior angle right** ("Duae lineae Lformes ap~, bd~ in eodem F,
cum tertia Lformi ab summam internorum < 2R efficientes, se mutuo secant"): b in F (bn ≏ am),
the L-line ab in the plane α of the axes, the L-line through a perpendicular to ab — F's section
with a plane τ through am perpendicular to α — and the L-line through b in a plane π through bn
at an acute angle with α (cy ⊥ bn in α on a's side, cz ⊥ bn in π).  These two L-lines meet, on
z's side of ab: τ and π meet (`bolyai_9_gen`), so does the parallel to am from a common point
(`par_closed_am`, `par_closed_par`), and F meets it (§11: `corr_off3`, `corr_exists`).  The
angles of L-lines are those of the planes through the axes (§20).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_21_right (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 P2 Q2 A M B N C Y Z : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1) (hPQ2 : P2 ≠ Q2)
    (hB : G.Corr B N A M) (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (hB0 : G.Cong B P0 B Q0) (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1)
    (pτ : G.PlanePerp P1 Q1 P0 Q0) (hB2 : G.Cong B P2 B Q2) (hN2 : G.Cong N P2 N Q2)
    (hZ2 : G.Cong Z P2 Z Q2) (nZ0 : ¬ G.Cong Z P0 Z Q0) (cC : G.Col B N C)
    (pY : ∀ U, G.Col B N U → G.Per U C Y) (pZ : ∀ U, G.Col B N U → G.Per U C Z)
    (hYC : Y ≠ C) (hZC : Z ≠ C) (sY : G.OS B N Y A) (ac : G.Acute Y C Z) :
    ∃ X, G.FSurf A M X ∧ G.Cong X P1 X Q1 ∧ G.Cong X P2 X Q2 ∧ G.OSP P0 Q0 X Z := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 hB.1.1
  obtain ⟨X0, hX1, hX2, sX⟩ := bolyai_9_gen h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ1 hPQ2 hB.1
    hA0 hM0 hB0 hA1 hM1 pτ hB2 hN2 hZ2 nZ0 cC pY pZ hYC hZC sY ac
  have nX0 : ¬ G.Cong X0 P0 X0 Q0 := by obtain ⟨_, t, -⟩ := sX; exact t.1
  have nAMX : ¬ G.Col A M X0 := fun k => nX0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
  obtain ⟨S, D, W, p, cD, c⟩ := corr_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn nAMX
  have hS1 := par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 X0 S hX1 p
  have hS2 := par_closed_par h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ2 hB2 hN2 hB.1 X0 S hX2 p
  have hXS : X0 ≠ S := Ne.symm p.2.1
  have hD1 := plane_col h1 h2 h3 h4 h5 h6 h7 cD hXS hX1 hS1
  have hD2 := plane_col h1 h2 h3 h4 h5 h6 h7 cD hXS hX2 hS2
  have nD0 : ¬ G.Cong D P0 D Q0 := fun h0 =>
    nX0 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0)
      p cD h0)
  have osD : G.OS A M X0 D := line_os h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hX1 hS1 hA1 hM1
    (par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hX1 p) cD
  exact ⟨D, Or.inr ⟨W, c⟩, hD1, hD2,
    osp_trans h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hA0 hM0 hB0 hB.1.1
      (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA0 hM0 nD0 nX0 (os_symm osD)) sX⟩

/-- **Bolyai, Appendix §21, both interior angles acute**: b in F (bn ≏ am), α the plane of the
axes (the L-line ab); an L-line through a in a plane π₁ through am, and one through b in a plane
π₂ through bn, each at an acute angle with α, the two angles opening to the same side of α.  The
two L-lines meet, on that side.  The L-line through a perpendicular to ab (in τ ⊥ α along am)
meets the one through b at c (`bolyai_21_right`); π₁ runs inside the right angle of α and τ, so
it separates b from c (`os_inangle3` in the plane perpendicular to am at a), and the segment bc
— in π₂ — crosses it at y; F meets the parallel to am from y (§11).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_21_acute (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 P2 Q2 A M B N C1 Y1 Z1 C Y Z : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (hPQ2 : P2 ≠ Q2) (hB : G.Corr B N A M) (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (hB0 : G.Cong B P0 B Q0)
    (hA1 : G.Cong A P1 A Q1) (hM1 : G.Cong M P1 M Q1) (hZ11 : G.Cong Z1 P1 Z1 Q1)
    (nZ10 : ¬ G.Cong Z1 P0 Z1 Q0) (cC1 : G.Col A M C1)
    (pY1 : ∀ U, G.Col A M U → G.Per U C1 Y1) (pZ1 : ∀ U, G.Col A M U → G.Per U C1 Z1)
    (hY1C1 : Y1 ≠ C1) (hZ1C1 : Z1 ≠ C1) (sY1 : G.OS A M Y1 B) (ac1 : G.Acute Y1 C1 Z1)
    (hB2 : G.Cong B P2 B Q2) (hN2 : G.Cong N P2 N Q2) (hZ2 : G.Cong Z P2 Z Q2)
    (nZ0 : ¬ G.Cong Z P0 Z Q0) (cC : G.Col B N C)
    (pY : ∀ U, G.Col B N U → G.Per U C Y) (pZ : ∀ U, G.Col B N U → G.Per U C Z)
    (hYC : Y ≠ C) (hZC : Z ≠ C) (sY : G.OS B N Y A) (ac : G.Acute Y C Z)
    (side : G.OSP P0 Q0 Z1 Z) :
    ∃ X, G.FSurf A M X ∧ G.Cong X P1 X Q1 ∧ G.Cong X P2 X Q2 ∧ G.OSP P0 Q0 X Z := by
  have hAM : A ≠ M := ne_of_not_col h3 h4 h6 h7 hB.1.1
  have nB : ¬ G.Col A M B := hB.1.1
  have cAMA : G.Col A M A := Or.inr (Or.inl (bet_trivial h3 h4 M A))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have ospS : ∀ {X X' : P}, G.OSP P0 Q0 X X' → G.OSP P0 Q0 X' X := fun o => by
    obtain ⟨W, t1, t2⟩ := o; exact ⟨W, t2, t1⟩
  have otr : ∀ {X X' X'' : P}, G.OSP P0 Q0 X X' → G.OSP P0 Q0 X' X'' → G.OSP P0 Q0 X X'' :=
    fun o o' => osp_trans h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hA0 hM0 hB0 nB o o'
  -- the perpendiculars to am at a in α (on b's side) and in π₁
  obtain ⟨Y1', hY1'0, pY1', hY1'A, sY1'⟩ :=
    perp_at_side h1 h2 h3 h4 h5 h6 h7 h8 hAM hA0 hM0 hB0 nB
  have nY1'l : ¬ G.Col A M Y1' := fun k => hY1'A (per_self h1 h2 h3 h4 h5 h6 h7 (pY1' Y1' k))
  have nZ1 : ¬ G.Col A M Z1 := fun k => nZ10 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
  obtain ⟨Z1', hZ1'1, pZ1', hZ1'A, sZ1'⟩ :=
    perp_at_side h1 h2 h3 h4 h5 h6 h7 h8 hAM hA1 hM1 hZ11 nZ1
  have nZ1'0 : ¬ G.Cong Z1' P0 Z1' Q0 := fun h0 =>
    hZ1'A (per_self h1 h2 h3 h4 h5 h6 h7 (pZ1' Z1'
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 h0 hA1 hM1 hZ1'1 hZ11 nZ10)))
  have ang1 : G.CongA Y1 C1 Z1 Y1' A Z1' :=
    dihedral_move h1 h2 h3 h4 h5 h6 h7 h8 hup hn hAM cC1 cAMA pY1 pZ1 pY1' pZ1' hY1C1 hZ1C1
      hY1'A hZ1'A (os_trans h1 h2 h3 h4 h5 h6 h7 h8 sY1 sY1') sZ1'
  obtain ⟨Pp, Qq, Rr, pP, n1, n2, lt1⟩ := ac1
  have lt1' : G.LtA Y1' A Z1' Pp Qq Rr :=
    lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 ang1) lt1
  -- the plane τ through am perpendicular to α, and its L-line through a meeting bd at c
  obtain ⟨Xn, hXnA, pXM, pXY⟩ := hn A M Y1'
  have nMAY : ¬ G.Col M A Y1' := fun k => nY1'l (col_swap h3 h4 h6 h7 k)
  have nXall := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA0 hM0 hY1'0 nMAY hXnA
    (per_symm h1 h2 h3 h4 h5 h6 h7 pXM) (per_symm h1 h2 h3 h4 h5 h6 h7 pXY)
  have nXn0 : ¬ G.Cong Xn P0 Xn Q0 := fun h0 => hXnA (per_self h1 h2 h3 h4 h5 h6 h7 (nXall Xn h0))
  obtain ⟨P3, Q3, hPQ3, hA3, hM3, hX3⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M Xn
  have pτ : G.PlanePerp P3 Q3 P0 Q0 := ⟨Xn, A, M, Y1', hX3, hA3, hA0, hM0, hY1'0, hXnA, nMAY,
    per_symm h1 h2 h3 h4 h5 h6 h7 pXM, per_symm h1 h2 h3 h4 h5 h6 h7 pXY⟩
  obtain ⟨Cc, fC, hC3, hC2, sC⟩ := bolyai_21_right h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ hPQ3 hPQ2
    hB hA0 hM0 hB0 hA3 hM3 pτ hB2 hN2 hZ2 nZ0 cC pY pZ hYC hZC sY ac
  by_cases hC1 : G.Cong Cc P1 Cc Q1
  · exact ⟨Cc, fC, hC1, hC2, sC⟩
  have nC0 : ¬ G.Cong Cc P0 Cc Q0 := by obtain ⟨_, t, -⟩ := sC; exact t.1
  have nCl : ¬ G.Col A M Cc := fun k => nC0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
  -- the perpendicular at to am in τ, on c's side: a normal to α
  obtain ⟨T', hT'3, pT', hT'A, sT'⟩ := perp_at_side h1 h2 h3 h4 h5 h6 h7 h8 hAM hA3 hM3 hC3 nCl
  have nT'0 : ¬ G.Cong T' P0 T' Q0 := fun h0 =>
    hT'A (per_self h1 h2 h3 h4 h5 h6 h7 (pT' T'
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ3 hA0 hM0 h0 hA3 hM3 hT'3 hX3 nXn0)))
  obtain ⟨A'', cA'', fA''⟩ :=
    plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ3 pτ hA0 hM0 hA3 hM3 hAM hT'3 nT'0
  have eA : A'' = A := per_per_eq h1 h2 h3 h4 h5 h6 h7 (fA'' A hA0)
    (per_symm h1 h2 h3 h4 h5 h6 h7 (pT' A'' cA''))
  rw [eA] at fA''
  have rT : G.Per Y1' A T' := per_symm h1 h2 h3 h4 h5 h6 h7 (fA'' Y1' hY1'0)
  -- the plane ζ perpendicular to am at a holds y₁', z₁', t'
  obtain ⟨Ms, mM⟩ := reflect_exists h1 h2 h4 A M
  have hMMs : M ≠ Ms := by intro e; rw [← e] at mM; exact hAM (h6 M A mM.1).symm
  have toCong : ∀ W, G.Per W A M → G.Cong W M W Ms := fun W ⟨C', m, c⟩ => by
    rw [← reflect_unique h1 h2 h3 h5 mM m] at c; exact c
  have inζ : ∀ W, (∀ U, G.Col A M U → G.Per U A W) → G.Cong W M W Ms := fun W f =>
    toCong W (per_symm h1 h2 h3 h4 h5 h6 h7 (f M cAMM))
  have hAζ : G.Cong A M A Ms := cong_left_comm h1 h2 mM.2
  have nZ1'l : ¬ G.Col A Y1' Z1' := fun k =>
    nZ1'0 (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hY1'A) hA0 hY1'0)
  have nT'l : ¬ G.Col A Y1' T' := fun k =>
    nT'0 (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm hY1'A) hA0 hY1'0)
  have ospZT : G.OSP P0 Q0 Z1' T' :=
    otr (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA0 hM0 nZ1'0 nZ10 (os_symm sZ1'))
      (otr side (otr (ospS sC) (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA0 hM0 nC0 nT'0 sT')))
  have osζ : G.OS A Y1' Z1' T' := by
    rcases ts_or_os3 h1 h2 h3 h4 h5 h6 h7 h8 hup hMMs hAζ (inζ Y1' pY1') (inζ Z1' pZ1') (inζ T' pT')
        nZ1'l nT'l with ts | os
    · exact (osp_not_tsp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hA0 hM0 hB0 nB ospZT
        (ts_tsp h1 h2 h3 h4 h5 h6 h7 (Ne.symm hY1'A) hA0 hY1'0 nZ1'0 nT'0 ts)).elim
    · exact os
  have nQPR : ¬ G.Col Qq Pp Rr := fun k => (per_col_eq h1 h2 h3 h4 h5 h6 h7 pP (col_swap h3 h4 h6 h7 k)).elim n1 n2
  have notOut : ¬ G.Out A Z1' T' := fun o =>
    per_not_lta3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn
      (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 (per_symm h1 h2 h3 h4 h5 h6 h7 rT)
        hT'A (col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 o))))))
      pP hY1'A hZ1'A n1 n2 lt1'
  rcases os_inangle3 h1 h2 h3 h4 h5 h6 h7 h8 hup hMMs (inζ Y1' pY1') hAζ (inζ Z1' pZ1') (inζ T' pT')
      nZ1'l nT'l osζ with o | i | i
  · exact (notOut o).elim
  · -- π₁ separates y₁' from t', hence b from c
    obtain ⟨-, -, -, K, bK, eK⟩ := i
    have hY1'1 : ¬ G.Cong Y1' P1 Y1' Q1 := fun h' =>
      nY1'l (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hY1'0 hA1 hM1 h' hZ11 nZ10)
    have kK : G.Cong K P1 K Q1 ∧ K ≠ T' := by
      rcases eK with e | o
      · exfalso; rw [e] at bK
        exact nT'0 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inl bK) hY1'A hY1'0 hA0)
      · refine ⟨in_of_out h1 h2 h3 h4 h5 h6 h7 o hA1 hZ1'1, ?_⟩
        intro e; rw [e] at o; exact notOut (out_symm o)
    have nT'1 : ¬ G.Cong T' P1 T' Q1 := fun h' =>
      hY1'1 (plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inr bK)) kK.2 kK.1 h')
    have nB1 : ¬ G.Cong B P1 B Q1 := fun h' =>
      nB (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hA0 hM0 hB0 hA1 hM1 h' hZ11 nZ10)
    have tYT : G.TSP P1 Q1 Y1' T' := ⟨hY1'1, nT'1, K, kK.1, bK⟩
    have tsp1 := tsp_osp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ1 hA1 hM1 hZ11 nZ1 tYT
      (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA1 hM1 nT'1 hC1 (os_symm sT'))
    have tsp2 := tsp_osp h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ1 hA1 hM1 hZ11 nZ1
      (tsp_symm h3 h4 h6 h7 tsp1) (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA1 hM1 hY1'1 nB1 (os_symm sY1'))
    obtain ⟨-, -, Yy, hYy1, bY⟩ := tsp_symm h3 h4 h6 h7 tsp2
    have hBC : B ≠ Cc := by intro e; apply nC0; rw [← e]; exact hB0
    have hYy2 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 bY))) hBC hB2 hC2
    have hYyB : Yy ≠ B := by intro e; apply nB1; rw [← e]; exact hYy1
    have ospYy : G.OSP P0 Q0 Yy Z := by
      obtain ⟨W, t1, t2⟩ := sC
      exact ⟨W, tsp_out h1 h2 h3 h4 h5 h6 h7 h8 t1 hB0 ⟨hYyB, Ne.symm hBC, Or.inl bY⟩, t2⟩
    have nYy0 : ¬ G.Cong Yy P0 Yy Q0 := by obtain ⟨_, t, -⟩ := ospYy; exact t.1
    have nAMY : ¬ G.Col A M Yy := fun k => nYy0 (plane_col h1 h2 h3 h4 h5 h6 h7 k hAM hA0 hM0)
    obtain ⟨S, D, W, p, cD, c⟩ := corr_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn nAMY
    have hS1 := par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA1 hM1 Yy S hYy1 p
    have hS2 := par_closed_par h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hPQ2 hB2 hN2 hB.1 Yy S hYy2 p
    have hYS : Yy ≠ S := Ne.symm p.2.1
    have nD0 : ¬ G.Cong D P0 D Q0 := fun h0 =>
      nYy0 (par_off3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
        (par_closed_am h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0) p cD h0)
    have osD : G.OS A M Yy D := line_os h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ1 hYy1 hS1 hA1 hM1
      (par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ1 hA1 hM1 hYy1 p) cD
    exact ⟨D, Or.inr ⟨W, c⟩, plane_col h1 h2 h3 h4 h5 h6 h7 cD hYS hYy1 hS1,
      plane_col h1 h2 h3 h4 h5 h6 h7 cD hYS hYy2 hS2,
      otr (os_osp h1 h2 h3 h4 h5 h6 h7 hAM hA0 hM0 nD0 nYy0 (os_symm osD)) ospYy⟩
  · -- t' inside y₁'az₁' would make the right angle smaller than an acute one
    exfalso
    by_cases oT : G.Out A T' Z1'
    · exact notOut (out_symm oT)
    · exact per_not_lta3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn rT pP hY1'A hT'A n1 n2
        (lta_trans h1 h2 h3 h4 h5 h6 h7 h8 nZ1'l nQPR (lta_of_inangle h1 h2 h3 h4 h5 h6 h7 h8 i oT) lt1')

/-- **Corresponding points move along their parallels together** (§22's step "bn ≏ am, et
ac = bd, adeoque dn ≏ cm"): if bn ≏ am, c lies between a and m, and d on the ray bn with
bd ≡ ac, then dn' ≏ cm for a point n' of the ray bn beyond d.  The half-turn that swaps a and b
(`corr_halfturn`) takes c to d and m to n' beyond d, so dcm ≡ cdn'; and dn' ∥ cm by §2 (the
parallel may start at d and end at c: `bolyai_par_src`, `bolyai_par_tgt`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem corr_shift (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {A M B N C D : P} (hB : G.Corr B N A M) (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M)
    (oD : G.Out B D N) (e : G.Cong A C B D) :
    ∃ N', G.Corr D N' C M ∧ G.Out B N' N ∧ G.Bet B D N' := by
  have hMA : M ≠ A := by
    intro e'; apply hB.1.1; rw [e']; exact Or.inr (Or.inr (bet_trivial h3 h4 B A))
  obtain ⟨U, V, hUV, rA, hOut⟩ := corr_halfturn h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB
  obtain ⟨C', rC⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V C
  obtain ⟨M', rM⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 U V M
  have oC : G.Out A C M := ⟨hCA, hMA, Or.inl bC⟩
  have oC' := hOut C C' oC rC
  have eCD : C' = D := out_cong_eq h1 h2 h3 h4 h5 h6 h7
    (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oC' (out_symm oD))
    (cong_trans h1 h2 (cong_symm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rC)) e)
  rw [eCD] at rC
  have oN' : G.Out B M' N := hOut M M' (out_refl h3 h4 hMA) rM
  have bN' : G.Bet B D M' := reflectL_bet h1 h2 h3 h4 h5 h6 h7 h8 hUV rA rC rM bC
  have hDM' : D ≠ M' := reflectL_ne h1 h2 h3 h4 h5 h6 h7 h8 hUV rC rM hCM
  -- the plane of the parallels
  obtain ⟨P0, Q0, hPQ, hA0, hM0, hB0⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M B
  have hAM : A ≠ M := Ne.symm hMA
  have hBN : B ≠ N := Ne.symm hB.1.2.1
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 hB.1
  have colBN : ∀ {X : P}, G.Out B X N → G.Col B N X := fun o =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 o)))
  have hC0 := plane_col h1 h2 h3 h4 h5 h6 h7 (Or.inr (Or.inl (bet_symm h3 h4 h6 h7 bC)) : G.Col A M C)
    hAM hA0 hM0
  have hD0 := plane_col h1 h2 h3 h4 h5 h6 h7 (colBN oD) hBN hB0 hN0
  have hM'0 := plane_col h1 h2 h3 h4 h5 h6 h7 (colBN oN') hBN hB0 hN0
  have hDC : D ≠ C := by
    intro e'
    exact par_line3 h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA0 hM0 hB0 hB.1 (colBN oD)
      (by rw [e']; exact Or.inr (Or.inl (bet_symm h3 h4 h6 h7 bC)))
  have p1 : G.BolyaiPar B M' A M := bolyai_par_out h1 h2 h3 h4 h5 h6 h7 h8 hB.1 (out_symm oN')
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA0 hM0 hB0 hB.1.1
  have par : G.BolyaiPar D M' C M :=
    par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨D, hD0⟩) (n := ⟨M', hM'0⟩) (a := ⟨C, hC0⟩)
      (m := ⟨M, hM0⟩)
      (bolyai_par_tgt a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA0⟩) (B := ⟨D, hD0⟩) (M := ⟨M, hM0⟩)
        (N := ⟨M', hM'0⟩) (E := ⟨C, hC0⟩) (W := ⟨M, hM0⟩)
        (bolyai_par_src a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 (X := ⟨B, hB0⟩) (Y := ⟨D, hD0⟩)
          (R := ⟨M', hM'0⟩) (C := ⟨A, hA0⟩) (Q := ⟨M, hM0⟩)
          (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨B, hB0⟩) (n := ⟨M', hM'0⟩) (a := ⟨A, hA0⟩)
            (m := ⟨M, hM0⟩) p1)
          (Or.inl bN') (fun e' => hDM' (congrArg Subtype.val e')))
        ⟨fun e' => hMA (congrArg Subtype.val e'), fun e' => hMA (congrArg Subtype.val e'),
          Or.inl (bet_trivial h3 h4 A M)⟩
        (Or.inl bC) (fun e' => hCM (congrArg Subtype.val e').symm))
  refine ⟨M', ⟨par, conga_symm h1 h2 ?_⟩, oN', bN'⟩
  exact reflectL_conga_img h1 h2 h3 h4 h5 h6 h7 h8 hUV (reflectL_symm h1 h2 h3 h4 h6 h7 rC) rC rM
    hDC (Ne.symm hCM)

/-- **Bolyai, Appendix §22** ("Si ab~ fuerit L ipsius am~, et c in am~ … erit via cd~ ipsius c
linea L ipsius cm"): in a plane through am, let c lie between a and m.  Carry c along L of am:
from each point b of it (bn ≏ am) mark d on the ray bn with bd ≡ ac.  These points d — with c
itself — are exactly L of cm in that plane.  One way: d ≏ c (`corr_shift`).  The other: for d
in L of cm, the parallel dn is parallel to am, F of a meets it at b (§11), and the point marked
from b is a point of L of cm on dn, so it is d (`corr_unique3`).
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_22 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M C : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0)
    (bC : G.Bet A C M) (hCA : C ≠ A) (hCM : C ≠ M) :
    ∀ X, G.LCurve C M P0 Q0 X ↔ (X = C ∨ ∃ B N, G.LCurve A M P0 Q0 B ∧ G.Corr B N A M ∧
      G.Out B X N ∧ G.Cong B X A C) := by
  have hAM : A ≠ M := by intro e; rw [← e] at bC; exact hCA (h6 A C bC).symm
  have cAMC : G.Col A M C := Or.inr (Or.inl (bet_symm h3 h4 h6 h7 bC))
  have cAMM : G.Col A M M := Or.inl (bet_trivial h3 h4 A M)
  have hC0 := plane_col h1 h2 h3 h4 h5 h6 h7 cAMC hAM hA0 hM0
  intro X
  constructor
  · rintro ⟨e | ⟨R, c⟩, hX0⟩
    · exact Or.inl e
    · right
      have hXR : X ≠ R := Ne.symm c.1.2.1
      have nAMX : ¬ G.Col A M X := fun k =>
        c.1.1 (col3 h1 h2 h3 h4 h5 h6 h7 h8 hAM cAMC cAMM k)
      have hR0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hC0 hM0 hX0 c.1
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ :=
        plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA0 hM0 hX0 nAMX
      have pXA : G.BolyaiPar X R A M :=
        par_of_T h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ (b := ⟨X, hX0⟩) (n := ⟨R, hR0⟩) (a := ⟨A, hA0⟩)
          (m := ⟨M, hM0⟩)
          (bolyai_par_back a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨C, hC0⟩) (B := ⟨X, hX0⟩)
            (M := ⟨M, hM0⟩) (N := ⟨R, hR0⟩) (E := ⟨A, hA0⟩)
            (par_to_T h1 h2 h3 h4 h5 h6 h7 (b := ⟨X, hX0⟩) (n := ⟨R, hR0⟩) (a := ⟨C, hC0⟩)
              (m := ⟨M, hM0⟩) c.1)
            bC (fun e => hCA (congrArg Subtype.val e).symm))
      obtain ⟨B, W, cB, hB⟩ := corr_exists h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pXA
      have hB0 := plane_col h1 h2 h3 h4 h5 h6 h7 cB hXR hX0 hR0
      -- points on the line xr
      have cXRX : G.Col X R X := Or.inr (Or.inl (bet_trivial h3 h4 R X))
      have cXRR : G.Col X R R := Or.inl (bet_trivial h3 h4 X R)
      have onl : ∀ {U V Z : P}, G.Col X R U → G.Col X R V → U ≠ V → G.Col U V Z → G.Col X R Z :=
        fun cU cV hUV k => col3 h1 h2 h3 h4 h5 h6 h7 h8 hUV
          (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXR cU cV cXRX) (col3 h1 h2 h3 h4 h5 h6 h7 h8 hXR cU cV cXRR) k
      obtain ⟨S, cS, pS⟩ := par_on_line h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pXA cB
      have oWS := omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn hB.1 pS
      have cW : G.Col X R W := onl cB cS (Ne.symm pS.2.1)
        (col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 oWS))))
      obtain ⟨X', oX', eX'⟩ := out_construct h1 h2 h3 h4 h5 h6 h7 h8 hB.1.2.1 (Ne.symm hCA)
      obtain ⟨N', cX', -, -⟩ := corr_shift h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB bC hCA hCM oX'
        (cong_symm h1 h2 eX')
      have eXX' : X = X' := corr_unique3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn c cX'
        (onl cB cW (Ne.symm hB.1.2.1)
          (col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 oX')))))
      rw [← eXX'] at oX' eX'
      exact ⟨B, W, ⟨Or.inr ⟨W, hB⟩, hB0⟩, hB, oX', eX'⟩
  · rintro (e | ⟨B, N, ⟨-, hB0⟩, hB, oX, eX⟩)
    · rw [e]; exact ⟨Or.inl rfl, hC0⟩
    · obtain ⟨N', cX, -, -⟩ := corr_shift h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn hB bC hCA hCM oX
        (cong_symm h1 h2 eX)
      have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 hB.1
      exact ⟨Or.inr ⟨N', cX⟩, plane_col h1 h2 h3 h4 h5 h6 h7
        (col_swap h3 h4 h6 h7 (col_rot (col_rot (col_of_out h3 h4 h6 h7 oX)))) (Ne.symm hB.1.2.1)
        hB0 hN0⟩

/-! ### Toward §23: the chord of two corresponding points fixes their angle -/

/-- **Corresponding points with equal chords make equal angles** (in a plane): if bn ≏ am and
b'n' ≏ a'm' with ab ≡ a'b', then bam ≡ b'a'm'.  Were bam smaller, copy the figure a, m, b, n onto
a'b' (`l11_15`, `par_cong`): its parallels a'p ∥ b'q lie inside the angles at a' and b'.  Then
b'q, inside a'b'n', meets a'm' at y (b'n' ∥ a'm'), and a'p, inside b'a'y, crosses the segment
b'y — a point common to b'q and a'p.  Footprint: A1–A9. -/
theorem corr_angle_eq (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) (h9 : G.A9) {A M B N A' M' B' N' : P} (h : G.Corr B N A M)
    (h' : G.Corr B' N' A' M') (e : G.Cong A B A' B') : G.CongA B A M B' A' M' := by
  have swap23 : ∀ {X Y Z : P}, G.Col X Y Z → G.Col X Z Y := fun k =>
    col_swap h3 h4 h6 h7 (col_rot (col_rot k))
  have core : ∀ {A M B N A' M' B' N' : P}, G.Corr B N A M → G.Corr B' N' A' M' →
      G.Cong A B A' B' → ¬ G.LtA B A M B' A' M' := by
    intro A M B N A' M' B' N' h h' e lt
    have nABM : ¬ G.Col A B M := fun k => h.1.1 (swap23 k)
    have nA'B'M' : ¬ G.Col A' B' M' := fun k => h'.1.1 (swap23 k)
    obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h.1
    obtain ⟨nA'B'N', osN'M'⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 h'.1
    have hA'B' : A' ≠ B' := ne_of_not_col h3 h4 h6 h7 nA'B'M'
    have lt0 := lt
    obtain ⟨Pp, iP, -, cP⟩ := lt
    have nA'B'P : ¬ G.Col A' B' Pp := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cP) nABM
    -- the copy of the figure on a'b'
    obtain ⟨Q, cQ, osQ⟩ := l11_15 h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nABN (col_swap h3 h4 h6 h7 k))
      hA'B' (fun k => nA'B'N' (col_swap h3 h4 h6 h7 k))
    have os' : G.OS A' B' Pp Q :=
      os_trans h1 h2 h3 h4 h5 h6 h7 h8 (inangle_os h1 h2 h3 h4 h5 h6 h7 h8 nA'B'M' iP nA'B'P)
        (os_trans h1 h2 h3 h4 h5 h6 h7 h8 (os_symm osN'M') (os_symm (os_swap h3 h4 h6 h7 osQ)))
    have pBQ : G.BolyaiPar B' Q A' Pp := par_cong h1 h2 h3 h4 h5 h6 h7 h8 h9 h.1 e cP cQ os'
    -- the copied angle at b' is smaller than a'b'n'
    have ltB : G.LtA A' B' Q A' B' N' :=
      lta_conga_left h1 h2 h3 h4 h5 h6 h7 h8
        (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cQ) h.2)
        (lta_conga_right h1 h2 h3 h4 h5 h6 h7 h8 nA'B'M' lt0 (conga_symm h1 h2 h'.2))
    obtain ⟨R, iR, nOR, cR⟩ := ltB
    have nB'A'Q : ¬ G.Col B' A' Q := by obtain ⟨_, t, -⟩ := osQ; exact t.1
    have nB'A'R : ¬ G.Col B' A' R := ncol_of_conga h1 h2 h3 h4 h5 h6 h7 h8 (conga_symm h1 h2 cR) nB'A'Q
    have oRQ : G.Out B' R Q := conga_os_out h1 h2 h3 h4 h5 h6 h7 h8 h9 (conga_symm h1 h2 cR)
      (os_trans h1 h2 h3 h4 h5 h6 h7 h8
        (inangle_os h1 h2 h3 h4 h5 h6 h7 h8 (fun k => nA'B'N' (col_swap h3 h4 h6 h7 k)) iR nB'A'R)
        (os_symm osQ))
    have iQ : G.InAngle Q A' B' N' := by
      obtain ⟨i1, i2, -, X, bX, eX⟩ := iR
      exact ⟨i1, i2, oRQ.2.1, X, bX, eX.elim Or.inl
        (fun o => Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 o oRQ))⟩
    obtain ⟨Y, rY1, rY2⟩ := h'.1.2.2.2 Q iQ (fun o => nOR (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oRQ o))
    have nomeet := pBQ.2.2.1
    rcases rY2 with eY | oY
    · rw [eY] at rY1; exact nomeet ⟨A', rY1, Or.inl rfl⟩
    · have hYB' : Y ≠ B' := by
        intro e'; apply h'.1.1; rw [← e']
        exact swap23 (col_of_out h3 h4 h6 h7 oY)
      obtain ⟨-, -, -, Z, bZ, eZ⟩ := inangle_out_right h1 h2 h3 h4 h5 h6 h7 h8 nA'B'M' iP (out_symm oY)
      have rZ : G.OnRay B' Q Z := by
        by_cases hZ : Z = B'
        · exact Or.inl hZ
        · rcases rY1 with e' | o
          · exact (hYB' e').elim
          · exact Or.inr (out_trans h1 h2 h3 h4 h5 h6 h7 h8 ⟨hZ, hYB', Or.inl bZ⟩ o)
      exact nomeet ⟨Z, rZ, eZ⟩
  rcases lta_trichotomy h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun k => h.1.1 (swap23 k))
      (fun k => h'.1.1 (swap23 k)) with l | c | l
  · exact (core h h' e l).elim
  · exact c
  · exact (core h' h (cong_symm h1 h2 e) l).elim

/-- **Bolyai, Appendix §23, equal steps** ("si … ab = be … erit manifesto cd = df"): let a, b, e
lie on one L-line (in the plane α of the axes, a and e on opposite sides of b's axis bn), with
bn ≏ am, ep ≏ bn and equal chords ab ≡ be.  Mark c on am and f on ep with ef ≡ ac (Bolyai's
curve cdf ∥ abe, §22).  Then every point d of the axis bn is as far from c as from f — in
particular cd ≡ df for the point d of that curve.  The half-turn of space about bn keeps bn and
F; it takes a to a point a* of the plane on e's side with ba* ≡ be and a*bn ≡ abn ≡ ebn (the
chord fixes the angle: `corr_angle_eq`), so a* = e; it takes am to ep (`omega_unique`) and c to
f.  Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_23 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 A M B N E Pe C D F : P} (hPQ : P0 ≠ Q0) (hA0 : G.Cong A P0 A Q0)
    (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0) (hE0 : G.Cong E P0 E Q0)
    (hB : G.Corr B N A M) (hE : G.Corr E Pe B N) (ts : G.TS B N A E) (eAB : G.Cong A B B E)
    (oC : G.Out A C M) (cD : G.Col B N D) (oF : G.Out E F Pe) (eF : G.Cong A C E F) :
    G.Cong C D D F := by
  have sy : ∀ {Z Z' : P}, G.ReflectL B N Z Z' → G.ReflectL B N Z' Z := fun r =>
    reflectL_symm h1 h2 h3 h4 h6 h7 r
  have hBN : B ≠ N := Ne.symm hB.1.2.1
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 hB.1
  have hP0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hB0 hN0 hE0 hE.1
  obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 hB.1
  have nA : ¬ G.Col B N A := fun k => nABN (col_rot (col_rot k))
  have hAB : A ≠ B := ne_of_not_col h3 h4 h6 h7 nABN
  -- the chord fixes the angle (in the plane α)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ :=
    plane_absolute h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ hA0 hM0 hB0 hB.1.1
  have cang : G.CongA B A M E B N :=
    (conga_T h1 h2 h3 h4 h5 h6 h7).1
      (corr_angle_eq a1 a2 a3 a4 a5 a6 a7 a8 a9 (A := ⟨A, hA0⟩) (M := ⟨M, hM0⟩) (B := ⟨B, hB0⟩)
        (N := ⟨N, hN0⟩) (A' := ⟨B, hB0⟩) (M' := ⟨N, hN0⟩) (B' := ⟨E, hE0⟩) (N' := ⟨Pe, hP0⟩)
        ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 hB.1, (conga_T h1 h2 h3 h4 h5 h6 h7).2 hB.2⟩
        ⟨par_to_T h1 h2 h3 h4 h5 h6 h7 hE.1, (conga_T h1 h2 h3 h4 h5 h6 h7).2 hE.2⟩ eAB)
  -- the half-turn about bn
  have rB : G.ReflectL B N B B :=
    reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr (Or.inl (bet_trivial h3 h4 N B)))
  have rN : G.ReflectL B N N N := reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 (Or.inl (bet_trivial h3 h4 B N))
  have rD : G.ReflectL B N D D := reflectL_self h1 h2 h3 h4 h5 h6 h7 h8 cD
  obtain ⟨A', rA⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 B N A
  obtain ⟨M', rM⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 B N M
  obtain ⟨C', rC⟩ := reflectL_exists h1 h2 h3 h4 h5 h6 h7 h8 B N C
  have cAng : G.CongA A' B N E B N := conga_trans h1 h2 h3 h4 h5 h6 h7 h8
    (conga_symm h1 h2 (reflectL_conga_img h1 h2 h3 h4 h5 h6 h7 h8 hBN rA rB rN hAB hBN.symm))
    (conga_trans h1 h2 h3 h4 h5 h6 h7 h8 hB.2 cang)
  have ts' : G.TS B N A A' := by
    have rA' := rA
    obtain ⟨K, cK, mK, -⟩ := rA'
    exact ⟨nA, fun k => nA (reflectL_col h1 h2 h3 h4 h5 h6 h7 h8 hBN rB rN (sy rA) k), K, cK, mK.1⟩
  have oAE : G.Out B A' E := conga_os_out3 h1 h2 h3 h4 h5 h6 h7 h8 hup hn
    (conga_comm h1 h2 cAng) (l9_8_1 (ts_symm h3 h4 h6 h7 ts') (ts_symm h3 h4 h6 h7 ts))
  have eA'E : A' = E := out_cong_eq h1 h2 h3 h4 h5 h6 h7 oAE
    (cong_trans h1 h2 (cong_symm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBN rB rA))
      (cong_left_comm h1 h2 eAB))
  rw [eA'E] at rA
  -- am goes to ep, c to f
  have cE : G.Corr B N E M' := reflectL_corr h1 h2 h3 h4 h5 h6 h7 h8 hBN rB rN rA rM hB
  have oM'P : G.Out E M' Pe := omega_unique h1 h2 h3 h4 h5 h6 h7 h8 hup hn
    (corr_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn cE).1 hE.1
  have oC' : G.Out E C' M' := reflectL_out h1 h2 h3 h4 h5 h6 h7 h8 hBN rA rC rM oC
  have eC'F : C' = F := out_cong_eq h1 h2 h3 h4 h5 h6 h7
    (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oC' (out_trans h1 h2 h3 h4 h5 h6 h7 h8 oM'P (out_symm oF)))
    (cong_trans h1 h2 (cong_symm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBN rA rC)) eF)
  rw [eC'F] at rC
  exact cong_right_comm h1 h2 (l10_10 h1 h2 h3 h4 h5 h6 h7 h8 hBN rC rD)

/-- **Bolyai, Appendix §25, the figure** (Fig. 10: "Sit enim abc = R, et am ⊥ bac, atque sint
bn, cp ∥ am; erit cab ⊥ ambn, adeoque (cum cb ⊥ ba sit) cb ⊥ ambn, consequ. cpbn ⊥ ambn.  Secet F
ipsius cp~, rectas bn~, am~ in d, e … erit cde = R … atque ced = cab"): in a triangle abc right
at b, with am perpendicular to its plane and bn, cp ∥ am,
1. cb is perpendicular to the plane ambn (`plane_perp_foot`: the foot of c on it is b);
2. so every plane through cb — cpbn among them — holds a perpendicular to it: the L-angle cde at
   d is right (§20);
3. F of cp meets the lines bn and am, at d and e (§7, §11);
4. the angle of the planes along am, measured at any point o of am, is cab — the L-angle ced.
The ratio of the circumferences ○ac : ○bc = 1 : sin cab, which Bolyai reads off the L-triangle
ced by §21, needs measure and is not formalized.
Footprint: A1–A8, A11, `Upper3` and `Normal3`. -/
theorem bolyai_25 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5)
    (h6 : G.A6) (h7 : G.A7) (h8 : G.A8) (h11 : G.A11) (hup : G.Upper3) (hn : G.Normal3)
    {P0 Q0 P1 Q1 A B C M N Pc : P} (hPQ : P0 ≠ Q0)
    (hA0 : G.Cong A P0 A Q0) (hM0 : G.Cong M P0 M Q0) (hB0 : G.Cong B P0 B Q0)
    (hB1 : G.Cong B P1 B Q1) (hC1 : G.Cong C P1 C Q1)
    (rB : G.Per A B C) (hAB : A ≠ B) (hCB : C ≠ B) (pMB : G.Per M A B) (pMC : G.Per M A C)
    (hMA : M ≠ A) (pB : G.BolyaiPar B N A M) (pCP : G.BolyaiPar C Pc A M) :
    (∀ W, G.Cong W P0 W Q0 → G.Per C B W) ∧ G.PlanePerp P1 Q1 P0 Q0 ∧
    (∃ D E, G.Col B N D ∧ G.FSurf C Pc D ∧ G.Col A M E ∧ G.FSurf C Pc E) ∧
    (∀ O Y Z, G.Col A M O → (∀ U, G.Col A M U → G.Per U O Y) → (∀ U, G.Col A M U → G.Per U O Z) →
      Y ≠ O → Z ≠ O → G.OS A M B Y → G.OS A M C Z → G.CongA B A C Y O Z) := by
  have hAM : A ≠ M := Ne.symm hMA
  have hN0 := par_in_plane h1 h2 h3 h4 h5 h6 h7 h8 hA0 hM0 hB0 pB
  have nBAC : ¬ G.Col B A C := fun k =>
    (per_col_eq h1 h2 h3 h4 h5 h6 h7 rB (col_swap h3 h4 h6 h7 k)).elim hAB hCB
  have hCA : C ≠ A := by intro e; apply nBAC; rw [e]; exact Or.inl (bet_trivial h3 h4 B A)
  obtain ⟨nABN, -⟩ := bolyai_par_os h1 h2 h3 h4 h5 h6 h7 h8 pB
  -- the plane σ of the triangle; am is normal to it
  obtain ⟨P2, Q2, hPQ2, hA2, hB2, hC2⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A B C
  have pp1 : G.PlanePerp P0 Q0 P2 Q2 := ⟨M, A, B, C, hM0, hA0, hA2, hB2, hC2, hMA, nBAC, pMB, pMC⟩
  have nall := normal_all h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 hA2 hB2 hC2 nBAC hMA pMB pMC
  have nM2 : ¬ G.Cong M P2 M Q2 := fun h => hMA (per_self h1 h2 h3 h4 h5 h6 h7 (nall M h))
  have pp2 : G.PlanePerp P2 Q2 P0 Q0 :=
    planePerp_symm h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ2 pp1 hA0 hB0 hA2 hB2 hAB
  have nC0 : ¬ G.Cong C P0 C Q0 := fun h =>
    nBAC (col_swap h3 h4 h6 h7
      (plane_meet_col h1 h2 h3 h4 h5 h6 h7 h8 hup hPQ hA2 hB2 hC2 hA0 hB0 h hM0 nM2))
  -- 1. the foot of c on the plane ambn is b
  obtain ⟨C', cC', fC'⟩ :=
    plane_perp_foot h1 h2 h3 h4 h5 h6 h7 h8 hup hn hPQ hPQ2 pp2 hA0 hB0 hA2 hB2 hAB hC2 nC0
  have eC : C' = B := per_per_eq h1 h2 h3 h4 h5 h6 h7 (fC' B hB0)
    (per_symm h1 h2 h3 h4 h5 h6 h7 (per_col h1 h2 h3 h4 h5 h6 h7 rB hAB (col_swap h3 h4 h6 h7 cC')))
  rw [eC] at fC'
  refine ⟨fC', ⟨C, B, A, N, hC1, hB1, hB0, hA0, hN0, hCB, nABN, fC' A hA0, fC' N hN0⟩, ?_, ?_⟩
  · -- 3. F of cp meets bn and am
    have nBNC : ¬ G.Col B N C := fun k =>
      nC0 (plane_col h1 h2 h3 h4 h5 h6 h7 k (Ne.symm pB.2.1) hB0 hN0)
    obtain ⟨D, W1, cD, hD⟩ := corr_exists h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
      (bolyai_7_space h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn pB pCP nBNC)
    obtain ⟨P3, Q3, hPQ3, hA3, hM3, hC3⟩ := plane_through h1 h2 h3 h4 h5 h6 hn A M C
    obtain ⟨E, W2, cE, hE⟩ := corr_exists h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hn
      (par_symm3 h1 h2 h3 h4 h5 h6 h7 h8 h11 hup hPQ3 hA3 hM3 hC3 pCP)
    exact ⟨D, E, cD, Or.inr ⟨W1, hD⟩, cE, Or.inr ⟨W2, hE⟩⟩
  · -- 4. the angle along am is cab
    intro O Y Z cO pY pZ hYO hZO sY sZ
    exact dihedral_move h1 h2 h3 h4 h5 h6 h7 h8 hup hn hAM (Or.inr (Or.inl (bet_trivial h3 h4 M A)))
      cO (fun _ k => per_col h1 h2 h3 h4 h5 h6 h7 pMB hMA k)
      (fun _ k => per_col h1 h2 h3 h4 h5 h6 h7 pMC hMA k) pY pZ (Ne.symm hAB) hCA hYO hZO sY sZ

/-- **Bolyai, Appendix §39, the first step** (Fig. 19: "et ab, cd sint ⊥res ad mn aequales;
manifesto est Δdec ≡ Δbea … atque ec = ea"): let ab, cd be equal perpendiculars to the line mn
(feet b ≠ d), with a and c on opposite sides — the segment ac crosses mn at e.  Then e is the
midpoint of ac and of bd, and the triangles dec, bea are congruent.  The right triangles abd,
cdb give ad ≡ cb (`l10_12`), and in the quadrilateral abcd with opposite sides equal the
diagonals bisect each other (`l7_21`).  The rest of §39 — triangles on ag between the curves
pq, st equidistant from mn, and their equal angle sums via §32 — rests on measure and area and is
not formalized.  Footprint: A1–A8. -/
theorem bolyai_39 (h1 : G.A1) (h2 : G.A2) (h3 : G.A3) (h4 : G.A4) (h5 : G.A5) (h6 : G.A6)
    (h7 : G.A7) (h8 : G.A8) {M N A B C D E : P} (hMN : M ≠ N) (cB : G.Col M N B)
    (cD : G.Col M N D) (fA : ∀ U, G.Col M N U → G.Per U B A) (fC : ∀ U, G.Col M N U → G.Per U D C)
    (hAB : A ≠ B) (e : G.Cong A B C D) (hBD : B ≠ D) (cE : G.Col M N E) (bE : G.Bet A E C) :
    G.Midpoint E A C ∧ G.Midpoint E B D ∧ G.Cong D E B E ∧ G.Cong E C E A ∧ G.Cong D C B A := by
  have hCD : C ≠ D := by
    intro e'; rw [e'] at e; exact hAB (h3 A B D e)
  have pA : G.Per A B D := per_symm h1 h2 h3 h4 h5 h6 h7 (fA D cD)
  have pC : G.Per C D B := per_symm h1 h2 h3 h4 h5 h6 h7 (fC B cB)
  have eAD : G.Cong A D C B := l10_12 h1 h2 h3 h4 h5 h6 h7 h8 pA pC e (h1 B D)
  have cBED : G.Col B E D := col3 h1 h2 h3 h4 h5 h6 h7 h8 hMN cB cE cD
  have nABC : ¬ G.Col A B C := fun k =>
    hBD (per_per_eq h1 h2 h3 h4 h5 h6 h7
      (per_col h1 h2 h3 h4 h5 h6 h7 pA hAB (col_swap h3 h4 h6 h7 k)) pC)
  have cBDM : G.Col B D M := col3 h1 h2 h3 h4 h5 h6 h7 h8 hMN cB cD (Or.inr (Or.inl (bet_trivial h3 h4 N M)))
  have cBDN : G.Col B D N := col3 h1 h2 h3 h4 h5 h6 h7 h8 hMN cB cD (Or.inl (bet_trivial h3 h4 M N))
  have nBCD : ¬ G.Col B C D := fun k =>
    hCD (per_self h1 h2 h3 h4 h5 h6 h7 (fC C (col3 h1 h2 h3 h4 h5 h6 h7 h8 hBD cBDM cBDN
      (col_swap h3 h4 h6 h7 (col_rot (col_rot k))))))
  have hCA : C ≠ A := by
    intro e'; rw [e'] at bE; rw [← h6 A E bE] at cE
    exact hAB (per_self h1 h2 h3 h4 h5 h6 h7 (fA A cE))
  have m1 : G.Midpoint E A C := l7_21 h1 h2 h3 h4 h5 h6 h7 h8 nABC hBD e
    (cong_comm h1 h2 (cong_symm h1 h2 eAD)) (Or.inl bE) cBED
  have m2 : G.Midpoint E B D := l7_21 h1 h2 h3 h4 h5 h6 h7 h8 nBCD hCA
    (cong_comm h1 h2 (cong_symm h1 h2 eAD)) (cong_symm h1 h2 e) cBED (Or.inl (bet_symm h3 h4 h6 h7 bE))
  exact ⟨m1, m2, cong_left_comm h1 h2 (cong_symm h1 h2 m2.2),
    cong_right_comm h1 h2 (cong_symm h1 h2 m1.2), cong_symm h1 h2 (cong_comm h1 h2 e)⟩

end Tarski

/-! ## Model 1: the Euclidean plane ℝ² -/

/-- A point of ℝ². -/
@[ext] structure E2 where
  x : ℝ
  y : ℝ

/-- The Euclidean plane as a Tarski geometry. -/
def euclid : Tarski E2 where
  Bet a b c := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b.x = a.x + t * (c.x - a.x) ∧ b.y = a.y + t * (c.y - a.y)
  Cong a b c d := (a.x - b.x)^2 + (a.y - b.y)^2 = (c.x - d.x)^2 + (c.y - d.y)^2

theorem euclid_a1 : euclid.A1 := by
  intro A B; simp only [euclid]; ring

theorem euclid_a2 : euclid.A2 := by
  intro A B C D E F h h'; simp only [euclid] at *; linarith

theorem euclid_a3 : euclid.A3 := by
  intro A B C h
  simp only [euclid] at h
  have h0 : (A.x - B.x)^2 + (A.y - B.y)^2 = 0 := by rw [h]; ring
  have hx : (A.x - B.x)^2 = 0 := by nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y)]
  have hy : (A.y - B.y)^2 = 0 := by nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y)]
  have hx' := (pow_eq_zero_iff two_ne_zero).mp hx
  have hy' := (pow_eq_zero_iff two_ne_zero).mp hy
  ext <;> linarith

theorem euclid_a6 : euclid.A6 := by
  intro A B h
  simp only [euclid] at h
  obtain ⟨t, -, -, hx, hy⟩ := h
  ext <;> linarith

theorem euclid_a8 : euclid.A8 := by
  refine ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ?_, ?_, ?_⟩
  · intro h; simp only [euclid] at h; obtain ⟨t, -, -, hx, -⟩ := h; linarith
  · intro h; simp only [euclid] at h; obtain ⟨t, -, -, -, hy⟩ := h; linarith
  · intro h; simp only [euclid] at h; obtain ⟨t, -, -, hx, hy⟩ := h; linarith

/-- A4 (segment construction) in ℝ²: E = B + k·(B − A) with k = |CD| / |AB|;
if A = B, any direction will do. -/
theorem euclid_a4 : euclid.A4 := by
  intro A B C D
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r^2 = (C.x - D.x)^2 + (C.y - D.y)^2 :=
    ⟨√((C.x - D.x)^2 + (C.y - D.y)^2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨E, hEx, hEy⟩ : ∃ E : E2, E.x = A.x + r ∧ E.y = A.y := ⟨⟨_, _⟩, rfl, rfl⟩
    refine ⟨E, ?_, ?_⟩
    · simp only [euclid]
      exact ⟨0, le_refl 0, zero_le_one, by ring, by ring⟩
    · simp only [euclid]; rw [hEx, hEy]; linear_combination hr
  · have hS : 0 < (B.x - A.x)^2 + (B.y - A.y)^2 := by
      by_contra h
      push Not at h
      have hx : (B.x - A.x)^2 = 0 := by nlinarith [sq_nonneg (B.x - A.x), sq_nonneg (B.y - A.y)]
      have hy : (B.y - A.y)^2 = 0 := by nlinarith [sq_nonneg (B.x - A.x), sq_nonneg (B.y - A.y)]
      have hx' := (pow_eq_zero_iff two_ne_zero).mp hx
      have hy' := (pow_eq_zero_iff two_ne_zero).mp hy
      exact hAB (by ext <;> linarith)
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L^2 = (B.x - A.x)^2 + (B.y - A.y)^2 :=
      ⟨√((B.x - A.x)^2 + (B.y - A.y)^2), Real.sqrt_pos.mpr hS, Real.sq_sqrt hS.le⟩
    obtain ⟨k, hk0, hkL⟩ : ∃ k : ℝ, 0 ≤ k ∧ k * L = r :=
      ⟨r * L⁻¹, mul_nonneg hr0 (inv_nonneg.mpr hL0.le),
        by rw [mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]⟩
    obtain ⟨t, ht0, htk⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * (1 + k) = 1 :=
      ⟨(1 + k)⁻¹, inv_nonneg.mpr (by linarith),
        inv_mul_cancel₀ (by linarith : (0:ℝ) < 1 + k).ne'⟩
    have ht1 : t ≤ 1 := by nlinarith [mul_nonneg ht0 hk0]
    obtain ⟨E, hEx, hEy⟩ : ∃ E : E2, E.x = B.x + k * (B.x - A.x) ∧ E.y = B.y + k * (B.y - A.y) :=
      ⟨⟨_, _⟩, rfl, rfl⟩
    refine ⟨E, ?_, ?_⟩
    · simp only [euclid]
      refine ⟨t, ht0, ht1, ?_, ?_⟩
      · rw [hEx]; linear_combination (-(B.x - A.x)) * htk
      · rw [hEy]; linear_combination (-(B.y - A.y)) * htk
    · simp only [euclid]; rw [hEx, hEy]
      linear_combination (-k^2) * hL + (k * L + r) * hkL + hr

/-! ### A5 in ℝ² (five-segment axiom)

If B = (1 − u)·A + u·C, the lengths AB and BC fix u and |AC| (since A ≠ B), and Stewart's
theorem then fixes |CD| from |AD| and |BD|. -/

/-- Squared distance in ℝ² (`euclid.Cong a b c d` is `d2 a b = d2 c d`). -/
def d2 (a b : E2) : ℝ := (a.x - b.x)^2 + (a.y - b.y)^2

theorem d2_pos (A B : E2) (h : A ≠ B) : 0 < d2 A B := by
  simp only [d2]
  by_contra h'
  push Not at h'
  have hx : (A.x - B.x)^2 = 0 := by nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y)]
  have hy : (A.y - B.y)^2 = 0 := by nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y)]
  have hx' := (pow_eq_zero_iff two_ne_zero).mp hx
  have hy' := (pow_eq_zero_iff two_ne_zero).mp hy
  exact h (by ext <;> linarith)

/-- Two non-negative reals with equal squares are equal. -/
theorem nn_eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  have h0 : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1 <;> linarith

/-- B = A + u·(C − A): the two partial lengths, and Stewart's theorem for any D. -/
theorem euc_seg (A B C : E2) (u : ℝ) (hx : B.x = A.x + u * (C.x - A.x))
    (hy : B.y = A.y + u * (C.y - A.y)) :
    d2 A B = u^2 * d2 A C ∧ d2 B C = (1 - u)^2 * d2 A C ∧
    ∀ D : E2, d2 B D = (1 - u) * d2 A D + u * d2 C D - u * (1 - u) * d2 A C := by
  refine ⟨?_, ?_, fun D => ?_⟩ <;> simp only [d2]
  · linear_combination (-A.x*u - A.x + B.x + C.x*u) * hx + (-A.y*u - A.y + B.y + C.y*u) * hy
  · linear_combination (-A.x*u + A.x + B.x + C.x*u - 2*C.x) * hx
      + (-A.y*u + A.y + B.y + C.y*u - 2*C.y) * hy
  · linear_combination (-A.x*u + A.x + B.x + C.x*u - 2*D.x) * hx
      + (-A.y*u + A.y + B.y + C.y*u - 2*D.y) * hy

theorem euclid_a5 : euclid.A5 := by
  intro A B C D A' B' C' D' hAB hBet hBet' e1 e2 e3 e4
  have e1 : d2 A B = d2 A' B' := e1
  have e2 : d2 B C = d2 B' C' := e2
  have e3 : d2 A D = d2 A' D' := e3
  have e4 : d2 B D = d2 B' D' := e4
  show d2 C D = d2 C' D'
  obtain ⟨u, hu0, hu1, hx, hy⟩ := hBet
  obtain ⟨u', hu0', hu1', hx', hy'⟩ := hBet'
  obtain ⟨fa, fb, fD⟩ := euc_seg A B C u hx hy
  obtain ⟨fa', fb', fD'⟩ := euc_seg A' B' C' u' hx' hy'
  rw [← e1] at fa'
  rw [← e2] at fb'
  have ha : 0 < d2 A B := d2_pos A B hAB
  have hL : d2 A C ≠ 0 := by intro h; rw [h, mul_zero] at fa; linarith
  have hL' : d2 A' C' ≠ 0 := by intro h; rw [h, mul_zero] at fa'; linarith
  have key : ((1 - u) * u')^2 * (d2 A C * d2 A' C') = ((1 - u') * u)^2 * (d2 A C * d2 A' C') := by
    linear_combination (-(u'^2 * d2 A' C')) * fb - d2 B C * fa' + (u^2 * d2 A C) * fb'
      + d2 B C * fa
  have hk : (1 - u) * u' = (1 - u') * u :=
    nn_eq_of_sq_eq (mul_nonneg (by linarith) hu0') (mul_nonneg (by linarith) hu0)
      (mul_right_cancel₀ (mul_ne_zero hL hL') key)
  have huu : u = u' := by linear_combination -hk
  rw [← huu] at fa' fD'
  have hupos : 0 < u := by
    rcases hu0.lt_or_eq with h | h
    · exact h
    · have : u^2 * d2 A C = 0 := by rw [← h]; ring
      linarith
  have hLL : d2 A C = d2 A' C' := by
    have h2 : u^2 * d2 A C = u^2 * d2 A' C' := by linear_combination -fa + fa'
    exact mul_left_cancel₀ (pow_ne_zero 2 hupos.ne') h2
  apply mul_left_cancel₀ hupos.ne'
  linear_combination -fD D + fD' D' + e4 - (1 - u) * e3 + u * (1 - u) * hLL

/-! ### A9 in ℝ² (upper dimension)

Points equidistant from X ≠ Y satisfy one linear equation a·(Q − P)ₓ + b·(Q − P)ᵧ = 0 with
(a, b) = Y − X ≠ 0: they lie on one line. Along the line take the coordinate λ(P) = −b·Pₓ + a·Pᵧ;
of three reals one lies between the other two, and that point lies between the other two. -/

/-- The coordinate along the perpendicular bisector of XY. -/
def lam (X Y P : E2) : ℝ := -(Y.y - X.y) * P.x + (Y.x - X.x) * P.y

theorem euc_bet_line (a b : ℝ) (hm : 0 < a^2 + b^2) (P Q R : E2)
    (hQ : a * (Q.x - P.x) + b * (Q.y - P.y) = 0) (hR : a * (R.x - P.x) + b * (R.y - P.y) = 0)
    (hbtw : (-b * P.x + a * P.y ≤ -b * Q.x + a * Q.y ∧ -b * Q.x + a * Q.y ≤ -b * R.x + a * R.y) ∨
      (-b * R.x + a * R.y ≤ -b * Q.x + a * Q.y ∧ -b * Q.x + a * Q.y ≤ -b * P.x + a * P.y)) :
    euclid.Bet P Q R := by
  obtain ⟨lP, hlP⟩ : ∃ l : ℝ, l = -b * P.x + a * P.y := ⟨_, rfl⟩
  obtain ⟨lQ, hlQ⟩ : ∃ l : ℝ, l = -b * Q.x + a * Q.y := ⟨_, rfl⟩
  obtain ⟨lR, hlR⟩ : ∃ l : ℝ, l = -b * R.x + a * R.y := ⟨_, rfl⟩
  rw [← hlP, ← hlQ, ← hlR] at hbtw
  have fQx : (a^2 + b^2) * (Q.x - P.x) = -b * (lQ - lP) := by
    linear_combination a * hQ + b * hlQ - b * hlP
  have fQy : (a^2 + b^2) * (Q.y - P.y) = a * (lQ - lP) := by
    linear_combination b * hQ - a * hlQ + a * hlP
  have fRx : (a^2 + b^2) * (R.x - P.x) = -b * (lR - lP) := by
    linear_combination a * hR + b * hlR - b * hlP
  have fRy : (a^2 + b^2) * (R.y - P.y) = a * (lR - lP) := by
    linear_combination b * hR - a * hlR + a * hlP
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (lR - lP) = lQ - lP := by
    rcases eq_or_ne lP lR with h | h
    · refine ⟨0, le_refl 0, zero_le_one, ?_⟩
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : 0 < lR - lP := lt_of_le_of_ne (by linarith) (fun e => h (by linarith))
        have he : (lQ - lP) * (lR - lP)⁻¹ * (lR - lP) = lQ - lP := by
          linear_combination (lQ - lP) * inv_mul_cancel₀ hd.ne'
        refine ⟨(lQ - lP) * (lR - lP)⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hd.le), ?_, he⟩
        exact le_of_mul_le_mul_right (by rw [he, one_mul]; linarith) hd
      · have hd : 0 < lP - lR := lt_of_le_of_ne (by linarith) (fun e => h (by linarith))
        have he : (lP - lQ) * (lP - lR)⁻¹ * (lP - lR) = lP - lQ := by
          linear_combination (lP - lQ) * inv_mul_cancel₀ hd.ne'
        refine ⟨(lP - lQ) * (lP - lR)⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hd.le), ?_, ?_⟩
        · exact le_of_mul_le_mul_right (by rw [he, one_mul]; linarith) hd
        · linear_combination -he
  show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q.x = P.x + t * (R.x - P.x) ∧ Q.y = P.y + t * (R.y - P.y)
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · apply mul_left_cancel₀ hm.ne'
    linear_combination fQx - t * fRx + b * ht
  · apply mul_left_cancel₀ hm.ne'
    linear_combination fQy - t * fRy - a * ht

theorem euc_bet_of_eqd (X Y : E2) (hXY : X ≠ Y) (P Q R : E2) (hP : d2 P X = d2 P Y)
    (hQ : d2 Q X = d2 Q Y) (hR : d2 R X = d2 R Y)
    (hbtw : (lam X Y P ≤ lam X Y Q ∧ lam X Y Q ≤ lam X Y R) ∨
      (lam X Y R ≤ lam X Y Q ∧ lam X Y Q ≤ lam X Y P)) :
    euclid.Bet P Q R := by
  have hm : 0 < (Y.x - X.x)^2 + (Y.y - X.y)^2 := by
    have h1 := d2_pos X Y hXY
    have h2 : d2 X Y = (Y.x - X.x)^2 + (Y.y - X.y)^2 := by simp only [d2]; ring
    linarith
  simp only [d2] at hP hQ hR
  exact euc_bet_line (Y.x - X.x) (Y.y - X.y) hm P Q R
    (by linear_combination (hQ - hP) / 2) (by linear_combination (hR - hP) / 2) hbtw

theorem euclid_a9 : euclid.A9 := by
  intro A B C X Y hXY hA hB hC
  have hA : d2 A X = d2 A Y := hA
  have hB : d2 B X = d2 B Y := hB
  have hC : d2 C X = d2 C Y := hC
  rcases le_total (lam X Y A) (lam X Y B) with h1 | h1 <;>
  rcases le_total (lam X Y B) (lam X Y C) with h2 | h2 <;>
  rcases le_total (lam X Y A) (lam X Y C) with h3 | h3 <;>
  first
  | exact Or.inl (euc_bet_of_eqd X Y hXY A B C hA hB hC
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩))
  | exact Or.inr (Or.inl (euc_bet_of_eqd X Y hXY B C A hB hC hA
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩)))
  | exact Or.inr (Or.inr (euc_bet_of_eqd X Y hXY C A B hC hA hB
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩)))

/-! ### A7 in ℝ² (inner Pasch)

X = A + p(C − A), Y = B + q(C − B). Then q·X + p(1−q)·B = p·Y + q(1−p)·A, both sides with
coefficient sum σ = q + p − pq; dividing by σ gives Z on XB and on YA. If q = 0, Y = B and
Z = Y will do. -/

theorem euclid_a7 : euclid.A7 := by
  intro A B C X Y hX hY
  obtain ⟨p, hp0, hp1, hxx, hxy⟩ := hX
  obtain ⟨q, hq0, hq1, hyx, hyy⟩ := hY
  rcases hq0.lt_or_eq with hq | hq
  · have hσ : 0 < q + p - p * q := by nlinarith [mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1 - q)]
    have hσi : (q + p - p * q) * (q + p - p * q)⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = p * (1 - q) * (q + p - p * q)⁻¹ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = q * (1 - p) * (q + p - p * q)⁻¹ := ⟨_, rfl⟩
    have hrr : r * (q + p - p * q) = p * (1 - q) := by
      rw [hr]; linear_combination p * (1 - q) * hσi
    have hvv : v * (q + p - p * q) = q * (1 - p) := by
      rw [hv]; linear_combination q * (1 - p) * hσi
    have hr0 : 0 ≤ r := by
      rw [hr]; exact mul_nonneg (mul_nonneg hp0 (by linarith)) (inv_nonneg.mpr hσ.le)
    have hv0 : 0 ≤ v := by
      rw [hv]; exact mul_nonneg (mul_nonneg hq0 (by linarith)) (inv_nonneg.mpr hσ.le)
    have hr1 : r ≤ 1 := le_of_mul_le_mul_right (by rw [hrr, one_mul]; nlinarith) hσ
    have hv1 : v ≤ 1 := le_of_mul_le_mul_right (by rw [hvv, one_mul]; nlinarith) hσ
    obtain ⟨Z, hzx, hzy⟩ : ∃ Z : E2, Z.x = X.x + r * (B.x - X.x) ∧ Z.y = X.y + r * (B.y - X.y) :=
      ⟨⟨_, _⟩, rfl, rfl⟩
    refine ⟨Z, ?_, ?_⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z.x = X.x + t * (B.x - X.x) ∧ Z.y = X.y + t * (B.y - X.y)
      exact ⟨r, hr0, hr1, hzx, hzy⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z.x = Y.x + t * (A.x - Y.x) ∧ Z.y = Y.y + t * (A.y - Y.y)
      refine ⟨v, hv0, hv1, ?_, ?_⟩
      · apply mul_left_cancel₀ hσ.ne'
        linear_combination (q + p - p * q) * hzx + (B.x - X.x) * hrr - (A.x - Y.x) * hvv
          + q * hxx - p * hyx
      · apply mul_left_cancel₀ hσ.ne'
        linear_combination (q + p - p * q) * hzy + (B.y - X.y) * hrr - (A.y - Y.y) * hvv
          + q * hxy - p * hyy
  · refine ⟨Y, ?_, ?_⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y.x = X.x + t * (B.x - X.x) ∧ Y.y = X.y + t * (B.y - X.y)
      exact ⟨1, zero_le_one, le_refl 1, by linear_combination hyx - (C.x - B.x) * hq,
        by linear_combination hyy - (C.y - B.y) * hq⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y.x = Y.x + t * (A.x - Y.x) ∧ Y.y = Y.y + t * (A.y - Y.y)
      exact ⟨0, le_refl 0, zero_le_one, by ring, by ring⟩

/-! ### A10 in ℝ² (Euclid's axiom)

D = A + p(T − A) with p > 0 (A ≠ D), D = B + q(C − B). Stretch from A by 1/p:
X = A + (B − A)/p, Y = A + (C − A)/p. Then B is on AX, C on AY, and T = X + q(Y − X). -/

theorem euclid_a10 : euclid.A10 := by
  intro A B C D T hADT hBDC hAD
  obtain ⟨p, hp0, hp1, hdx, hdy⟩ := hADT
  obtain ⟨q, hq0, hq1, hdx', hdy'⟩ := hBDC
  have hp : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hdx hdy
      exact absurd (E2.ext (by linarith) (by linarith)) hAD
  have hpi : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  obtain ⟨X, hXx, hXy⟩ : ∃ X : E2, X.x = A.x + p⁻¹ * (B.x - A.x) ∧ X.y = A.y + p⁻¹ * (B.y - A.y) :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  obtain ⟨Y, hYx, hYy⟩ : ∃ Y : E2, Y.x = A.x + p⁻¹ * (C.x - A.x) ∧ Y.y = A.y + p⁻¹ * (C.y - A.y) :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ B.x = A.x + t * (X.x - A.x) ∧ B.y = A.y + t * (X.y - A.y)
    exact ⟨p, hp0, hp1, by linear_combination -(B.x - A.x) * hpi - p * hXx,
      by linear_combination -(B.y - A.y) * hpi - p * hXy⟩
  · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ C.x = A.x + t * (Y.x - A.x) ∧ C.y = A.y + t * (Y.y - A.y)
    exact ⟨p, hp0, hp1, by linear_combination -(C.x - A.x) * hpi - p * hYx,
      by linear_combination -(C.y - A.y) * hpi - p * hYy⟩
  · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ T.x = X.x + t * (Y.x - X.x) ∧ T.y = X.y + t * (Y.y - X.y)
    exact ⟨q, hq0, hq1,
      by linear_combination -(1 - q) * hXx - q * hYx - (T.x - A.x) * hpi - p⁻¹ * hdx + p⁻¹ * hdx',
      by linear_combination -(1 - q) * hXy - q * hYy - (T.y - A.y) * hpi - p⁻¹ * hdy + p⁻¹ * hdy'⟩

/-! ### A11 in ℝ² (continuity)

If X ⊆ {A}, B = A works. Otherwise pick x₀ ∈ X, x₀ ≠ A, and put d = x₀ − A. Every y ∈ Y lies on
the ray A + ℓ·d with ℓ ≥ 1 (since x₀ is between A and y), and every x ∈ X on the same ray with
ℓ(x) ≤ ℓ(y). Take B = A + S·d, S = sup ℓ(X): then ℓ(x) ≤ S ≤ ℓ(y), so B is between x and y.
This is the one place where the completeness of ℝ is used. -/

theorem euclid_a11 : euclid.A11 := by
  intro X Y hXY
  obtain ⟨A, hA⟩ := hXY
  by_cases hX : ∃ x0 ∈ X, x0 ≠ A
  swap
  · push Not at hX
    refine ⟨A, fun x hx y _ => ?_⟩
    rw [hX x hx]
    show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A.x = A.x + t * (y.x - A.x) ∧ A.y = A.y + t * (y.y - A.y)
    exact ⟨0, le_refl 0, zero_le_one, by ring, by ring⟩
  obtain ⟨x0, hx0, hx0A⟩ := hX
  by_cases hY : Y.Nonempty
  swap
  · exact ⟨A, fun x _ y hy => absurd ⟨y, hy⟩ hY⟩
  obtain ⟨y0, hy0⟩ := hY
  obtain ⟨dx, dy, hdx, hdy⟩ : ∃ dx dy : ℝ, dx = x0.x - A.x ∧ dy = x0.y - A.y := ⟨_, _, rfl, rfl⟩
  have hm : 0 < dx^2 + dy^2 := by
    have h1 := d2_pos x0 A hx0A
    have e : d2 x0 A = dx^2 + dy^2 := by simp only [d2]; rw [hdx, hdy]
    linarith
  have hmi : (dx^2 + dy^2) * (dx^2 + dy^2)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  obtain ⟨ell, hell⟩ : ∃ f : E2 → ℝ,
      ∀ P, f P = ((P.x - A.x) * dx + (P.y - A.y) * dy) * (dx^2 + dy^2)⁻¹ := ⟨_, fun _ => rfl⟩
  have hell_of : ∀ P : E2, ∀ l : ℝ, P.x = A.x + l * dx → P.y = A.y + l * dy → ell P = l := by
    intro P l h1 h2
    rw [hell P]
    linear_combination (dx * (dx^2 + dy^2)⁻¹) * h1 + (dy * (dx^2 + dy^2)⁻¹) * h2 + l * hmi
  -- Y lies on the ray beyond x₀
  have hYray : ∀ y ∈ Y, 1 ≤ ell y ∧ y.x = A.x + ell y * dx ∧ y.y = A.y + ell y * dy := by
    intro y hy
    obtain ⟨t, ht0, ht1, h1, h2⟩ := hA x0 hx0 y hy
    have htp : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1 h2
        exact absurd (E2.ext (by linarith) (by linarith)) hx0A
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ htp.ne'
    have e1 : y.x = A.x + t⁻¹ * dx := by
      linear_combination -(y.x - A.x) * hti - t⁻¹ * h1 - t⁻¹ * hdx
    have e2 : y.y = A.y + t⁻¹ * dy := by
      linear_combination -(y.y - A.y) * hti - t⁻¹ * h2 - t⁻¹ * hdy
    have hl := hell_of y t⁻¹ e1 e2
    refine ⟨?_, by rw [hl]; exact e1, by rw [hl]; exact e2⟩
    rw [hl]
    have := mul_le_mul_of_nonneg_right ht1 (inv_nonneg.mpr ht0)
    linarith
  -- X lies on the same ray, before every point of Y
  have hXray : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ ell x ∧ ell x ≤ ell y ∧
      x.x = A.x + ell x * dx ∧ x.y = A.y + ell x * dy := by
    intro x hx y hy
    obtain ⟨hy1, hyx, hyy⟩ := hYray y hy
    obtain ⟨t, ht0, ht1, h1, h2⟩ := hA x hx y hy
    have e1 : x.x = A.x + (t * ell y) * dx := by rw [h1, hyx]; ring
    have e2 : x.y = A.y + (t * ell y) * dy := by rw [h2, hyy]; ring
    have hl := hell_of x (t * ell y) e1 e2
    refine ⟨?_, ?_, by rw [hl]; exact e1, by rw [hl]; exact e2⟩
    · rw [hl]; exact mul_nonneg ht0 (by linarith)
    · rw [hl]
      have := mul_le_mul_of_nonneg_right ht1 (by linarith : (0:ℝ) ≤ ell y)
      linarith
  -- the supremum
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = sSup (ell '' X) := ⟨_, rfl⟩
  have hbdd : BddAbove (ell '' X) :=
    ⟨ell y0, by rintro _ ⟨x, hx, rfl⟩; exact (hXray x hx y0 hy0).2.1⟩
  have hXS : ∀ x ∈ X, ell x ≤ S := fun x hx => by
    rw [hS]; exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hSY : ∀ y ∈ Y, S ≤ ell y := fun y hy => by
    rw [hS]
    exact csSup_le ⟨ell x0, x0, hx0, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hXray x hx y hy).2.1)
  obtain ⟨B, hBx, hBy⟩ : ∃ B : E2, B.x = A.x + S * dx ∧ B.y = A.y + S * dy := ⟨⟨_, _⟩, rfl, rfl⟩
  refine ⟨B, fun x hx y hy => ?_⟩
  obtain ⟨-, -, hxx, hxy⟩ := hXray x hx y hy
  obtain ⟨-, hyx, hyy⟩ := hYray y hy
  have h1 := mul_le_mul_of_nonneg_right (hXS x hx) hm.le
  have h2 := mul_le_mul_of_nonneg_right (hSY y hy) hm.le
  apply euc_bet_line (-dy) dx (by nlinarith) x B y
  · rw [hBx, hBy, hxx, hxy]; ring
  · rw [hyx, hyy, hxx, hxy]; ring
  · right
    constructor
    · rw [hyx, hyy, hBx, hBy]; nlinarith
    · rw [hBx, hBy, hxx, hxy]; nlinarith

/-! ## Model 2: the hyperboloid model of S -/

/-- A vector of Minkowski space ℝ^(1,2). -/
@[ext] structure P3 where
  t : ℝ
  x : ℝ
  y : ℝ

/-- The Minkowski form. -/
def mf (p q : P3) : ℝ := -(p.t * q.t) + p.x * q.x + p.y * q.y

/-- Points of the hyperbolic plane: the upper sheet of ⟨v, v⟩ = −1. -/
abbrev HPt := {v : P3 // mf v v = -1 ∧ 0 < v.t}

/-- The hyperbolic plane as a Tarski geometry. -/
def hyper : Tarski HPt where
  Bet a b c := ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ b.1.t = s * a.1.t + u * c.1.t ∧
    b.1.x = s * a.1.x + u * c.1.x ∧ b.1.y = s * a.1.y + u * c.1.y
  Cong a b c d := mf a.1 b.1 = mf c.1 d.1

/-- Two points of the sheet with ⟨a, b⟩ = −1 (distance 0) coincide. -/
theorem eq_of_mf (a b : HPt) (h : mf a.1 b.1 = -1) : a = b := by
  have ha := a.2.1
  have hb := b.2.1
  simp only [mf] at ha hb h
  have key : (a.1.t - b.1.t)^2 + (a.1.x * b.1.y - a.1.y * b.1.x)^2 = 0 := by
    linear_combination
      (b.1.t^2 - 1 + (-(b.1.t * b.1.t) + b.1.x * b.1.x + b.1.y * b.1.y + 1)) * ha
      + (a.1.t^2 - 1) * hb
      - (2 * (a.1.t * b.1.t - 1) + (-(a.1.t * b.1.t) + a.1.x * b.1.x + a.1.y * b.1.y + 1)) * h
  have ht2 : (a.1.t - b.1.t)^2 = 0 := by
    nlinarith [sq_nonneg (a.1.t - b.1.t), sq_nonneg (a.1.x * b.1.y - a.1.y * b.1.x)]
  have ht := (pow_eq_zero_iff two_ne_zero).mp ht2
  have k2 : (a.1.x - b.1.x)^2 + (a.1.y - b.1.y)^2 = (a.1.t - b.1.t)^2 := by
    linear_combination ha + hb - 2 * h
  rw [ht2] at k2
  have hx2 : (a.1.x - b.1.x)^2 = 0 := by
    nlinarith [sq_nonneg (a.1.x - b.1.x), sq_nonneg (a.1.y - b.1.y)]
  have hy2 : (a.1.y - b.1.y)^2 = 0 := by
    nlinarith [sq_nonneg (a.1.x - b.1.x), sq_nonneg (a.1.y - b.1.y)]
  have hx := (pow_eq_zero_iff two_ne_zero).mp hx2
  have hy := (pow_eq_zero_iff two_ne_zero).mp hy2
  apply Subtype.ext
  apply P3.ext <;> linarith

theorem hyper_a1 : hyper.A1 := by
  intro A B
  show mf A.1 B.1 = mf B.1 A.1
  simp only [mf]; ring

theorem hyper_a2 : hyper.A2 := by
  intro A B C D E F h h'
  exact Eq.trans (Eq.symm (h : mf A.1 B.1 = mf C.1 D.1)) (h' : mf A.1 B.1 = mf E.1 F.1)

theorem hyper_a3 : hyper.A3 := by
  intro A B C h
  exact eq_of_mf A B (Eq.trans (h : mf A.1 B.1 = mf C.1 C.1) C.2.1)

theorem hyper_a6 : hyper.A6 := by
  intro A B h
  obtain ⟨s, u, hs, hu, ht, hx, hy⟩ := h
  have hA := A.2.1
  have hB := B.2.1
  simp only [mf] at hA hB
  rw [ht, hx, hy] at hB
  have hk : (s + u)^2 = 1 := by linear_combination (s + u)^2 * hA - hB
  have hk' : s + u = 1 := by
    have h0 : (s + u - 1) * (s + u + 1) = 0 := by linear_combination hk
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · linarith
  have e1 : B.1.t = A.1.t := by rw [ht]; linear_combination A.1.t * hk'
  have e2 : B.1.x = A.1.x := by rw [hx]; linear_combination A.1.x * hk'
  have e3 : B.1.y = A.1.y := by rw [hy]; linear_combination A.1.y * hk'
  exact Subtype.ext (P3.ext e1.symm e2.symm e3.symm)

/-- Three points of the hyperbolic plane (rational coordinates: 25/9 − 16/9 = 1). -/
noncomputable def ho : HPt := ⟨⟨1, 0, 0⟩, by norm_num [mf], by norm_num⟩
noncomputable def hp : HPt := ⟨⟨5/3, 4/3, 0⟩, by norm_num [mf], by norm_num⟩
noncomputable def hq : HPt := ⟨⟨5/3, 0, 4/3⟩, by norm_num [mf], by norm_num⟩

theorem hyper_a8 : hyper.A8 := by
  refine ⟨ho, hp, hq, ?_, ?_, ?_⟩
  · rintro ⟨s, u, -, -, -, hx, -⟩; simp only [ho, hp, hq] at hx; linarith
  · rintro ⟨s, u, -, -, -, -, hy⟩; simp only [ho, hp, hq] at hy; linarith
  · rintro ⟨s, u, -, -, ht, hx, hy⟩; simp only [ho, hp, hq] at ht hx hy; linarith

/-! ### A4 in the hyperboloid

Segment construction: E = K·B + β·v, where K = cosh |CD| = −⟨C, D⟩, v ⊥ B is the direction at B
pointing away from A, and β² ⟨v, v⟩ = K² − 1 puts E on the sheet. Two facts of the model are
needed first: the sheet's "reverse Cauchy–Schwarz" −⟨a, b⟩ ≥ 1 (distances are real), and that
a unit timelike vector with ⟨E, B⟩ < 0 lies on the same (upper) sheet as B. -/

theorem mf_comm (p q : P3) : mf p q = mf q p := by simp only [mf]; ring

/-- A vector with ⟨E, E⟩ = −1 and ⟨E, B⟩ < 0 for some B on the upper sheet is itself on the
upper sheet. -/
theorem future (E : P3) (B : HPt) (hE : mf E E = -1) (h : mf E B.1 < 0) : 0 < E.t := by
  by_contra hneg
  push Not at hneg
  have hB := B.2.1
  have hBt := B.2.2
  simp only [mf] at hE hB h
  have h2 : E.t * B.1.t ≤ 0 := by nlinarith
  have h3 : 0 < (E.t * B.1.t - (E.x * B.1.x + E.y * B.1.y)) *
      (-(E.t * B.1.t) - (E.x * B.1.x + E.y * B.1.y)) := mul_pos (by linarith) (by linarith)
  have hcs : (E.x * B.1.x + E.y * B.1.y)^2 + (E.x * B.1.y - E.y * B.1.x)^2
      = (E.t^2 - 1) * (B.1.t^2 - 1) := by
    linear_combination (B.1.x^2 + B.1.y^2) * hE + (E.t^2 - 1) * hB
  nlinarith [sq_nonneg (E.x * B.1.y - E.y * B.1.x), sq_nonneg E.t, sq_nonneg B.1.x,
    sq_nonneg B.1.y]

/-- Reverse Cauchy–Schwarz on the sheet: −⟨a, b⟩ = cosh d(a, b) ≥ 1. -/
theorem one_le_neg_mf (a b : HPt) : 1 ≤ -mf a.1 b.1 := by
  have ha := a.2.1
  have hb := b.2.1
  have hat0 := a.2.2
  have hbt0 := b.2.2
  simp only [mf] at ha hb ⊢
  have hat : 1 ≤ a.1.t := by
    by_contra h
    push Not at h
    have : (a.1.t - 1) * (a.1.t + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg a.1.x, sq_nonneg a.1.y]
  have hbt : 1 ≤ b.1.t := by
    by_contra h
    push Not at h
    have : (b.1.t - 1) * (b.1.t + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg b.1.x, sq_nonneg b.1.y]
  have hab : 1 ≤ a.1.t * b.1.t := one_le_mul_of_one_le_of_one_le hat hbt
  have key : (a.1.t * b.1.t - a.1.x * b.1.x - a.1.y * b.1.y - 1) *
      (a.1.t * b.1.t - a.1.x * b.1.x - a.1.y * b.1.y + 1 - 2 * (a.1.t * b.1.t))
      + (a.1.t - b.1.t)^2 + (a.1.x * b.1.y - a.1.y * b.1.x)^2 = 0 := by
    linear_combination (b.1.x^2 + b.1.y^2) * ha + (a.1.t^2 - 1) * hb
  by_contra h
  push Not at h
  have : 0 < (a.1.t * b.1.t - a.1.x * b.1.x - a.1.y * b.1.y - 1) *
      (a.1.t * b.1.t - a.1.x * b.1.x - a.1.y * b.1.y + 1 - 2 * (a.1.t * b.1.t)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  nlinarith [sq_nonneg (a.1.t - b.1.t), sq_nonneg (a.1.x * b.1.y - a.1.y * b.1.x)]

/-- From P, along a tangent direction w (⟨P, w⟩ = 0, w spacelike), there is a point E of the
sheet at "distance cosh = K" from P: E = K·P + β·w with β ≥ 0. -/
theorem hyper_ray (P : HPt) (w : P3) (hw : mf P.1 w = 0) (hq : 0 < mf w w) (K : ℝ)
    (hK : 1 ≤ K) :
    ∃ β : ℝ, 0 ≤ β ∧ ∃ E : HPt, E.1.t = K * P.1.t + β * w.t ∧ E.1.x = K * P.1.x + β * w.x ∧
      E.1.y = K * P.1.y + β * w.y ∧ mf P.1 E.1 = -K := by
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β^2 * mf w w = K^2 - 1 := by
    have hK2 : 0 ≤ K^2 - 1 := by nlinarith
    refine ⟨√((K^2 - 1) * (mf w w)⁻¹), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (mul_nonneg hK2 (inv_nonneg.mpr hq.le)), mul_assoc,
      inv_mul_cancel₀ hq.ne', mul_one]
  obtain ⟨V, hVt, hVx, hVy⟩ : ∃ V : P3, V.t = K * P.1.t + β * w.t ∧
      V.x = K * P.1.x + β * w.x ∧ V.y = K * P.1.y + β * w.y := ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩
  have hP := P.2.1
  have hw' := hw
  have hβ' := hβ
  simp only [mf] at hP hw' hβ'
  have hPV : mf P.1 V = -K := by
    simp only [mf]; rw [hVt, hVx, hVy]
    linear_combination K * hP + β * hw'
  have hVV : mf V V = -1 := by
    simp only [mf]; rw [hVt, hVx, hVy]
    linear_combination K^2 * hP + 2 * K * β * hw' + hβ'
  have hVt0 : 0 < V.t := future V P hVV (by rw [mf_comm]; linarith)
  exact ⟨β, hβ0, ⟨V, hVV, hVt0⟩, hVt, hVx, hVy, hPV⟩

/-- A4 (segment construction) in the hyperboloid. -/
theorem hyper_a4 : hyper.A4 := by
  intro A B C D
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = -mf C.1 D.1 := ⟨_, rfl⟩
  have hK : 1 ≤ K := by rw [hKdef]; exact one_le_neg_mf C D
  have hCong : ∀ E : HPt, mf B.1 E.1 = -K → hyper.Cong B E C D := by
    intro E h
    show mf B.1 E.1 = mf C.1 D.1
    rw [h, hKdef]; ring
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨w, hwt, hwx, hwy⟩ : ∃ w : P3, w.t = A.1.x ∧ w.x = A.1.t ∧ w.y = 0 :=
      ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩
    have hA := A.2.1
    simp only [mf] at hA
    have hw : mf A.1 w = 0 := by simp only [mf]; rw [hwt, hwx, hwy]; ring
    have hq : 0 < mf w w := by
      simp only [mf]; rw [hwt, hwx, hwy]; nlinarith [sq_nonneg A.1.y]
    obtain ⟨β, -, E, -, -, -, hAE⟩ := hyper_ray A w hw hq K hK
    refine ⟨E, ?_, hCong E hAE⟩
    show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ A.1.t = s * A.1.t + u * E.1.t ∧
      A.1.x = s * A.1.x + u * E.1.x ∧ A.1.y = s * A.1.y + u * E.1.y
    exact ⟨1, 0, zero_le_one, le_refl 0, by ring, by ring, by ring⟩
  · obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = -mf A.1 B.1 := ⟨_, rfl⟩
    have hc : 1 < c := by
      rw [hcdef]
      exact lt_of_le_of_ne (one_le_neg_mf A B) (fun h => hAB (eq_of_mf A B (by linarith)))
    obtain ⟨v, hvt, hvx, hvy⟩ : ∃ v : P3, v.t = c * B.1.t - A.1.t ∧
        v.x = c * B.1.x - A.1.x ∧ v.y = c * B.1.y - A.1.y := ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩
    have hA := A.2.1
    have hB := B.2.1
    have hc' := hcdef
    simp only [mf] at hA hB hc'
    have hv : mf B.1 v = 0 := by
      simp only [mf]; rw [hvt, hvx, hvy]
      linear_combination c * hB - hc'
    have hvv : mf v v = c^2 - 1 := by
      simp only [mf]; rw [hvt, hvx, hvy]
      linear_combination c^2 * hB + hA - 2 * c * hc'
    have hq : 0 < mf v v := by rw [hvv]; nlinarith
    obtain ⟨β, hβ0, E, het, hex, hey, hBE⟩ := hyper_ray B v hv hq K hK
    refine ⟨E, ?_, hCong E hBE⟩
    have hD : 0 < K + β * c := by nlinarith [mul_nonneg hβ0 (by linarith : (0:ℝ) ≤ c)]
    have hDi : (K + β * c) * (K + β * c)⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ B.1.t = s * A.1.t + u * E.1.t ∧
      B.1.x = s * A.1.x + u * E.1.x ∧ B.1.y = s * A.1.y + u * E.1.y
    refine ⟨β * (K + β * c)⁻¹, (K + β * c)⁻¹, mul_nonneg hβ0 (inv_nonneg.mpr hD.le),
      inv_nonneg.mpr hD.le, ?_, ?_, ?_⟩
    · linear_combination (-B.1.t) * hDi - (K + β * c)⁻¹ * het - (K + β * c)⁻¹ * β * hvt
    · linear_combination (-B.1.x) * hDi - (K + β * c)⁻¹ * hex - (K + β * c)⁻¹ * β * hvx
    · linear_combination (-B.1.y) * hDi - (K + β * c)⁻¹ * hey - (K + β * c)⁻¹ * β * hvy

/-! ### A5 in the hyperboloid

If B = s·A + u·C, then ⟨D, B⟩ = s⟨D, A⟩ + u⟨D, C⟩ for every D (linearity). The lengths AB and
BC fix s and u: with α = cosh AB, β = cosh BC, γ = cosh AC,
α = s + uγ, β = sγ + u, s² + 2suγ + u² = 1, hence α² − 1 = u²(γ² − 1), β² − 1 = s²(γ² − 1),
sα + uβ = 1 — enough to pin s and u down (A ≠ B gives α > 1). -/

theorem hyp_seg (A B C : HPt) (s u : ℝ) (ht : B.1.t = s * A.1.t + u * C.1.t)
    (hx : B.1.x = s * A.1.x + u * C.1.x) (hy : B.1.y = s * A.1.y + u * C.1.y) :
    -mf A.1 B.1 = s + u * (-mf A.1 C.1) ∧ -mf B.1 C.1 = s * (-mf A.1 C.1) + u ∧
    s^2 + 2 * s * u * (-mf A.1 C.1) + u^2 = 1 ∧
    ∀ D : P3, mf B.1 D = s * mf A.1 D + u * mf C.1 D := by
  have hA := A.2.1
  have hB := B.2.1
  have hC := C.2.1
  simp only [mf] at hA hB hC ⊢
  refine ⟨?_, ?_, ?_, fun D => ?_⟩
  · linear_combination A.1.t * ht - A.1.x * hx - A.1.y * hy - s * hA
  · linear_combination C.1.t * ht - C.1.x * hx - C.1.y * hy - u * hC
  · linear_combination (-A.1.t*s - B.1.t - C.1.t*u) * ht + (A.1.x*s + B.1.x + C.1.x*u) * hx
      + (A.1.y*s + B.1.y + C.1.y*u) * hy + s^2 * hA + u^2 * hC - hB
  · linear_combination (-D.t) * ht + D.x * hx + D.y * hy

/-- The coefficients of a point on a segment are fixed by the two partial lengths. -/
theorem seg_unique (α β γ γ' s u s' u' : ℝ) (hα : 1 < α) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hs' : 0 ≤ s') (hu' : 0 ≤ u')
    (h1 : α = s + u * γ) (h2 : β = s * γ + u) (h3 : s^2 + 2 * s * u * γ + u^2 = 1)
    (h1' : α = s' + u' * γ') (h2' : β = s' * γ' + u') (h3' : s'^2 + 2 * s' * u' * γ' + u'^2 = 1) :
    s = s' ∧ u = u' ∧ 0 < u := by
  have hX : α^2 - 1 = u^2 * (γ^2 - 1) := by linear_combination (α + s + u * γ) * h1 + h3
  have hY : β^2 - 1 = s^2 * (γ^2 - 1) := by linear_combination (β + s * γ + u) * h2 + h3
  have hX' : α^2 - 1 = u'^2 * (γ'^2 - 1) := by linear_combination (α + s' + u' * γ') * h1' + h3'
  have hY' : β^2 - 1 = s'^2 * (γ'^2 - 1) := by linear_combination (β + s' * γ' + u') * h2' + h3'
  have hXp : 0 < α^2 - 1 := by nlinarith
  have hG : γ^2 - 1 ≠ 0 := by intro h; rw [h, mul_zero] at hX; linarith
  have hG' : γ'^2 - 1 ≠ 0 := by intro h; rw [h, mul_zero] at hX'; linarith
  have key : (s * u')^2 * ((γ^2 - 1) * (γ'^2 - 1)) = (s' * u)^2 * ((γ^2 - 1) * (γ'^2 - 1)) := by
    linear_combination (-(u'^2 * (γ'^2 - 1))) * hY - (β^2 - 1) * hX' + (u^2 * (γ^2 - 1)) * hY'
      + (β^2 - 1) * hX
  have hk : s * u' = s' * u :=
    nn_eq_of_sq_eq (mul_nonneg hs hu') (mul_nonneg hs' hu)
      (mul_right_cancel₀ (mul_ne_zero hG hG') key)
  have hsum : s * α + u * β = 1 := by linear_combination s * h1 + u * h2 + h3
  have hsum' : s' * α + u' * β = 1 := by linear_combination s' * h1' + u' * h2' + h3'
  have huu : u = u' := by linear_combination u' * hsum - u * hsum' - α * hk
  have hupos : 0 < u := by
    rcases hu.lt_or_eq with h | h
    · exact h
    · have : u^2 * (γ^2 - 1) = 0 := by rw [← h]; ring
      linarith
  have hss : s = s' := mul_right_cancel₀ hupos.ne' (by linear_combination hk + s * huu)
  exact ⟨hss, huu, hupos⟩

theorem hyper_a5 : hyper.A5 := by
  intro A B C D A' B' C' D' hAB hBet hBet' e1 e2 e3 e4
  have e1 : mf A.1 B.1 = mf A'.1 B'.1 := e1
  have e2 : mf B.1 C.1 = mf B'.1 C'.1 := e2
  have e3 : mf A.1 D.1 = mf A'.1 D'.1 := e3
  have e4 : mf B.1 D.1 = mf B'.1 D'.1 := e4
  show mf C.1 D.1 = mf C'.1 D'.1
  obtain ⟨s, u, hs, hu, ht, hx, hy⟩ := hBet
  obtain ⟨s', u', hs', hu', ht', hx', hy'⟩ := hBet'
  obtain ⟨h1, h2, h3, h4⟩ := hyp_seg A B C s u ht hx hy
  obtain ⟨h1', h2', h3', h4'⟩ := hyp_seg A' B' C' s' u' ht' hx' hy'
  rw [← e1] at h1'
  rw [← e2] at h2'
  have hα : 1 < -mf A.1 B.1 :=
    lt_of_le_of_ne (one_le_neg_mf A B) (fun h => hAB (eq_of_mf A B (by linarith)))
  obtain ⟨hss, huu, hupos⟩ :=
    seg_unique _ _ _ _ s u s' u' hα hs hu hs' hu' h1 h2 h3 h1' h2' h3'
  have k := h4 D.1
  have k' := h4' D'.1
  rw [← hss, ← huu] at k'
  apply mul_left_cancel₀ hupos.ne'
  linear_combination e4 - s * e3 - k + k'

/-! ### A9 in the hyperboloid (upper dimension)

⟨P, X⟩ = ⟨P, Y⟩ is linear in P: A, B, C lie in one plane through the origin, so det(A, B, C) = 0.
If A ≠ C, then w = A × C ≠ 0 (its Minkowski square is ⟨A, C⟩² − 1 > 0), and
|w|² B = S·A + U·C with S = (B × C)·w, U = (A × B)·w. Write B = sA + uC. If s, u ≥ 0, B is
between A and C; if s < 0 then u > 0 (B is on the upper sheet) and C is between B and A; if
u < 0 then s > 0 and A is between C and B. -/

theorem hyper_a9 : hyper.A9 := by
  intro A B C X Y hXY hA hB hC
  have hA : mf A.1 X.1 = mf A.1 Y.1 := hA
  have hB : mf B.1 X.1 = mf B.1 Y.1 := hB
  have hC : mf C.1 X.1 = mf C.1 Y.1 := hC
  by_cases hAC : A = C
  · rw [hAC]; right; left
    show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ C.1.t = s * B.1.t + u * C.1.t ∧
      C.1.x = s * B.1.x + u * C.1.x ∧ C.1.y = s * B.1.y + u * C.1.y
    exact ⟨0, 1, le_refl 0, zero_le_one, by ring, by ring, by ring⟩
  have hγ : 1 < -mf A.1 C.1 :=
    lt_of_le_of_ne (one_le_neg_mf A C) (fun h => hAC (eq_of_mf A C (by linarith)))
  have hAA := A.2.1
  have hCC := C.2.1
  have hAt := A.2.2
  have hBt := B.2.2
  have hCt := C.2.2
  simp only [mf] at hA hB hC hγ hAA hCC
  -- the three points are linearly dependent
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = A.1.t*B.1.x*C.1.y - A.1.t*B.1.y*C.1.x - A.1.x*B.1.t*C.1.y
      + A.1.x*B.1.y*C.1.t + A.1.y*B.1.t*C.1.x - A.1.y*B.1.x*C.1.t := ⟨_, rfl⟩
  have hD0 : D = 0 := by
    by_contra hD
    have e0 : D * (-(X.1.t - Y.1.t)) = 0 := by
      linear_combination (B.1.x*C.1.y - B.1.y*C.1.x) * hA + (-A.1.x*C.1.y + A.1.y*C.1.x) * hB
        + (A.1.x*B.1.y - A.1.y*B.1.x) * hC + (-X.1.t + Y.1.t) * hDdef
    have e1 : D * (X.1.x - Y.1.x) = 0 := by
      linear_combination (-B.1.t*C.1.y + B.1.y*C.1.t) * hA + (A.1.t*C.1.y - A.1.y*C.1.t) * hB
        + (-A.1.t*B.1.y + A.1.y*B.1.t) * hC + (X.1.x - Y.1.x) * hDdef
    have e2 : D * (X.1.y - Y.1.y) = 0 := by
      linear_combination (B.1.t*C.1.x - B.1.x*C.1.t) * hA + (-A.1.t*C.1.x + A.1.x*C.1.t) * hB
        + (A.1.t*B.1.x - A.1.x*B.1.t) * hC + (X.1.y - Y.1.y) * hDdef
    have f0 := (mul_eq_zero.mp e0).resolve_left hD
    have f1 := (mul_eq_zero.mp e1).resolve_left hD
    have f2 := (mul_eq_zero.mp e2).resolve_left hD
    exact hXY (Subtype.ext (P3.ext (by linarith) (by linarith) (by linarith)))
  -- w = A × C is nonzero
  obtain ⟨w0, w1, w2, hw0, hw1, hw2⟩ : ∃ w0 w1 w2 : ℝ, w0 = A.1.x*C.1.y - A.1.y*C.1.x ∧
      w1 = -(A.1.t*C.1.y) + A.1.y*C.1.t ∧ w2 = A.1.t*C.1.x - A.1.x*C.1.t :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hww : -w0^2 + w1^2 + w2^2 = (-(A.1.t*C.1.t) + A.1.x*C.1.x + A.1.y*C.1.y)^2 - 1 := by
    linear_combination -(w0 + (A.1.x*C.1.y - A.1.y*C.1.x)) * hw0
      + (w1 + (-(A.1.t*C.1.y) + A.1.y*C.1.t)) * hw1 + (w2 + (A.1.t*C.1.x - A.1.x*C.1.t)) * hw2
      - (-(C.1.t*C.1.t) + C.1.x*C.1.x + C.1.y*C.1.y) * hAA + hCC
  have hpos : 0 < (-(A.1.t*C.1.t) + A.1.x*C.1.x + A.1.y*C.1.y)^2 - 1 := by nlinarith
  have hW : 0 < w0^2 + w1^2 + w2^2 := by
    nlinarith [sq_nonneg w0, sq_nonneg w1, sq_nonneg w2]
  -- B in the span of A and C
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (B.1.x*C.1.y - B.1.y*C.1.x) * w0
      + (-(B.1.t*C.1.y) + B.1.y*C.1.t) * w1 + (B.1.t*C.1.x - B.1.x*C.1.t) * w2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (A.1.x*B.1.y - A.1.y*B.1.x) * w0
      + (-(A.1.t*B.1.y) + A.1.y*B.1.t) * w1 + (A.1.t*B.1.x - A.1.x*B.1.t) * w2 := ⟨_, rfl⟩
  have r0 : (w0^2 + w1^2 + w2^2) * B.1.t = S * A.1.t + U * C.1.t := by
    linear_combination (-A.1.t) * hS + (-C.1.t) * hU
      + (-A.1.t*B.1.x*C.1.y + A.1.t*B.1.y*C.1.x + A.1.x*B.1.t*C.1.y - A.1.x*B.1.y*C.1.t
        - A.1.y*B.1.t*C.1.x + A.1.y*B.1.x*C.1.t + B.1.t*w0) * hw0
      + (B.1.t*w1) * hw1 + (B.1.t*w2) * hw2
      + (-A.1.x*C.1.y + A.1.y*C.1.x) * hD0 - (-A.1.x*C.1.y + A.1.y*C.1.x) * hDdef
  have r1 : (w0^2 + w1^2 + w2^2) * B.1.x = S * A.1.x + U * C.1.x := by
    linear_combination (-A.1.x) * hS + (-C.1.x) * hU + (B.1.x*w0) * hw0
      + (-A.1.t*B.1.x*C.1.y + A.1.t*B.1.y*C.1.x + A.1.x*B.1.t*C.1.y - A.1.x*B.1.y*C.1.t
        - A.1.y*B.1.t*C.1.x + A.1.y*B.1.x*C.1.t + B.1.x*w1) * hw1
      + (B.1.x*w2) * hw2
      + (A.1.t*C.1.y - A.1.y*C.1.t) * hD0 - (A.1.t*C.1.y - A.1.y*C.1.t) * hDdef
  have r2 : (w0^2 + w1^2 + w2^2) * B.1.y = S * A.1.y + U * C.1.y := by
    linear_combination (-A.1.y) * hS + (-C.1.y) * hU + (B.1.y*w0) * hw0 + (B.1.y*w1) * hw1
      + (-A.1.t*B.1.x*C.1.y + A.1.t*B.1.y*C.1.x + A.1.x*B.1.t*C.1.y - A.1.x*B.1.y*C.1.t
        - A.1.y*B.1.t*C.1.x + A.1.y*B.1.x*C.1.t + B.1.y*w2) * hw2
      + (-A.1.t*C.1.x + A.1.x*C.1.t) * hD0 - (-A.1.t*C.1.x + A.1.x*C.1.t) * hDdef
  have hWi : (w0^2 + w1^2 + w2^2) * (w0^2 + w1^2 + w2^2)⁻¹ = 1 := mul_inv_cancel₀ hW.ne'
  obtain ⟨s, u, bt, bx, bY⟩ : ∃ s u : ℝ, B.1.t = s * A.1.t + u * C.1.t ∧
      B.1.x = s * A.1.x + u * C.1.x ∧ B.1.y = s * A.1.y + u * C.1.y :=
    ⟨S * (w0^2 + w1^2 + w2^2)⁻¹, U * (w0^2 + w1^2 + w2^2)⁻¹,
      by linear_combination (-B.1.t) * hWi + (w0^2 + w1^2 + w2^2)⁻¹ * r0,
      by linear_combination (-B.1.x) * hWi + (w0^2 + w1^2 + w2^2)⁻¹ * r1,
      by linear_combination (-B.1.y) * hWi + (w0^2 + w1^2 + w2^2)⁻¹ * r2⟩
  -- the sign cases
  by_cases hs : 0 ≤ s
  · by_cases hu : 0 ≤ u
    · left
      show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ B.1.t = s * A.1.t + u * C.1.t ∧
        B.1.x = s * A.1.x + u * C.1.x ∧ B.1.y = s * A.1.y + u * C.1.y
      exact ⟨s, u, hs, hu, bt, bx, bY⟩
    · push Not at hu
      have hs' : 0 < s := by
        by_contra h
        push Not at h
        have hs0 : s = 0 := le_antisymm h hs
        have := mul_neg_of_neg_of_pos hu hCt
        rw [hs0] at bt
        linarith
      have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs'.ne'
      right; right
      show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ A.1.t = s * C.1.t + u * B.1.t ∧
        A.1.x = s * C.1.x + u * B.1.x ∧ A.1.y = s * C.1.y + u * B.1.y
      refine ⟨-u * s⁻¹, s⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hs'.le),
        inv_nonneg.mpr hs'.le, ?_, ?_, ?_⟩
      · linear_combination (-A.1.t) * hsi - s⁻¹ * bt
      · linear_combination (-A.1.x) * hsi - s⁻¹ * bx
      · linear_combination (-A.1.y) * hsi - s⁻¹ * bY
  · push Not at hs
    have hu' : 0 < u := by
      by_contra h
      push Not at h
      have h1 := mul_neg_of_neg_of_pos hs hAt
      have h2 := mul_le_mul_of_nonneg_right h hCt.le
      linarith
    have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu'.ne'
    right; left
    show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ C.1.t = s * B.1.t + u * A.1.t ∧
      C.1.x = s * B.1.x + u * A.1.x ∧ C.1.y = s * B.1.y + u * A.1.y
    refine ⟨u⁻¹, -s * u⁻¹, inv_nonneg.mpr hu'.le,
      mul_nonneg (by linarith) (inv_nonneg.mpr hu'.le), ?_, ?_, ?_⟩
    · linear_combination (-C.1.t) * hui - u⁻¹ * bt
    · linear_combination (-C.1.x) * hui - u⁻¹ * bx
    · linear_combination (-C.1.y) * hui - u⁻¹ * bY

/-! ### A7 in the hyperboloid (inner Pasch)

X = s₁A + u₁C, Y = s₂B + u₂C. Eliminating C: u₂X + u₁s₂B = u₁Y + u₂s₁A =: V, a non-negative
combination on both sides. If u₂ > 0, V is future timelike, and Z = V / √(−⟨V, V⟩) is on XB
and on YA. If u₂ = 0, Y is a multiple of B and Z = Y will do. -/

/-- A positive combination aP + bQ (a > 0, b ≥ 0) of two points, rescaled onto the sheet. -/
theorem hyper_normalize (P Q : HPt) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ k : ℝ, 0 < k ∧ ∃ Z : HPt, Z.1.t = k * (a * P.1.t + b * Q.1.t) ∧
      Z.1.x = k * (a * P.1.x + b * Q.1.x) ∧ Z.1.y = k * (a * P.1.y + b * Q.1.y) := by
  have hPQ := one_le_neg_mf P Q
  have hab := mul_le_mul_of_nonneg_left hPQ (mul_nonneg ha.le hb)
  have hN : 0 < a^2 - 2 * a * b * mf P.1 Q.1 + b^2 := by nlinarith [sq_nonneg b, mul_pos ha ha]
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r^2 = a^2 - 2 * a * b * mf P.1 Q.1 + b^2 :=
    ⟨√(a^2 - 2 * a * b * mf P.1 Q.1 + b^2), Real.sqrt_pos.mpr hN, Real.sq_sqrt hN.le⟩
  have hkr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  obtain ⟨V, hVt, hVx, hVy⟩ : ∃ V : P3, V.t = r⁻¹ * (a * P.1.t + b * Q.1.t) ∧
      V.x = r⁻¹ * (a * P.1.x + b * Q.1.x) ∧ V.y = r⁻¹ * (a * P.1.y + b * Q.1.y) :=
    ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩
  have hP := P.2.1
  have hQ := Q.2.1
  have hr' := hr
  simp only [mf] at hP hQ hr'
  have hVV : mf V V = -1 := by
    simp only [mf]
    linear_combination (-P.1.t * a * r⁻¹ - Q.1.t * b * r⁻¹ - V.t) * hVt
      + (P.1.x * a * r⁻¹ + Q.1.x * b * r⁻¹ + V.x) * hVx
      + (P.1.y * a * r⁻¹ + Q.1.y * b * r⁻¹ + V.y) * hVy
      + (r⁻¹)^2 * a^2 * hP + (r⁻¹)^2 * b^2 * hQ + (r⁻¹)^2 * hr' - (r⁻¹ * r + 1) * hkr
  have hVt0 : 0 < V.t := by
    rw [hVt]
    exact mul_pos (inv_pos.mpr hr0) (by linarith [mul_pos ha P.2.2, mul_nonneg hb Q.2.2.le])
  exact ⟨r⁻¹, inv_pos.mpr hr0, ⟨V, hVV, hVt0⟩, hVt, hVx, hVy⟩

theorem hyper_a7 : hyper.A7 := by
  intro A B C X Y hX hY
  obtain ⟨s1, u1, hs1, hu1, xt, xx, xy⟩ := hX
  obtain ⟨s2, u2, hs2, hu2, yt, yx, yy⟩ := hY
  rcases hu2.lt_or_eq with hu2' | hu2'
  · obtain ⟨k, hk, Z, zt, zx, zy⟩ := hyper_normalize X B u2 (u1 * s2) hu2' (mul_nonneg hu1 hs2)
    refine ⟨Z, ?_, ?_⟩
    · show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ Z.1.t = s * X.1.t + u * B.1.t ∧
        Z.1.x = s * X.1.x + u * B.1.x ∧ Z.1.y = s * X.1.y + u * B.1.y
      exact ⟨k * u2, k * (u1 * s2), mul_nonneg hk.le hu2, mul_nonneg hk.le (mul_nonneg hu1 hs2),
        by linear_combination zt, by linear_combination zx, by linear_combination zy⟩
    · show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ Z.1.t = s * Y.1.t + u * A.1.t ∧
        Z.1.x = s * Y.1.x + u * A.1.x ∧ Z.1.y = s * Y.1.y + u * A.1.y
      exact ⟨k * u1, k * (u2 * s1), mul_nonneg hk.le hu1, mul_nonneg hk.le (mul_nonneg hu2 hs1),
        by linear_combination zt + k * u2 * xt - k * u1 * yt,
        by linear_combination zx + k * u2 * xx - k * u1 * yx,
        by linear_combination zy + k * u2 * xy - k * u1 * yy⟩
  · refine ⟨Y, ?_, ?_⟩
    · show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ Y.1.t = s * X.1.t + u * B.1.t ∧
        Y.1.x = s * X.1.x + u * B.1.x ∧ Y.1.y = s * X.1.y + u * B.1.y
      exact ⟨0, s2, le_refl 0, hs2, by linear_combination yt - C.1.t * hu2',
        by linear_combination yx - C.1.x * hu2', by linear_combination yy - C.1.y * hu2'⟩
    · show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ Y.1.t = s * Y.1.t + u * A.1.t ∧
        Y.1.x = s * Y.1.x + u * A.1.x ∧ Y.1.y = s * Y.1.y + u * A.1.y
      exact ⟨1, 0, zero_le_one, le_refl 0, by ring, by ring, by ring⟩

/-! ### ¬A10 in the hyperboloid: Euclid's axiom fails

A right angle at A = (1, 0, 0) with arms along the x- and y-axes. D = (19/17, 6/17, 6/17) lies
between B = (17/15, 8/15, 0) and C = (25/7, 0, 24/7), and between A and T = (3, 2, 2). But no
segment XY with X on the x-arm and Y on the y-arm passes through T: such X, Y have y = 0,
x ≤ t and x = 0, y ≤ t respectively, so every point of XY has x + y ≤ t, while T has
2 + 2 > 3. (In the Klein picture T lies beyond the line joining the two ends at infinity of
the arms — Bolyai's figure of the angle whose arms are both parallel to one line.) -/

noncomputable def pa : HPt := ⟨⟨1, 0, 0⟩, by norm_num [mf], by norm_num⟩
noncomputable def pb : HPt := ⟨⟨17/15, 8/15, 0⟩, by norm_num [mf], by norm_num⟩
noncomputable def pc : HPt := ⟨⟨25/7, 0, 24/7⟩, by norm_num [mf], by norm_num⟩
noncomputable def pd : HPt := ⟨⟨19/17, 6/17, 6/17⟩, by norm_num [mf], by norm_num⟩
noncomputable def pt : HPt := ⟨⟨3, 2, 2⟩, by norm_num [mf], by norm_num⟩

theorem hyper_not_a10 : ¬ hyper.A10 := by
  intro h
  have hADT : hyper.Bet pa pd pt := by
    simp only [hyper]
    refine ⟨10/17, 3/17, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pa, pd, pt]
  have hBDC : hyper.Bet pb pd pc := by
    simp only [hyper]
    refine ⟨45/68, 7/68, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [pb, pd, pc]
  have hAD : pa ≠ pd := by
    intro e
    have := congrArg (fun p : HPt => p.1.t) e
    norm_num [pa, pd] at this
  obtain ⟨X, Y, hX, hY, hXTY⟩ := h pa pb pc pd pt hADT hBDC hAD
  obtain ⟨s1, u1, hs1, hu1, -, b_x, b_y⟩ := hX
  obtain ⟨s2, u2, hs2, hu2, -, c_x, c_y⟩ := hY
  obtain ⟨s3, u3, hs3, hu3, t_t, t_x, t_y⟩ := hXTY
  simp only [pa, pb, pc, pt] at b_x b_y c_x c_y t_t t_x t_y
  -- X is on the x-arm, Y on the y-arm
  have hu1p : 0 < u1 := by
    rcases hu1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at b_x; linarith
  have hu2p : 0 < u2 := by
    rcases hu2.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at c_y; linarith
  have hXy : X.1.y = 0 := by
    have : u1 * X.1.y = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hu1p.ne'
  have hYx : Y.1.x = 0 := by
    have : u2 * Y.1.x = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hu2p.ne'
  have hXs := X.2.1
  have hYs := Y.2.1
  have hXt := X.2.2
  have hYt := Y.2.2
  simp only [mf] at hXs hYs
  rw [hXy] at hXs
  rw [hYx] at hYs
  have hXle : X.1.x ≤ X.1.t := by nlinarith
  have hYle : Y.1.y ≤ Y.1.t := by nlinarith
  rw [hXy] at t_y
  rw [hYx] at t_x
  have k1 := mul_le_mul_of_nonneg_left hXle hs3
  have k2 := mul_le_mul_of_nonneg_left hYle hu3
  linarith

/-! ### A11 in the hyperboloid, via the Klein projection

P ↦ (x/t, y/t) maps the sheet onto the open unit disk and hyperbolic betweenness (B a
non-negative combination of A and C) exactly onto segment betweenness. Continuity in ℝ² then
gives a point B′ between all x′ and y′; B′ lies in the disk (the disk is convex), so it is the
image of a point B of the sheet, which is between all x and y. -/

/-- The Klein (projective) model: central projection of the sheet to the plane t = 1. -/
noncomputable def klein (P : HPt) : E2 := ⟨P.1.x * P.1.t⁻¹, P.1.y * P.1.t⁻¹⟩

theorem klein_bet {a b c : HPt} (h : hyper.Bet a b c) :
    euclid.Bet (klein a) (klein b) (klein c) := by
  obtain ⟨s, u, hs, hu, ht, hx, hy⟩ := h
  have hai : a.1.t * a.1.t⁻¹ = 1 := mul_inv_cancel₀ a.2.2.ne'
  have hbi : b.1.t * b.1.t⁻¹ = 1 := mul_inv_cancel₀ b.2.2.ne'
  have hci : c.1.t * c.1.t⁻¹ = 1 := mul_inv_cancel₀ c.2.2.ne'
  have hsa : 0 ≤ s * a.1.t := mul_nonneg hs a.2.2.le
  have hτ0 : 0 ≤ u * c.1.t * b.1.t⁻¹ :=
    mul_nonneg (mul_nonneg hu c.2.2.le) (inv_nonneg.mpr b.2.2.le)
  have hτb : u * c.1.t * b.1.t⁻¹ * b.1.t = u * c.1.t := by
    linear_combination (u * c.1.t) * hbi
  have hτ1 : u * c.1.t * b.1.t⁻¹ ≤ 1 :=
    le_of_mul_le_mul_right (by rw [hτb, one_mul]; linarith) b.2.2
  simp only [euclid, klein]
  refine ⟨u * c.1.t * b.1.t⁻¹, hτ0, hτ1, ?_, ?_⟩
  · linear_combination b.1.t⁻¹ * hx - b.1.t⁻¹ * c.1.x * u * hci + a.1.x * a.1.t⁻¹ * hbi
      - a.1.x * b.1.t⁻¹ * a.1.t⁻¹ * ht - a.1.x * b.1.t⁻¹ * s * hai
  · linear_combination b.1.t⁻¹ * hy - b.1.t⁻¹ * c.1.y * u * hci + a.1.y * a.1.t⁻¹ * hbi
      - a.1.y * b.1.t⁻¹ * a.1.t⁻¹ * ht - a.1.y * b.1.t⁻¹ * s * hai

theorem klein_bet_inv {a b c : HPt} (h : euclid.Bet (klein a) (klein b) (klein c)) :
    hyper.Bet a b c := by
  simp only [euclid, klein] at h
  obtain ⟨τ, h0, h1, hx, hy⟩ := h
  have hai : a.1.t * a.1.t⁻¹ = 1 := mul_inv_cancel₀ a.2.2.ne'
  have hbi : b.1.t * b.1.t⁻¹ = 1 := mul_inv_cancel₀ b.2.2.ne'
  have hci : c.1.t * c.1.t⁻¹ = 1 := mul_inv_cancel₀ c.2.2.ne'
  show ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ b.1.t = s * a.1.t + u * c.1.t ∧
    b.1.x = s * a.1.x + u * c.1.x ∧ b.1.y = s * a.1.y + u * c.1.y
  refine ⟨b.1.t * (1 - τ) * a.1.t⁻¹, b.1.t * τ * c.1.t⁻¹,
    mul_nonneg (mul_nonneg b.2.2.le (by linarith)) (inv_nonneg.mpr a.2.2.le),
    mul_nonneg (mul_nonneg b.2.2.le h0) (inv_nonneg.mpr c.2.2.le), ?_, ?_, ?_⟩
  · linear_combination -(b.1.t * (1 - τ)) * hai - (b.1.t * τ) * hci
  · linear_combination -b.1.x * hbi + b.1.t * hx
  · linear_combination -b.1.y * hbi + b.1.t * hy

/-- The Klein image lies in the open unit disk. -/
theorem klein_disk (P : HPt) : (klein P).x^2 + (klein P).y^2 < 1 := by
  simp only [klein]
  have hs := P.2.1
  simp only [mf] at hs
  have hti : P.1.t * P.1.t⁻¹ = 1 := mul_inv_cancel₀ P.2.2.ne'
  have hpos : 0 < (P.1.t⁻¹)^2 := pow_pos (inv_pos.mpr P.2.2) 2
  have e : (P.1.x * P.1.t⁻¹)^2 + (P.1.y * P.1.t⁻¹)^2 = 1 - (P.1.t⁻¹)^2 := by
    linear_combination (P.1.t⁻¹)^2 * hs + (P.1.t * P.1.t⁻¹ + 1) * hti
  linarith

/-- Every point of the open unit disk is the Klein image of a point of the sheet. -/
theorem klein_surj (p : E2) (h : p.x^2 + p.y^2 < 1) : ∃ P : HPt, klein P = p := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r^2 = 1 - p.x^2 - p.y^2 :=
    ⟨√(1 - p.x^2 - p.y^2), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hsheet : mf ⟨r⁻¹, p.x * r⁻¹, p.y * r⁻¹⟩ ⟨r⁻¹, p.x * r⁻¹, p.y * r⁻¹⟩ = -1 := by
    simp only [mf]
    linear_combination (r⁻¹)^2 * hr - (r * r⁻¹ + 1) * hri
  refine ⟨⟨⟨r⁻¹, p.x * r⁻¹, p.y * r⁻¹⟩, hsheet, inv_pos.mpr hr0⟩, ?_⟩
  apply E2.ext
  · simp only [klein, inv_inv]; linear_combination p.x * hri
  · simp only [klein, inv_inv]; linear_combination p.y * hri

/-- The open unit disk is convex. -/
theorem disk_bet (p q r : E2) (hp : p.x^2 + p.y^2 < 1) (hr : r.x^2 + r.y^2 < 1)
    (h : euclid.Bet p q r) : q.x^2 + q.y^2 < 1 := by
  obtain ⟨τ, h0, h1, hx, hy⟩ := h
  have e : q.x^2 + q.y^2 = (1 - τ) * (p.x^2 + p.y^2) + τ * (r.x^2 + r.y^2)
      - τ * (1 - τ) * ((r.x - p.x)^2 + (r.y - p.y)^2) := by rw [hx, hy]; ring
  have k1 : (1 - τ) * (p.x^2 + p.y^2) ≤ (1 - τ) * 1 :=
    mul_le_mul_of_nonneg_left hp.le (by linarith)
  have k3 : 0 ≤ τ * (1 - τ) * ((r.x - p.x)^2 + (r.y - p.y)^2) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (by positivity)
  rcases h0.lt_or_eq with hτ | hτ
  · have k2 : τ * (r.x^2 + r.y^2) < τ * 1 := mul_lt_mul_of_pos_left hr hτ
    linarith
  · rw [← hτ] at e; linarith

theorem hyper_a11 : hyper.A11 := by
  intro X Y hXY
  obtain ⟨A, hA⟩ := hXY
  by_cases hX : X.Nonempty
  swap
  · exact ⟨A, fun x hx => absurd ⟨x, hx⟩ hX⟩
  by_cases hY : Y.Nonempty
  swap
  · exact ⟨A, fun x _ y hy => absurd ⟨y, hy⟩ hY⟩
  have hA' : ∀ x' ∈ klein '' X, ∀ y' ∈ klein '' Y, euclid.Bet (klein A) x' y' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact klein_bet (hA x hx y hy)
  obtain ⟨B', hB'⟩ := euclid_a11 (klein '' X) (klein '' Y) ⟨klein A, hA'⟩
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨y0, hy0⟩ := hY
  have hBd : B'.x^2 + B'.y^2 < 1 :=
    disk_bet _ _ _ (klein_disk x0) (klein_disk y0)
      (hB' _ (Set.mem_image_of_mem klein hx0) _ (Set.mem_image_of_mem klein hy0))
  obtain ⟨B, hB⟩ := klein_surj B' hBd
  refine ⟨B, fun x hx y hy => klein_bet_inv ?_⟩
  rw [hB]
  exact hB' _ (Set.mem_image_of_mem klein hx) _ (Set.mem_image_of_mem klein hy)


/-! ## Model 3: Euclidean space ℝ³ — the space axioms are consistent

The plane axioms A1–A8, A11 hold in ℝ³ as in ℝ² (the proofs below repeat those of `euclid`
with a third coordinate), and so do the two dimension-3 axioms `Normal3` and `Upper3`. -/

/-- A point of ℝ³. -/
@[ext] structure E3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Euclidean space as a Tarski geometry. -/
def euclid3 : Tarski E3 where
  Bet a b c := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b.x = a.x + t * (c.x - a.x) ∧
    b.y = a.y + t * (c.y - a.y) ∧ b.z = a.z + t * (c.z - a.z)
  Cong a b c d := (a.x - b.x)^2 + (a.y - b.y)^2 + (a.z - b.z)^2 =
    (c.x - d.x)^2 + (c.y - d.y)^2 + (c.z - d.z)^2

/-- Squared distance in ℝ³. -/
def d3 (a b : E3) : ℝ := (a.x - b.x)^2 + (a.y - b.y)^2 + (a.z - b.z)^2

theorem d3_pos (A B : E3) (h : A ≠ B) : 0 < d3 A B := by
  simp only [d3]
  by_contra h'
  push Not at h'
  have hx : (A.x - B.x)^2 = 0 := by
    nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y), sq_nonneg (A.z - B.z)]
  have hy : (A.y - B.y)^2 = 0 := by
    nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y), sq_nonneg (A.z - B.z)]
  have hz : (A.z - B.z)^2 = 0 := by
    nlinarith [sq_nonneg (A.x - B.x), sq_nonneg (A.y - B.y), sq_nonneg (A.z - B.z)]
  have hx' := (pow_eq_zero_iff two_ne_zero).mp hx
  have hy' := (pow_eq_zero_iff two_ne_zero).mp hy
  have hz' := (pow_eq_zero_iff two_ne_zero).mp hz
  exact h (by ext <;> linarith)

theorem euclid3_a1 : euclid3.A1 := by
  intro A B; simp only [euclid3]; ring

theorem euclid3_a2 : euclid3.A2 := by
  intro A B C D E F h h'; simp only [euclid3] at *; linarith

theorem euclid3_a3 : euclid3.A3 := by
  intro A B C h
  have h0 : d3 A B = 0 := by simp only [euclid3] at h; simp only [d3]; rw [h]; ring
  by_contra hAB
  have := d3_pos A B hAB
  linarith

theorem euclid3_a6 : euclid3.A6 := by
  intro A B h
  simp only [euclid3] at h
  obtain ⟨t, -, -, hx, hy, hz⟩ := h
  ext <;> linarith

theorem euclid3_a8 : euclid3.A8 := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_, ?_, ?_⟩
  · intro h; simp only [euclid3] at h; obtain ⟨t, -, -, hx, -, -⟩ := h; linarith
  · intro h; simp only [euclid3] at h; obtain ⟨t, -, -, -, hy, -⟩ := h; linarith
  · intro h; simp only [euclid3] at h; obtain ⟨t, -, -, hx, hy, -⟩ := h; linarith

/-- A4 in ℝ³: E = B + k·(B − A) with k = |CD| / |AB|. -/
theorem euclid3_a4 : euclid3.A4 := by
  intro A B C D
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r^2 = (C.x - D.x)^2 + (C.y - D.y)^2 + (C.z - D.z)^2 :=
    ⟨√((C.x - D.x)^2 + (C.y - D.y)^2 + (C.z - D.z)^2), Real.sqrt_nonneg _,
      Real.sq_sqrt (by positivity)⟩
  by_cases hAB : A = B
  · subst hAB
    refine ⟨⟨A.x + r, A.y, A.z⟩, ?_, ?_⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A.x = A.x + t * (A.x + r - A.x) ∧
        A.y = A.y + t * (A.y - A.y) ∧ A.z = A.z + t * (A.z - A.z)
      exact ⟨0, le_refl 0, zero_le_one, by ring, by ring, by ring⟩
    · show (A.x - (A.x + r))^2 + (A.y - A.y)^2 + (A.z - A.z)^2 = _
      linear_combination hr
  · have hS : 0 < (B.x - A.x)^2 + (B.y - A.y)^2 + (B.z - A.z)^2 := by
      have := d3_pos A B hAB
      simp only [d3] at this; nlinarith
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L^2 = (B.x - A.x)^2 + (B.y - A.y)^2 + (B.z - A.z)^2 :=
      ⟨√((B.x - A.x)^2 + (B.y - A.y)^2 + (B.z - A.z)^2), Real.sqrt_pos.mpr hS, Real.sq_sqrt hS.le⟩
    obtain ⟨k, hk0, hkL⟩ : ∃ k : ℝ, 0 ≤ k ∧ k * L = r :=
      ⟨r * L⁻¹, mul_nonneg hr0 (inv_nonneg.mpr hL0.le),
        by rw [mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]⟩
    obtain ⟨t, ht0, htk⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * (1 + k) = 1 :=
      ⟨(1 + k)⁻¹, inv_nonneg.mpr (by linarith),
        inv_mul_cancel₀ (by linarith : (0:ℝ) < 1 + k).ne'⟩
    have ht1 : t ≤ 1 := by nlinarith [mul_nonneg ht0 hk0]
    refine ⟨⟨B.x + k * (B.x - A.x), B.y + k * (B.y - A.y), B.z + k * (B.z - A.z)⟩, ?_, ?_⟩
    · show ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧ B.x = A.x + t' * (B.x + k * (B.x - A.x) - A.x) ∧
        B.y = A.y + t' * (B.y + k * (B.y - A.y) - A.y) ∧
        B.z = A.z + t' * (B.z + k * (B.z - A.z) - A.z)
      exact ⟨t, ht0, ht1, by linear_combination (-(B.x - A.x)) * htk,
        by linear_combination (-(B.y - A.y)) * htk, by linear_combination (-(B.z - A.z)) * htk⟩
    · show (B.x - (B.x + k * (B.x - A.x)))^2 + (B.y - (B.y + k * (B.y - A.y)))^2 +
        (B.z - (B.z + k * (B.z - A.z)))^2 = _
      linear_combination (-k^2) * hL + (k * L + r) * hkL + hr

/-- B = A + u·(C − A): the two partial lengths, and Stewart's theorem for any D. -/
theorem euc3_seg (A B C : E3) (u : ℝ) (hx : B.x = A.x + u * (C.x - A.x))
    (hy : B.y = A.y + u * (C.y - A.y)) (hz : B.z = A.z + u * (C.z - A.z)) :
    d3 A B = u^2 * d3 A C ∧ d3 B C = (1 - u)^2 * d3 A C ∧
    ∀ D : E3, d3 B D = (1 - u) * d3 A D + u * d3 C D - u * (1 - u) * d3 A C := by
  refine ⟨?_, ?_, fun D => ?_⟩ <;> simp only [d3]
  · linear_combination (-A.x*u - A.x + B.x + C.x*u) * hx + (-A.y*u - A.y + B.y + C.y*u) * hy
      + (-A.z*u - A.z + B.z + C.z*u) * hz
  · linear_combination (-A.x*u + A.x + B.x + C.x*u - 2*C.x) * hx
      + (-A.y*u + A.y + B.y + C.y*u - 2*C.y) * hy + (-A.z*u + A.z + B.z + C.z*u - 2*C.z) * hz
  · linear_combination (-A.x*u + A.x + B.x + C.x*u - 2*D.x) * hx
      + (-A.y*u + A.y + B.y + C.y*u - 2*D.y) * hy + (-A.z*u + A.z + B.z + C.z*u - 2*D.z) * hz

theorem euclid3_a5 : euclid3.A5 := by
  intro A B C D A' B' C' D' hAB hBet hBet' e1 e2 e3 e4
  have e1 : d3 A B = d3 A' B' := e1
  have e2 : d3 B C = d3 B' C' := e2
  have e3 : d3 A D = d3 A' D' := e3
  have e4 : d3 B D = d3 B' D' := e4
  show d3 C D = d3 C' D'
  obtain ⟨u, hu0, hu1, hx, hy, hz⟩ := hBet
  obtain ⟨u', hu0', hu1', hx', hy', hz'⟩ := hBet'
  obtain ⟨fa, fb, fD⟩ := euc3_seg A B C u hx hy hz
  obtain ⟨fa', fb', fD'⟩ := euc3_seg A' B' C' u' hx' hy' hz'
  rw [← e1] at fa'
  rw [← e2] at fb'
  have ha : 0 < d3 A B := d3_pos A B hAB
  have hL : d3 A C ≠ 0 := by intro h; rw [h, mul_zero] at fa; linarith
  have hL' : d3 A' C' ≠ 0 := by intro h; rw [h, mul_zero] at fa'; linarith
  have key : ((1 - u) * u')^2 * (d3 A C * d3 A' C') = ((1 - u') * u)^2 * (d3 A C * d3 A' C') := by
    linear_combination (-(u'^2 * d3 A' C')) * fb - d3 B C * fa' + (u^2 * d3 A C) * fb'
      + d3 B C * fa
  have hk : (1 - u) * u' = (1 - u') * u :=
    nn_eq_of_sq_eq (mul_nonneg (by linarith) hu0') (mul_nonneg (by linarith) hu0)
      (mul_right_cancel₀ (mul_ne_zero hL hL') key)
  have huu : u = u' := by linear_combination -hk
  rw [← huu] at fa' fD'
  have hupos : 0 < u := by
    rcases hu0.lt_or_eq with h | h
    · exact h
    · have : u^2 * d3 A C = 0 := by rw [← h]; ring
      linarith
  have hLL : d3 A C = d3 A' C' := by
    have h2 : u^2 * d3 A C = u^2 * d3 A' C' := by linear_combination -fa + fa'
    exact mul_left_cancel₀ (pow_ne_zero 2 hupos.ne') h2
  apply mul_left_cancel₀ hupos.ne'
  linear_combination -fD D + fD' D' + e4 - (1 - u) * e3 + u * (1 - u) * hLL

theorem euclid3_a7 : euclid3.A7 := by
  intro A B C X Y hX hY
  obtain ⟨p, hp0, hp1, hxx, hxy, hxz⟩ := hX
  obtain ⟨q, hq0, hq1, hyx, hyy, hyz⟩ := hY
  rcases hq0.lt_or_eq with hq | hq
  · have hσ : 0 < q + p - p * q := by nlinarith [mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1 - q)]
    have hσi : (q + p - p * q) * (q + p - p * q)⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = p * (1 - q) * (q + p - p * q)⁻¹ := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = q * (1 - p) * (q + p - p * q)⁻¹ := ⟨_, rfl⟩
    have hrr : r * (q + p - p * q) = p * (1 - q) := by
      rw [hr]; linear_combination p * (1 - q) * hσi
    have hvv : v * (q + p - p * q) = q * (1 - p) := by
      rw [hv]; linear_combination q * (1 - p) * hσi
    have hr0 : 0 ≤ r := by
      rw [hr]; exact mul_nonneg (mul_nonneg hp0 (by linarith)) (inv_nonneg.mpr hσ.le)
    have hv0 : 0 ≤ v := by
      rw [hv]; exact mul_nonneg (mul_nonneg hq0 (by linarith)) (inv_nonneg.mpr hσ.le)
    have hr1 : r ≤ 1 := le_of_mul_le_mul_right (by rw [hrr, one_mul]; nlinarith) hσ
    have hv1 : v ≤ 1 := le_of_mul_le_mul_right (by rw [hvv, one_mul]; nlinarith) hσ
    refine ⟨⟨X.x + r * (B.x - X.x), X.y + r * (B.y - X.y), X.z + r * (B.z - X.z)⟩, ?_, ?_⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X.x + r * (B.x - X.x) = X.x + t * (B.x - X.x) ∧
        X.y + r * (B.y - X.y) = X.y + t * (B.y - X.y) ∧ X.z + r * (B.z - X.z) = X.z + t * (B.z - X.z)
      exact ⟨r, hr0, hr1, rfl, rfl, rfl⟩
    show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X.x + r * (B.x - X.x) = Y.x + t * (A.x - Y.x) ∧
      X.y + r * (B.y - X.y) = Y.y + t * (A.y - Y.y) ∧ X.z + r * (B.z - X.z) = Y.z + t * (A.z - Y.z)
    refine ⟨v, hv0, hv1, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hσ.ne'
      linear_combination (B.x - X.x) * hrr - (A.x - Y.x) * hvv + q * hxx - p * hyx
    · apply mul_left_cancel₀ hσ.ne'
      linear_combination (B.y - X.y) * hrr - (A.y - Y.y) * hvv + q * hxy - p * hyy
    · apply mul_left_cancel₀ hσ.ne'
      linear_combination (B.z - X.z) * hrr - (A.z - Y.z) * hvv + q * hxz - p * hyz
  · refine ⟨Y, ?_, ?_⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y.x = X.x + t * (B.x - X.x) ∧ Y.y = X.y + t * (B.y - X.y) ∧
        Y.z = X.z + t * (B.z - X.z)
      exact ⟨1, zero_le_one, le_refl 1, by linear_combination hyx - (C.x - B.x) * hq,
        by linear_combination hyy - (C.y - B.y) * hq, by linear_combination hyz - (C.z - B.z) * hq⟩
    · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y.x = Y.x + t * (A.x - Y.x) ∧ Y.y = Y.y + t * (A.y - Y.y) ∧
        Y.z = Y.z + t * (A.z - Y.z)
      exact ⟨0, le_refl 0, zero_le_one, by ring, by ring, by ring⟩

/-- Points A + l·d on one line, in the order of their parameters, are in betweenness order. -/
theorem euc3_bet_ray (A P Q R : E3) (dx dy dz l1 l2 l3 : ℝ)
    (hP : P.x = A.x + l1 * dx ∧ P.y = A.y + l1 * dy ∧ P.z = A.z + l1 * dz)
    (hQ : Q.x = A.x + l2 * dx ∧ Q.y = A.y + l2 * dy ∧ Q.z = A.z + l2 * dz)
    (hR : R.x = A.x + l3 * dx ∧ R.y = A.y + l3 * dy ∧ R.z = A.z + l3 * dz)
    (hbtw : (l1 ≤ l2 ∧ l2 ≤ l3) ∨ (l3 ≤ l2 ∧ l2 ≤ l1)) : euclid3.Bet P Q R := by
  obtain ⟨hPx, hPy, hPz⟩ := hP
  obtain ⟨hQx, hQy, hQz⟩ := hQ
  obtain ⟨hRx, hRy, hRz⟩ := hR
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (l3 - l1) = l2 - l1 := by
    rcases eq_or_ne l1 l3 with h | h
    · refine ⟨0, le_refl 0, zero_le_one, ?_⟩
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : 0 < l3 - l1 := lt_of_le_of_ne (by linarith) (fun e => h (by linarith))
        have he : (l2 - l1) * (l3 - l1)⁻¹ * (l3 - l1) = l2 - l1 := by
          linear_combination (l2 - l1) * inv_mul_cancel₀ hd.ne'
        refine ⟨(l2 - l1) * (l3 - l1)⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hd.le), ?_, he⟩
        exact le_of_mul_le_mul_right (by rw [he, one_mul]; linarith) hd
      · have hd : 0 < l1 - l3 := lt_of_le_of_ne (by linarith) (fun e => h (by linarith))
        have he : (l1 - l2) * (l1 - l3)⁻¹ * (l1 - l3) = l1 - l2 := by
          linear_combination (l1 - l2) * inv_mul_cancel₀ hd.ne'
        refine ⟨(l1 - l2) * (l1 - l3)⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hd.le), ?_, ?_⟩
        · exact le_of_mul_le_mul_right (by rw [he, one_mul]; linarith) hd
        · linear_combination -he
  show ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧ Q.x = P.x + t' * (R.x - P.x) ∧ Q.y = P.y + t' * (R.y - P.y) ∧
    Q.z = P.z + t' * (R.z - P.z)
  refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩
  · rw [hQx, hPx, hRx]; linear_combination (-dx) * ht
  · rw [hQy, hPy, hRy]; linear_combination (-dy) * ht
  · rw [hQz, hPz, hRz]; linear_combination (-dz) * ht


theorem euclid3_a11 : euclid3.A11 := by
  intro X Y hXY
  obtain ⟨A, hA⟩ := hXY
  by_cases hX : ∃ x0 ∈ X, x0 ≠ A
  swap
  · push Not at hX
    refine ⟨A, fun x hx y _ => ?_⟩
    rw [hX x hx]
    show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A.x = A.x + t * (y.x - A.x) ∧ A.y = A.y + t * (y.y - A.y) ∧
      A.z = A.z + t * (y.z - A.z)
    exact ⟨0, le_refl 0, zero_le_one, by ring, by ring, by ring⟩
  obtain ⟨x0, hx0, hx0A⟩ := hX
  by_cases hY : Y.Nonempty
  swap
  · exact ⟨A, fun x _ y hy => absurd ⟨y, hy⟩ hY⟩
  obtain ⟨y0, hy0⟩ := hY
  obtain ⟨dx, dy, dz, hdx, hdy, hdz⟩ : ∃ dx dy dz : ℝ,
      dx = x0.x - A.x ∧ dy = x0.y - A.y ∧ dz = x0.z - A.z := ⟨_, _, _, rfl, rfl, rfl⟩
  have hm : 0 < dx^2 + dy^2 + dz^2 := by
    have h1 := d3_pos x0 A hx0A
    have e : d3 x0 A = dx^2 + dy^2 + dz^2 := by simp only [d3]; rw [hdx, hdy, hdz]
    linarith
  have hmi : (dx^2 + dy^2 + dz^2) * (dx^2 + dy^2 + dz^2)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  obtain ⟨ell, hell⟩ : ∃ f : E3 → ℝ, ∀ P, f P =
      ((P.x - A.x) * dx + (P.y - A.y) * dy + (P.z - A.z) * dz) * (dx^2 + dy^2 + dz^2)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hell_of : ∀ P : E3, ∀ l : ℝ, P.x = A.x + l * dx → P.y = A.y + l * dy →
      P.z = A.z + l * dz → ell P = l := by
    intro P l h1 h2 h3
    rw [hell P]
    linear_combination (dx * (dx^2 + dy^2 + dz^2)⁻¹) * h1 + (dy * (dx^2 + dy^2 + dz^2)⁻¹) * h2
      + (dz * (dx^2 + dy^2 + dz^2)⁻¹) * h3 + l * hmi
  have hYray : ∀ y ∈ Y, 1 ≤ ell y ∧ y.x = A.x + ell y * dx ∧ y.y = A.y + ell y * dy ∧
      y.z = A.z + ell y * dz := by
    intro y hy
    obtain ⟨t, ht0, ht1, h1, h2, h3⟩ := hA x0 hx0 y hy
    have htp : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1 h2 h3
        exact absurd (E3.ext (by linarith) (by linarith) (by linarith)) hx0A
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ htp.ne'
    have e1 : y.x = A.x + t⁻¹ * dx := by
      linear_combination -(y.x - A.x) * hti - t⁻¹ * h1 - t⁻¹ * hdx
    have e2 : y.y = A.y + t⁻¹ * dy := by
      linear_combination -(y.y - A.y) * hti - t⁻¹ * h2 - t⁻¹ * hdy
    have e3 : y.z = A.z + t⁻¹ * dz := by
      linear_combination -(y.z - A.z) * hti - t⁻¹ * h3 - t⁻¹ * hdz
    have hl := hell_of y t⁻¹ e1 e2 e3
    refine ⟨?_, by rw [hl]; exact e1, by rw [hl]; exact e2, by rw [hl]; exact e3⟩
    rw [hl]
    have := mul_le_mul_of_nonneg_right ht1 (inv_nonneg.mpr ht0)
    linarith
  have hXray : ∀ x ∈ X, ∀ y ∈ Y, ell x ≤ ell y ∧
      x.x = A.x + ell x * dx ∧ x.y = A.y + ell x * dy ∧ x.z = A.z + ell x * dz := by
    intro x hx y hy
    obtain ⟨hy1, hyx, hyy, hyz⟩ := hYray y hy
    obtain ⟨t, ht0, ht1, h1, h2, h3⟩ := hA x hx y hy
    have e1 : x.x = A.x + (t * ell y) * dx := by rw [h1, hyx]; ring
    have e2 : x.y = A.y + (t * ell y) * dy := by rw [h2, hyy]; ring
    have e3 : x.z = A.z + (t * ell y) * dz := by rw [h3, hyz]; ring
    have hl := hell_of x (t * ell y) e1 e2 e3
    refine ⟨?_, by rw [hl]; exact e1, by rw [hl]; exact e2, by rw [hl]; exact e3⟩
    rw [hl]
    have := mul_le_mul_of_nonneg_right ht1 (by linarith : (0:ℝ) ≤ ell y)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = sSup (ell '' X) := ⟨_, rfl⟩
  have hbdd : BddAbove (ell '' X) :=
    ⟨ell y0, by rintro _ ⟨x, hx, rfl⟩; exact (hXray x hx y0 hy0).1⟩
  have hXS : ∀ x ∈ X, ell x ≤ S := fun x hx => by
    rw [hS]; exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hSY : ∀ y ∈ Y, S ≤ ell y := fun y hy => by
    rw [hS]
    exact csSup_le ⟨ell x0, x0, hx0, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hXray x hx y hy).1)
  refine ⟨⟨A.x + S * dx, A.y + S * dy, A.z + S * dz⟩, fun x hx y hy => ?_⟩
  obtain ⟨-, hxx, hxy, hxz⟩ := hXray x hx y hy
  obtain ⟨-, hyx, hyy, hyz⟩ := hYray y hy
  exact euc3_bet_ray A x ⟨A.x + S * dx, A.y + S * dy, A.z + S * dz⟩ y dx dy dz (ell x) S (ell y)
    ⟨hxx, hxy, hxz⟩ ⟨rfl, rfl, rfl⟩ ⟨hyx, hyy, hyz⟩ (Or.inl ⟨hXS x hx, hSY y hy⟩)

/-- In ℝ³, a vector n orthogonal to b − a gives a right angle b a (a + n). -/
theorem euc3_per (A B : E3) (nx ny nz : ℝ)
    (h : nx * (B.x - A.x) + ny * (B.y - A.y) + nz * (B.z - A.z) = 0) :
    euclid3.Per B A ⟨A.x + nx, A.y + ny, A.z + nz⟩ := by
  refine ⟨⟨A.x - nx, A.y - ny, A.z - nz⟩, ⟨?_, ?_⟩, ?_⟩
  · show ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A.x = A.x + nx + t * (A.x - nx - (A.x + nx)) ∧
      A.y = A.y + ny + t * (A.y - ny - (A.y + ny)) ∧ A.z = A.z + nz + t * (A.z - nz - (A.z + nz))
    exact ⟨1/2, by norm_num, by norm_num, by ring, by ring, by ring⟩
  · show (A.x + nx - A.x)^2 + (A.y + ny - A.y)^2 + (A.z + nz - A.z)^2 =
      (A.x - (A.x - nx))^2 + (A.y - (A.y - ny))^2 + (A.z - (A.z - nz))^2
    ring
  · show (B.x - (A.x + nx))^2 + (B.y - (A.y + ny))^2 + (B.z - (A.z + nz))^2 =
      (B.x - (A.x - nx))^2 + (B.y - (A.y - ny))^2 + (B.z - (A.z - nz))^2
    linear_combination (-4) * h

/-- **`Normal3` in ℝ³**: a vector orthogonal to b − a and c − a — their cross product, or, if
that vanishes, a cross product with a coordinate vector. -/
theorem euclid3_normal3 : euclid3.Normal3 := by
  intro A B C
  obtain ⟨u1, u2, u3, v1, v2, v3, hu1, hu2, hu3, hv1, hv2, hv3⟩ : ∃ u1 u2 u3 v1 v2 v3 : ℝ,
      u1 = B.x - A.x ∧ u2 = B.y - A.y ∧ u3 = B.z - A.z ∧ v1 = C.x - A.x ∧ v2 = C.y - A.y ∧
      v3 = C.z - A.z := ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨nx, ny, nz, hn, hu, hv⟩ : ∃ nx ny nz : ℝ, (nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0) ∧
      nx * u1 + ny * u2 + nz * u3 = 0 ∧ nx * v1 + ny * v2 + nz * v3 = 0 := by
    by_cases hc : u2 * v3 - u3 * v2 ≠ 0 ∨ u3 * v1 - u1 * v3 ≠ 0 ∨ u1 * v2 - u2 * v1 ≠ 0
    · exact ⟨u2 * v3 - u3 * v2, u3 * v1 - u1 * v3, u1 * v2 - u2 * v1, hc, by ring, by ring⟩
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    by_cases h1 : u3 ≠ 0 ∨ u2 ≠ 0
    · exact ⟨0, u3, -u2, Or.inr (h1.imp id (fun h => neg_ne_zero.mpr h)), by ring,
        by linear_combination -c1⟩
    push Not at h1
    obtain ⟨e3, e2⟩ := h1
    by_cases h2 : u1 ≠ 0
    · exact ⟨-u3, 0, u1, Or.inr (Or.inr h2), by ring, by linear_combination -c2⟩
    push Not at h2
    by_cases h3 : v3 ≠ 0 ∨ v2 ≠ 0
    · exact ⟨0, v3, -v2, Or.inr (h3.imp id (fun h => neg_ne_zero.mpr h)),
        by linear_combination v3 * e2 - v2 * e3, by ring⟩
    push Not at h3
    obtain ⟨f3, f2⟩ := h3
    by_cases h4 : v1 ≠ 0
    · exact ⟨-v3, 0, v1, Or.inr (Or.inr h4), by linear_combination -v3 * h2 + v1 * e3, by ring⟩
    push Not at h4
    exact ⟨1, 0, 0, Or.inl one_ne_zero, by linear_combination h2, by linear_combination h4⟩
  refine ⟨⟨A.x + nx, A.y + ny, A.z + nz⟩, ?_, euc3_per A B nx ny nz (by rw [← hu1, ← hu2, ← hu3]; exact hu),
    euc3_per A C nx ny nz (by rw [← hv1, ← hv2, ← hv3]; exact hv)⟩
  intro e
  have ex := congrArg E3.x e
  have ey := congrArg E3.y e
  have ez := congrArg E3.z e
  simp only at ex ey ez
  rcases hn with h | h | h
  · exact h (by linarith)
  · exact h (by linarith)
  · exact h (by linarith)

set_option maxHeartbeats 1000000 in
-- the coordinate computation of the common points of two planes needs a larger budget
/-- **`Upper3` in ℝ³**: the plane of p₀, q₀ is m·x = const with m = q₀ − p₀, the plane of x, y is
w·x = const with w = y − x, and m ⊥ w because x, y lie in the first plane; so the common points
lie on the line a + ℓ·(m × w). -/
theorem euclid3_upper3 : euclid3.Upper3 := by
  intro P0 Q0 A B C X Y hPQ hXY hX hY hA hB hC eA eB eC
  have hX : (X.x - P0.x)^2 + (X.y - P0.y)^2 + (X.z - P0.z)^2 =
      (X.x - Q0.x)^2 + (X.y - Q0.y)^2 + (X.z - Q0.z)^2 := hX
  have hY : (Y.x - P0.x)^2 + (Y.y - P0.y)^2 + (Y.z - P0.z)^2 =
      (Y.x - Q0.x)^2 + (Y.y - Q0.y)^2 + (Y.z - Q0.z)^2 := hY
  have hA : (A.x - P0.x)^2 + (A.y - P0.y)^2 + (A.z - P0.z)^2 =
      (A.x - Q0.x)^2 + (A.y - Q0.y)^2 + (A.z - Q0.z)^2 := hA
  have hB : (B.x - P0.x)^2 + (B.y - P0.y)^2 + (B.z - P0.z)^2 =
      (B.x - Q0.x)^2 + (B.y - Q0.y)^2 + (B.z - Q0.z)^2 := hB
  have hC : (C.x - P0.x)^2 + (C.y - P0.y)^2 + (C.z - P0.z)^2 =
      (C.x - Q0.x)^2 + (C.y - Q0.y)^2 + (C.z - Q0.z)^2 := hC
  have eA : (A.x - X.x)^2 + (A.y - X.y)^2 + (A.z - X.z)^2 =
      (A.x - Y.x)^2 + (A.y - Y.y)^2 + (A.z - Y.z)^2 := eA
  have eB : (B.x - X.x)^2 + (B.y - X.y)^2 + (B.z - X.z)^2 =
      (B.x - Y.x)^2 + (B.y - Y.y)^2 + (B.z - Y.z)^2 := eB
  have eC : (C.x - X.x)^2 + (C.y - X.y)^2 + (C.z - X.z)^2 =
      (C.x - Y.x)^2 + (C.y - Y.y)^2 + (C.z - Y.z)^2 := eC
  obtain ⟨m1, m2, m3, w1, w2, w3, hm1, hm2, hm3, hw1, hw2, hw3⟩ : ∃ m1 m2 m3 w1 w2 w3 : ℝ,
      m1 = Q0.x - P0.x ∧ m2 = Q0.y - P0.y ∧ m3 = Q0.z - P0.z ∧ w1 = Y.x - X.x ∧ w2 = Y.y - X.y ∧
      w3 = Y.z - X.z := ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmm : 0 < m1^2 + m2^2 + m3^2 := by
    have e : m1^2 + m2^2 + m3^2 = d3 P0 Q0 := by rw [hm1, hm2, hm3]; simp only [d3]; ring
    rw [e]; exact d3_pos P0 Q0 hPQ
  have hww : 0 < w1^2 + w2^2 + w3^2 := by
    have e : w1^2 + w2^2 + w3^2 = d3 X Y := by rw [hw1, hw2, hw3]; simp only [d3]; ring
    rw [e]; exact d3_pos X Y hXY
  have hmw : m1 * w1 + m2 * w2 + m3 * w3 = 0 := by
    rw [hm1, hm2, hm3, hw1, hw2, hw3]; linear_combination (hY - hX) / 2
  obtain ⟨d1, d2, d3', hd1, hd2, hd3⟩ : ∃ d1 d2 d3' : ℝ, d1 = m2 * w3 - m3 * w2 ∧
      d2 = m3 * w1 - m1 * w3 ∧ d3' = m1 * w2 - m2 * w1 := ⟨_, _, _, rfl, rfl, rfl⟩
  have hDD : d1^2 + d2^2 + d3'^2 = (m1^2 + m2^2 + m3^2) * (w1^2 + w2^2 + w3^2) := by
    rw [hd1, hd2, hd3]; linear_combination (-(m1 * w1 + m2 * w2 + m3 * w3)) * hmw
  have hD : 0 < d1^2 + d2^2 + d3'^2 := by rw [hDD]; exact mul_pos hmm hww
  have hDi : (d1^2 + d2^2 + d3'^2) * (d1^2 + d2^2 + d3'^2)⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
  -- every common point lies on the line a + ℓ·d
  have line : ∀ Pt : E3, (Pt.x - A.x) * m1 + (Pt.y - A.y) * m2 + (Pt.z - A.z) * m3 = 0 →
      (Pt.x - A.x) * w1 + (Pt.y - A.y) * w2 + (Pt.z - A.z) * w3 = 0 →
      ∃ l : ℝ, Pt.x = A.x + l * d1 ∧ Pt.y = A.y + l * d2 ∧ Pt.z = A.z + l * d3' := by
    intro Pt pm pw
    refine ⟨(d1 * (Pt.x - A.x) + d2 * (Pt.y - A.y) + d3' * (Pt.z - A.z)) * (d1^2 + d2^2 + d3'^2)⁻¹,
      ?_, ?_, ?_⟩
    · have key : (d1^2 + d2^2 + d3'^2) * (Pt.x - A.x) =
          (d1 * (Pt.x - A.x) + d2 * (Pt.y - A.y) + d3' * (Pt.z - A.z)) * d1 := by
        rw [hd1, hd2, hd3]
        linear_combination ((m3 * w1 - m1 * w3) * m3 - (m1 * w2 - m2 * w1) * m2) * pw
          - ((m3 * w1 - m1 * w3) * w3 - (m1 * w2 - m2 * w1) * w2) * pm
      linear_combination (d1^2 + d2^2 + d3'^2)⁻¹ * key - (Pt.x - A.x) * hDi
    · have key : (d1^2 + d2^2 + d3'^2) * (Pt.y - A.y) =
          (d1 * (Pt.x - A.x) + d2 * (Pt.y - A.y) + d3' * (Pt.z - A.z)) * d2 := by
        rw [hd1, hd2, hd3]
        linear_combination ((m1 * w2 - m2 * w1) * m1 - (m2 * w3 - m3 * w2) * m3) * pw
          - ((m1 * w2 - m2 * w1) * w1 - (m2 * w3 - m3 * w2) * w3) * pm
      linear_combination (d1^2 + d2^2 + d3'^2)⁻¹ * key - (Pt.y - A.y) * hDi
    · have key : (d1^2 + d2^2 + d3'^2) * (Pt.z - A.z) =
          (d1 * (Pt.x - A.x) + d2 * (Pt.y - A.y) + d3' * (Pt.z - A.z)) * d3' := by
        rw [hd1, hd2, hd3]
        linear_combination ((m2 * w3 - m3 * w2) * m2 - (m3 * w1 - m1 * w3) * m1) * pw
          - ((m2 * w3 - m3 * w2) * w2 - (m3 * w1 - m1 * w3) * w1) * pm
      linear_combination (d1^2 + d2^2 + d3'^2)⁻¹ * key - (Pt.z - A.z) * hDi
  obtain ⟨lB, hBx, hBy, hBz⟩ := line B
    (by rw [hm1, hm2, hm3]; linear_combination (hB - hA) / 2)
    (by rw [hw1, hw2, hw3]; linear_combination (eB - eA) / 2)
  obtain ⟨lC, hCx, hCy, hCz⟩ := line C
    (by rw [hm1, hm2, hm3]; linear_combination (hC - hA) / 2)
    (by rw [hw1, hw2, hw3]; linear_combination (eC - eA) / 2)
  have hAl : A.x = A.x + 0 * d1 ∧ A.y = A.y + 0 * d2 ∧ A.z = A.z + 0 * d3' :=
    ⟨by ring, by ring, by ring⟩
  have pA := hAl
  have pB : B.x = A.x + lB * d1 ∧ B.y = A.y + lB * d2 ∧ B.z = A.z + lB * d3' := ⟨hBx, hBy, hBz⟩
  have pC : C.x = A.x + lC * d1 ∧ C.y = A.y + lC * d2 ∧ C.z = A.z + lC * d3' := ⟨hCx, hCy, hCz⟩
  rcases le_total 0 lB with h1 | h1 <;> rcases le_total lB lC with h2 | h2 <;>
    rcases le_total 0 lC with h3 | h3 <;>
  first
  | exact Or.inl (euc3_bet_ray A A B C d1 d2 d3' 0 lB lC pA pB pC
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩))
  | exact Or.inr (Or.inl (euc3_bet_ray A B C A d1 d2 d3' lB lC 0 pB pC pA
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩)))
  | exact Or.inr (Or.inr (euc3_bet_ray A C A B d1 d2 d3' lC 0 lB pC pA pB
      (by first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩)))

/-- **ℝ³ is an absolute space**: A1–A8, A11, `Normal3` and `Upper3` all hold, so the space
axioms used for §9 are consistent (relative to the reals). -/
theorem euclid3_absolute3 : euclid3.IsAbsolute3 :=
  ⟨euclid3_a1, euclid3_a2, euclid3_a3, euclid3_a4, euclid3_a5, euclid3_a6, euclid3_a7, euclid3_a8,
    euclid3_a11, euclid3_normal3, euclid3_upper3⟩

/-! ## Bolyai's last sentence

Both models satisfy every absolute axiom; Euclid's axiom holds in the first and fails in the
second. So Axiom XI can be neither proved nor refuted from the absolute axioms — "impossibilitatem
decidendi, num Σ aut aliquod S sit". -/

theorem euclid_absolute : euclid.IsAbsolute :=
  { a1 := euclid_a1, a2 := euclid_a2, a3 := euclid_a3, a4 := euclid_a4, a5 := euclid_a5,
    a6 := euclid_a6, a7 := euclid_a7, a8 := euclid_a8, a9 := euclid_a9, a11 := euclid_a11 }

theorem hyper_absolute : hyper.IsAbsolute :=
  { a1 := hyper_a1, a2 := hyper_a2, a3 := hyper_a3, a4 := hyper_a4, a5 := hyper_a5,
    a6 := hyper_a6, a7 := hyper_a7, a8 := hyper_a8, a9 := hyper_a9, a11 := hyper_a11 }

/-- ℝ² is a model of Bolyai's Σ. -/
theorem euclid_isSigma : euclid.IsSigma :=
  (⟨euclid_absolute, euclid_a10⟩ : euclid.IsAbsolute ∧ euclid.A10)

/-- The hyperboloid is a model of Bolyai's S. -/
theorem hyper_isS : hyper.IsS :=
  (⟨hyper_absolute, hyper_not_a10⟩ : hyper.IsAbsolute ∧ ¬hyper.A10)

/-- **Axiom XI is independent of absolute geometry**: it is not a consequence of the absolute
axioms … -/
theorem axiomXI_not_provable :
    ¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute → G.A10 :=
  fun h => hyper_not_a10 (h HPt hyper hyper_absolute)

/-- … and neither is its negation. -/
theorem axiomXI_not_refutable :
    ¬ ∀ (P : Type) (G : Tarski P), G.IsAbsolute → ¬G.A10 :=
  fun h => h E2 euclid euclid_absolute euclid_a10

/-! ## What the models give so far

The synthetic theorems above hold in both models, because both satisfy their footprints:
e.g. AB ≡ AB in the hyperbolic plane follows from `cong_refl hyper_a1 hyper_a2`. -/

example (A B : HPt) : hyper.Cong A B A B := Tarski.cong_refl hyper_a1 hyper_a2 A B
example (A B : E2) : euclid.Cong A B A B := Tarski.cong_refl euclid_a1 euclid_a2 A B
-- the synthetic theorems hold in both models via the axiom proofs, e.g. outer transitivity:
example (A B C D : HPt) (h : hyper.Bet A B C) (h' : hyper.Bet B C D) (hBC : B ≠ C) :
    hyper.Bet A C D :=
  Tarski.bet_outer_trans hyper_a1 hyper_a2 hyper_a3 hyper_a4 hyper_a5 hyper_a6 hyper_a7 h h' hBC
-- Satz 3.1 (footprint A3, A4) now holds in both models:
example (A B : HPt) : hyper.Bet A B B := Tarski.bet_trivial hyper_a3 hyper_a4 A B
example (A B : E2) : euclid.Bet A B B := Tarski.bet_trivial euclid_a3 euclid_a4 A B

end Bolyai.Absolute

/-! ## Axiom audit: each line prints the Lean axioms a theorem rests on (expected: `propext`,
`Classical.choice`, `Quot.sound` — never `sorryAx`). -/
#print axioms Bolyai.Absolute.Tarski.bolyai_10
#print axioms Bolyai.Absolute.Tarski.bolyai_18
#print axioms Bolyai.Absolute.Tarski.archimedes
#print axioms Bolyai.Absolute.Tarski.tri_ineq
#print axioms Bolyai.Absolute.Tarski.sacc_not_obtuse
#print axioms Bolyai.Absolute.Tarski.angle_cont
#print axioms Bolyai.Absolute.Tarski.perp_miss_corr
#print axioms Bolyai.Absolute.Tarski.sumA_unique
#print axioms Bolyai.Absolute.Tarski.angle_dbl_bound
#print axioms Bolyai.Absolute.Tarski.right_tri_le
#print axioms Bolyai.Absolute.Tarski.tri_le_acute
#print axioms Bolyai.Absolute.Tarski.defect_doubling
#print axioms Bolyai.Absolute.Tarski.far_angle
#print axioms Bolyai.Absolute.Tarski.seed_defect
#print axioms Bolyai.Absolute.Tarski.bolyai_19_S
#print axioms Bolyai.Absolute.Tarski.bolyai_17_turn
#print axioms Bolyai.Absolute.Tarski.bolyai_17_slide
#print axioms Bolyai.Absolute.Tarski.bisectMeetRight_holds
#print axioms Bolyai.Absolute.Tarski.bolyai_9_gen
#print axioms Bolyai.Absolute.Tarski.bolyai_21_right
#print axioms Bolyai.Absolute.Tarski.bolyai_21_acute
#print axioms Bolyai.Absolute.Tarski.bolyai_22
#print axioms Bolyai.Absolute.Tarski.corr_angle_eq
#print axioms Bolyai.Absolute.Tarski.bolyai_23
#print axioms Bolyai.Absolute.Tarski.bolyai_25
#print axioms Bolyai.Absolute.Tarski.bolyai_39
