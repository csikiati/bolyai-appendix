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

Proved: every absolute axiom (A1–A9, A11) in BOTH models; A10 in `euclid`, ¬A10 in `hyper`
(`hyper_not_a10`, an explicit configuration). Hence `euclid_isSigma`, `hyper_isS`, and
`axiomXI_not_provable` / `axiomXI_not_refutable`: Bolyai's last sentence ("impossibilitatem …
decidendi, num Σ aut aliquod S sit, demonstrare … occasioni magis idoneae reservatur").

STATUS: compiles (Lean 4 + Mathlib, 2026-12-03) — all theorems proved, no sorry.
-/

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
