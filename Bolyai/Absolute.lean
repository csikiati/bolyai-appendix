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

Proved so far in BOTH models: A1, A2, A3, A4, A6, A8. Still to do: A5, A7, A9, A11 — and
A10 in `euclid`, ¬A10 in `hyper`. When those are done, the hyperboloid is a model of
absolute geometry in which Axiom XI fails: Bolyai's last sentence ("impossibilitatem …
decidendi, num Σ aut aliquod S sit, demonstrare … occasioni magis idoneae reservatur").

STATUS: compiles (Lean 4 + Mathlib, 2026-12-02) — all theorems proved, A4 included.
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

/-! ## What the models give so far

The synthetic theorems above hold in both models, because both satisfy their footprints:
e.g. AB ≡ AB in the hyperbolic plane follows from `cong_refl hyper_a1 hyper_a2`. -/

example (A B : HPt) : hyper.Cong A B A B := Tarski.cong_refl hyper_a1 hyper_a2 A B
example (A B : E2) : euclid.Cong A B A B := Tarski.cong_refl euclid_a1 euclid_a2 A B
-- Satz 3.1 (footprint A3, A4) now holds in both models:
example (A B : HPt) : hyper.Bet A B B := Tarski.bet_trivial hyper_a3 hyper_a4 A B
example (A B : E2) : euclid.Bet A B B := Tarski.bet_trivial euclid_a3 euclid_a4 A B

end Bolyai.Absolute
