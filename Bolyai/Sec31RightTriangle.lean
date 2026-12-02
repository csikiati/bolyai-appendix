import Mathlib

/-!
# Bolyai János, Appendix (1832), §31 — trigonometry of right triangles in S

§31: "Ad resolutionem omnium Δlorum rectangulorum rectilineorum trigonometricam … in S,
3 aequationes sufficiunt" — a, b the legs (catheti), c the hypotenuse, α, β the angles
opposite the legs, right angle at γ.  With i = 1 (A = e^a, …):

* I.   1 : sin α = (C − C⁻¹) : (A − A⁻¹)        i.e.  sin α · sinh c = sinh a
* II.  cos α : sin β = ½(A + A⁻¹)                i.e.  cos α = cosh a · sin β
* III. ½(C + C⁻¹) = ½(A + A⁻¹) · ½(B + B⁻¹)     i.e.  cosh c = cosh a · cosh b
* and (end of §31)  cot α · cot β = ½(C + C⁻¹)   i.e.  cos α cos β = cosh c · sin α sin β

Checked in the hyperboloid model of the hyperbolic plane (as in §29): points are vectors of
Minkowski space ℝ^(1,2) with ⟨v, v⟩ = −1, v.t > 0; cosh d = −⟨p, q⟩; the direction at p
towards q is the tangent vector q + ⟨q, p⟩·p, whose length is sinh d(p, q).

The triangle: γ = (1, 0, 0) at the origin, β = (cosh a, sinh a, 0) on one axis,
α = (cosh b, 0, sinh b) on the other; so γβ = a, γα = b, and the angle at γ is right.

This shows §31 is TRUE in S; it does not retrace Bolyai's derivation (which goes through
§25, §27, §29 and the F-surface).

STATUS: compiles (Lean 4 + Mathlib, 2026-12-02) — all theorems proved.
-/

namespace Bolyai.Sec31

/-- A vector of Minkowski space ℝ^(1,2). -/
@[ext] structure P3 where
  t : ℝ
  x : ℝ
  y : ℝ

/-- The Minkowski form. -/
def mf (p q : P3) : ℝ := -(p.t * q.t) + p.x * q.x + p.y * q.y

/-- The direction at `p` towards `q`. -/
def toward (p q : P3) : P3 :=
  ⟨q.t + mf q p * p.t, q.x + mf q p * p.x, q.y + mf q p * p.y⟩

/-- The right-angle vertex γ. -/
def ptC : P3 := ⟨1, 0, 0⟩
/-- The vertex β, at distance a from γ. -/
noncomputable def ptB (a : ℝ) : P3 := ⟨Real.cosh a, Real.sinh a, 0⟩
/-- The vertex α, at distance b from γ. -/
noncomputable def ptA (b : ℝ) : P3 := ⟨Real.cosh b, 0, Real.sinh b⟩

/-! ## The triangle -/

theorem ptA_on_plane (b : ℝ) : mf (ptA b) (ptA b) = -1 := by
  simp only [mf, ptA]; linear_combination (-1 : ℝ) * Real.cosh_sq b

theorem ptB_on_plane (a : ℝ) : mf (ptB a) (ptB a) = -1 := by
  simp only [mf, ptB]; linear_combination (-1 : ℝ) * Real.cosh_sq a

theorem side_a (a : ℝ) : -mf ptC (ptB a) = Real.cosh a := by simp only [mf, ptC, ptB]; ring
theorem side_b (b : ℝ) : -mf ptC (ptA b) = Real.cosh b := by simp only [mf, ptC, ptA]; ring

/-- The angle at γ is right. -/
theorem right_angle (a b : ℝ) : mf (toward ptC (ptA b)) (toward ptC (ptB a)) = 0 := by
  simp only [toward, mf, ptC, ptA, ptB]; ring

/-- **III** (the hyperbolic Pythagoras): cosh c = −⟨α, β⟩ = cosh a · cosh b. -/
theorem pythagoras (a b : ℝ) : -mf (ptA b) (ptB a) = Real.cosh a * Real.cosh b := by
  simp only [mf, ptA, ptB]; ring

/-- At α: the directions towards γ and β have squared lengths sinh² b and
cosh² a · cosh² b − 1 (= sinh² c), and Minkowski product cosh a · sinh² b. -/
theorem at_alpha (a b : ℝ) :
    mf (toward (ptA b) ptC) (toward (ptA b) ptC) = Real.sinh b ^ 2 ∧
    mf (toward (ptA b) (ptB a)) (toward (ptA b) (ptB a))
      = Real.cosh a ^ 2 * Real.cosh b ^ 2 - 1 ∧
    mf (toward (ptA b) ptC) (toward (ptA b) (ptB a)) = Real.cosh a * Real.sinh b ^ 2 := by
  have Ha := Real.cosh_sq a
  have Hb := Real.cosh_sq b
  refine ⟨?_, ?_, ?_⟩ <;> simp only [toward, mf, ptA, ptB, ptC]
  · linear_combination (-(Real.cosh b - 1) * (Real.cosh b + 1)) * Hb
  · linear_combination
      (-Real.cosh b ^ 4 + Real.cosh b ^ 2 * Real.sinh b ^ 2 + Real.cosh b ^ 2 - 1) * Ha
      + (-Real.cosh b ^ 2 * (Real.sinh a ^ 2 + 1)) * Hb
  · linear_combination (-Real.cosh a * (Real.cosh b - 1) * (Real.cosh b + 1)) * Hb

/-- At β: the directions towards γ and α have squared lengths sinh² a and
cosh² a · cosh² b − 1, and Minkowski product cosh b · sinh² a. -/
theorem at_beta (a b : ℝ) :
    mf (toward (ptB a) ptC) (toward (ptB a) ptC) = Real.sinh a ^ 2 ∧
    mf (toward (ptB a) (ptA b)) (toward (ptB a) (ptA b))
      = Real.cosh a ^ 2 * Real.cosh b ^ 2 - 1 ∧
    mf (toward (ptB a) ptC) (toward (ptB a) (ptA b)) = Real.cosh b * Real.sinh a ^ 2 := by
  have Ha := Real.cosh_sq a
  have Hb := Real.cosh_sq b
  refine ⟨?_, ?_, ?_⟩ <;> simp only [toward, mf, ptA, ptB, ptC]
  · linear_combination (-(Real.cosh a - 1) * (Real.cosh a + 1)) * Ha
  · linear_combination (-Real.cosh a ^ 2 * Real.cosh b ^ 2) * Ha + (-1 : ℝ) * Hb
  · linear_combination (-Real.cosh b * (Real.cosh a - 1) * (Real.cosh a + 1)) * Ha

/-- If x² = s², x ≥ 0 and s > 0, then x = s. -/
lemma nonneg_eq_of_sq_eq {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (h : x ^ 2 = s ^ 2) : x = s := by
  have h0 : (x - s) * (x + s) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · linarith

/-! ## §31 -/

/-- **§31.** For the right triangle above with hypotenuse c (cosh c = −⟨α, β⟩), and angles
u = α, v = β in [0, π] given by  cos u · |v_γ| · |v_β| = ⟨v_γ, v_β⟩  at α and
cos v · |v_γ| · |v_α| = ⟨v_γ, v_α⟩  at β  (the lengths being sinh b, sinh a, sinh c):

* I:   sin α · sinh c = sinh a   (and sin β · sinh c = sinh b)
* II:  cos α = cosh a · sin β
* III: cosh c = cosh a · cosh b
* cot α · cot β = cosh c, written  cos α · cos β = cosh c · sin α · sin β. -/
theorem sec31 (a b c u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcc : Real.cosh c = -mf (ptA b) (ptB a))
    (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) (hv0 : 0 ≤ v) (hvπ : v ≤ Real.pi)
    (hα : Real.cos u * (Real.sinh b * Real.sinh c)
            = mf (toward (ptA b) ptC) (toward (ptA b) (ptB a)))
    (hβ : Real.cos v * (Real.sinh a * Real.sinh c)
            = mf (toward (ptB a) ptC) (toward (ptB a) (ptA b))) :
    Real.sin u * Real.sinh c = Real.sinh a ∧
    Real.sin v * Real.sinh c = Real.sinh b ∧
    Real.cos u = Real.cosh a * Real.sin v ∧
    Real.cosh c = Real.cosh a * Real.cosh b ∧
    Real.cos u * Real.cos v = Real.cosh c * Real.sin u * Real.sin v := by
  have hSa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hSb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hSc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have Ha := Real.cosh_sq a
  have Hb := Real.cosh_sq b
  have Hc := Real.cosh_sq c
  -- III
  have III : Real.cosh c = Real.cosh a * Real.cosh b := by rw [hcc, pythagoras]
  rw [(at_alpha a b).2.2] at hα
  rw [(at_beta a b).2.2] at hβ
  -- cos α · sinh c = cosh a · sinh b,   cos β · sinh c = cosh b · sinh a
  have e1 : Real.cos u * Real.sinh c = Real.cosh a * Real.sinh b := by
    have h0 : (Real.cos u * Real.sinh c - Real.cosh a * Real.sinh b) * Real.sinh b = 0 := by
      linear_combination hα
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hSb.ne'
  have f1 : Real.cos v * Real.sinh c = Real.cosh b * Real.sinh a := by
    have h0 : (Real.cos v * Real.sinh c - Real.cosh b * Real.sinh a) * Real.sinh a = 0 := by
      linear_combination hβ
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hSa.ne'
  -- sinh² c = cosh² a · sinh² b + sinh² a = cosh² b · sinh² a + sinh² b
  have hSc2 : Real.sinh c ^ 2 = Real.cosh a ^ 2 * Real.sinh b ^ 2 + Real.sinh a ^ 2 := by
    linear_combination (Real.cosh c + Real.cosh a * Real.cosh b) * III - Hc + Ha
      + Real.cosh a ^ 2 * Hb
  have hSc2b : Real.sinh c ^ 2 = Real.cosh b ^ 2 * Real.sinh a ^ 2 + Real.sinh b ^ 2 := by
    linear_combination hSc2 + Real.sinh b ^ 2 * Ha - Real.sinh a ^ 2 * Hb
  -- I
  have Ia : Real.sin u * Real.sinh c = Real.sinh a := by
    apply nonneg_eq_of_sq_eq (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 huπ) hSc.le) hSa
    linear_combination Real.sinh c ^ 2 * Real.sin_sq_add_cos_sq u
      - (Real.cos u * Real.sinh c + Real.cosh a * Real.sinh b) * e1 + hSc2
  have Ib : Real.sin v * Real.sinh c = Real.sinh b := by
    apply nonneg_eq_of_sq_eq (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvπ) hSc.le) hSb
    linear_combination Real.sinh c ^ 2 * Real.sin_sq_add_cos_sq v
      - (Real.cos v * Real.sinh c + Real.cosh b * Real.sinh a) * f1 + hSc2b
  -- II
  have II : Real.cos u = Real.cosh a * Real.sin v := by
    have h0 : (Real.cos u - Real.cosh a * Real.sin v) * Real.sinh c = 0 := by
      linear_combination e1 - Real.cosh a * Ib
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hSc.ne'
  -- cot α · cot β = cosh c
  have IV : Real.cos u * Real.cos v = Real.cosh c * Real.sin u * Real.sin v := by
    have h0 : (Real.cos u * Real.cos v - Real.cosh c * Real.sin u * Real.sin v)
        * Real.sinh c ^ 2 = 0 := by
      linear_combination Real.cos v * Real.sinh c * e1 + Real.cosh a * Real.sinh b * f1
        - Real.cosh c * Real.sin v * Real.sinh c * Ia - Real.cosh c * Real.sinh a * Ib
        - Real.sinh a * Real.sinh b * III
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h (pow_ne_zero 2 hSc.ne')
  exact ⟨Ia, Ib, II, III, IV⟩

end Bolyai.Sec31
