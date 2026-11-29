import Mathlib

/-!
# Bolyai János, Appendix (1832), §32.III — the solid between p and its parallel surface

p. 16: the surface t parallel to the plane figure p at distance q has area
       t = p · ¼(e^(q/i) + e^(−q/i))².
p. 17: the solid bounded by p, t and the perpendiculars joining their boundaries is
       printed as  ½pi[e^(2q/i) − e^(−2q/i)] + ½pq.

Integrating the cross-section from 0 to q gives ⅛ instead of ½. The 1977 Hungarian
edition uses ⅛ without comment; the 1832 Errata do not mention it.

This file proves the ⅛ formula, and that the printed ½ formula is wrong
whenever p ≠ 0 and q ≠ 0.

STATUS: compiles without errors (Lean 4 + Mathlib, 2026-11-29).
-/

open Real intervalIntegral

namespace Bolyai

/-- Bolyai's cross-section at distance `x` (p. 16). -/
noncomputable def section32 (p i x : ℝ) : ℝ := p * (1/4) * (exp (x/i) + exp (-(x/i)))^2

/-- §32.III with the correct coefficient: the volume is ⅛pi[e^(2q/i) − e^(−2q/i)] + ½pq. -/
theorem sec32_solid (p i q : ℝ) (hi : i ≠ 0) :
    ∫ x in (0:ℝ)..q, section32 p i x
      = p * i / 8 * (exp (2*q/i) - exp (-(2*q/i))) + p * q / 2 := by
  -- antiderivative F(x) = ⅛pi[e^(2x/i) − e^(−2x/i)] + ½px
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) q,
      HasDerivAt (fun x => p * i / 8 * (exp (2*x/i) - exp (-(2*x/i))) + p * x / 2)
        (section32 p i x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2*y/i) (2*1/i) x :=
      ((hasDerivAt_id' x).const_mul (2:ℝ)).div_const i
    have h2 : HasDerivAt (fun y : ℝ => -(2*y/i)) (-(2*1/i)) x := h1.neg
    have hF := ((h1.exp.sub h2.exp).const_mul (p * i / 8)).add
      (((hasDerivAt_id' x).const_mul p).div_const 2)
    refine hF.congr_deriv ?_
    have hA : exp (x/i) * exp (x/i) = exp (2*x/i) := by
      rw [← Real.exp_add]; congr 1; ring
    have hB : exp (-(x/i)) * exp (-(x/i)) = exp (-(2*x/i)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hC : exp (x/i) * exp (-(x/i)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : (exp (x/i) + exp (-(x/i)))^2 = exp (2*x/i) + 2 + exp (-(2*x/i)) := by
      have e : (exp (x/i) + exp (-(x/i)))^2
          = exp (x/i) * exp (x/i) + 2 * (exp (x/i) * exp (-(x/i)))
            + exp (-(x/i)) * exp (-(x/i)) := by ring
      rw [e, hA, hB, hC]; ring
    unfold section32
    rw [hsq]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => section32 p i x) MeasureTheory.volume 0 q := by
    unfold section32
    exact (by fun_prop : Continuous fun x : ℝ => p * (1/4) * (exp (x/i) + exp (-(x/i)))^2)
      |>.intervalIntegrable 0 q
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- The coefficient printed in 1832 (½) is wrong: for p ≠ 0, q ≠ 0 the printed
formula differs from the true volume. -/
theorem sec32_printed_half_wrong (p i q : ℝ) (hi : i ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∫ x in (0:ℝ)..q, section32 p i x
      ≠ p * i / 2 * (exp (2*q/i) - exp (-(2*q/i))) + p * q / 2 := by
  rw [sec32_solid p i q hi]
  intro h
  -- the two formulas differ by (3/8)·p·i·(e^(2q/i) − e^(−2q/i))
  have hdiff : p * i * (exp (2*q/i) - exp (-(2*q/i))) = 0 := by linarith
  have hne : exp (2*q/i) - exp (-(2*q/i)) ≠ 0 := by
    intro h0
    have : exp (2*q/i) = exp (-(2*q/i)) := by linarith
    have h3 : 2*q/i = -(2*q/i) := Real.exp_injective this
    have : 2*q/i = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h4 | h4
    · exact hq (by linarith)
    · exact hi h4
  exact (mul_ne_zero (mul_ne_zero hp hi) hne) hdiff

end Bolyai
