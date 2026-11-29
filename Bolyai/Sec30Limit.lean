import Mathlib

/-!
# Bolyai János, Appendix (1832), §30 — the limit that gives I = e

p. 13:  2y·I^(y/i) / (I^(2y/i) − 1) → i  (as y → 0),
"Notum autem est, expressionis istius (dum y → o) limitem esse i / log nat I;
est ergo i / log nat I = i, et I = e = 2,7182818..."

Here I is the ratio X of §23 for the distance i (I > 0, I ≠ 1, i.e. we are in S).

Lean note: Mathlib reserves `I` for the unit interval, so Bolyai's I is written K here
(the letter the 1977 Hungarian translation uses).

* `sec30_limit` proves the limit Bolyai calls "notum": the expression tends to i / log I.
  The exponent is y/i, as in the 1832 Latin. (The 1977 Hungarian translation prints
  K^(k/y) in the numerator — with that exponent the expression would not tend to k/log K.)
* `sec30_I_eq_e` proves his conclusion: if the limit equals i, then I = e.

STATUS: compiles (Lean 4 + Mathlib, 2026-11-29) — both theorems proved.
-/

open Filter Topology Real

namespace Bolyai

theorem sec30_limit (K i : ℝ) (hI : 0 < K) (hI1 : K ≠ 1) (hi : i ≠ 0) :
    Tendsto (fun y : ℝ => 2*y*K^(y/i) / (K^(2*y/i) - 1)) (𝓝[≠] 0) (𝓝 (i / Real.log K)) := by
  have hlog : Real.log K ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hI hI1
  set c := Real.log K / i with hc
  have hc0 : c ≠ 0 := div_ne_zero hlog hi
  -- denominator / y → 2c  (derivative of exp(2cy) at 0)
  have hg : HasDerivAt (fun y : ℝ => Real.exp (2*c*y)) (2*c) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul (2*c)).exp
    simpa using this
  have hden : Tendsto (fun t : ℝ => (Real.exp (2*c*t) - 1)/t) (𝓝[≠] 0) (𝓝 (2*c)) := by
    refine Filter.Tendsto.congr (fun t => ?_) hg.tendsto_slope_zero
    simp [div_eq_inv_mul]
  -- numerator / y → 2
  have hnum : Tendsto (fun t : ℝ => 2*Real.exp (c*t)) (𝓝[≠] 0) (𝓝 2) := by
    have h : Tendsto (fun t : ℝ => 2*Real.exp (c*t)) (𝓝 0) (𝓝 (2*Real.exp (c*0))) :=
      (by fun_prop : Continuous fun t : ℝ => 2*Real.exp (c*t)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hlim := hnum.div hden (mul_ne_zero two_ne_zero hc0)
  have hval : (2:ℝ) / (2*c) = i / Real.log K := by
    rw [hc]
    field_simp
  rw [← hval]
  refine Filter.Tendsto.congr (fun t => ?_) hlim
  -- I^x = exp(log I · x)
  rw [Real.rpow_def_of_pos hI, Real.rpow_def_of_pos hI]
  have e1 : Real.log K * (t/i) = c*t := by rw [hc]; ring
  have e2 : Real.log K * (2*t/i) = 2*c*t := by rw [hc]; ring
  rw [e1, e2]
  -- (f / g) t  is  f t / g t ;  a / (b / t) = a * t / b
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  ring

/-- Bolyai's conclusion: "est ergo i / log nat I = i, et I = e". -/
theorem sec30_I_eq_e (K i : ℝ) (hI : 0 < K) (hi : i ≠ 0) (hlog : Real.log K ≠ 0)
    (h : i / Real.log K = i) : K = Real.exp 1 := by
  have h2 : i = i * Real.log K := (div_eq_iff hlog).mp h
  have h1 : Real.log K = 1 := mul_left_cancel₀ hi (by rw [mul_one]; exact h2.symm)
  rw [← h1, Real.exp_log hI]

end Bolyai
