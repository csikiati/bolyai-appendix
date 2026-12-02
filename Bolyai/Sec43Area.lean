import Mathlib

/-!
# Bolyai János, Appendix (1832), §43 — area of a triangle, and squaring the circle in S

§43: "Jam area Δli rectilinei in S per summam ∠lorum exprimetur … Δ = z i²":
the area of a triangle is its angle defect z = π − (angle sum) times i².
From it Bolyai squares the circle: "habeturque aut Axioma XI Euclidis verum, aut quadratura
circuli geometrica".

Checked in the hyperboloid model of the hyperbolic plane (i = 1), as in §29 and §31:

1. **Area element.** Geodesic polar coordinates  polar t θ = (cosh t, sinh t cos θ, sinh t sin θ)
   (a point at distance t from the origin O, in direction θ). Its partial derivatives
   (`polar_deriv`) are orthogonal with lengths 1 and sinh t (`area_element`), so the area
   element is sinh t dt dθ, and a slice from O out to distance r has area ∫₀ʳ sinh t dt =
   cosh r − 1 (`slice_area`).
2. **§32.IV, circle area.** Circumference 2π sinh t; disc of radius x has area
   ∫₀ˣ 2π sinh t dt = π(e^x − 2 + e^(−x))  — Bolyai's ⊙x = πi²(e^(x/i) − 2 + e^(−x/i)).
3. **§43, triangle area = defect.** The right triangle O F P: F = polar d 0 at distance d,
   the side FP on the line through F perpendicular to OF, angle φ at O, right angle at F,
   angle β at P. Its area ∫₀^φ (cosh r(θ) − 1) dθ equals arcsin(sin φ · cosh d) − φ
   (`triangle_area`) and hence π − (φ + π/2 + β)  (`sec43`), using cos β = cosh d · sin φ
   (§31 II, proved in `Sec31RightTriangle.lean`). Every triangle splits into two right
   triangles, so Δ = z for all triangles (the splitting is not formalized here).
4. **Squaring the circle.** Bolyai's figure of eight triangles with angles R, ½R, ¼R has area
   8 · π/8 = π (= □, the limit of triangle areas), and so does the disc of radius
   2·log((1 + √5)/2)  (`quadrature`).

As before: this shows §43 is TRUE in S; it is not Bolyai's synthetic derivation.

STATUS: compiles (Lean 4 + Mathlib, 2026-12-02) — all theorems proved.
-/

open Real intervalIntegral

namespace Bolyai.Sec43

/-- A vector of Minkowski space ℝ^(1,2). -/
@[ext] structure P3 where
  t : ℝ
  x : ℝ
  y : ℝ

/-- The Minkowski form. -/
def mf (p q : P3) : ℝ := -(p.t * q.t) + p.x * q.x + p.y * q.y

/-- The origin O. -/
def O : P3 := ⟨1, 0, 0⟩

/-! ## 1. Geodesic polar coordinates and the area element -/

/-- The point at distance `t` from O in direction `θ`. -/
noncomputable def polar (t θ : ℝ) : P3 := ⟨cosh t, sinh t * cos θ, sinh t * sin θ⟩
/-- ∂/∂t of `polar`. -/
noncomputable def dpolar_t (t θ : ℝ) : P3 := ⟨sinh t, cosh t * cos θ, cosh t * sin θ⟩
/-- ∂/∂θ of `polar`. -/
noncomputable def dpolar_θ (t θ : ℝ) : P3 := ⟨0, sinh t * -sin θ, sinh t * cos θ⟩

theorem polar_on_plane (t θ : ℝ) : mf (polar t θ) (polar t θ) = -1 := by
  simp only [mf, polar]
  linear_combination (sinh t) ^ 2 * cos_sq_add_sin_sq θ - cosh_sq t

/-- `polar t θ` is at distance t from O: cosh d = −⟨O, polar t θ⟩ = cosh t. -/
theorem polar_dist (t θ : ℝ) : -mf O (polar t θ) = cosh t := by
  simp only [mf, O, polar]; ring

/-- `dpolar_t` and `dpolar_θ` really are the partial derivatives (componentwise). -/
theorem polar_deriv (t θ : ℝ) :
    HasDerivAt (fun s => (polar s θ).t) (dpolar_t t θ).t t ∧
    HasDerivAt (fun s => (polar s θ).x) (dpolar_t t θ).x t ∧
    HasDerivAt (fun s => (polar s θ).y) (dpolar_t t θ).y t ∧
    HasDerivAt (fun s => (polar t s).t) (dpolar_θ t θ).t θ ∧
    HasDerivAt (fun s => (polar t s).x) (dpolar_θ t θ).x θ ∧
    HasDerivAt (fun s => (polar t s).y) (dpolar_θ t θ).y θ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [polar, dpolar_t, dpolar_θ]
  · exact hasDerivAt_cosh t
  · exact (hasDerivAt_sinh t).mul_const (cos θ)
  · exact (hasDerivAt_sinh t).mul_const (sin θ)
  · exact hasDerivAt_const θ (cosh t)
  · exact (hasDerivAt_cos θ).const_mul (sinh t)
  · exact (hasDerivAt_sin θ).const_mul (sinh t)

/-- The coordinate vectors are orthogonal with lengths 1 and sinh t:
the area element in geodesic polar coordinates is sinh t dt dθ. -/
theorem area_element (t θ : ℝ) :
    mf (dpolar_t t θ) (dpolar_t t θ) = 1 ∧ mf (dpolar_t t θ) (dpolar_θ t θ) = 0 ∧
    mf (dpolar_θ t θ) (dpolar_θ t θ) = sinh t ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mf, dpolar_t, dpolar_θ]
  · linear_combination (cosh t) ^ 2 * cos_sq_add_sin_sq θ + cosh_sq t
  · ring
  · linear_combination (sinh t) ^ 2 * cos_sq_add_sin_sq θ

/-- A slice from O out to distance r has area ∫₀ʳ sinh t dt = cosh r − 1. -/
theorem slice_area (r : ℝ) : ∫ t in (0:ℝ)..r, sinh t = cosh r - 1 := by
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosh t)
    (continuous_sinh.intervalIntegrable 0 r), cosh_zero]

/-! ## 2. §32.IV: circumference and area of a circle -/

/-- The circle of radius t has circumference ∫₀^{2π} sinh t dθ = 2π sinh t. -/
theorem circumference (t : ℝ) : ∫ _ in (0:ℝ)..(2 * π), sinh t = 2 * π * sinh t := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **§32.IV**: the disc of radius x has area ∫₀ˣ 2π sinh t dt = π(e^x − 2 + e^(−x)). -/
theorem disc_area (x : ℝ) :
    ∫ t in (0:ℝ)..x, 2 * π * sinh t = π * (exp x - 2 + exp (-x)) := by
  rw [intervalIntegral.integral_const_mul, slice_area, cosh_eq]; ring

/-! ## 3. §43: the area of a right triangle is its defect -/

/-- √(1 − (sin θ · cosh d)²). -/
noncomputable def Q (d θ : ℝ) : ℝ := √(1 - (sin θ * cosh d) ^ 2)

/-- The foot F, at distance d from O on the axis θ = 0. -/
noncomputable def F (d : ℝ) : P3 := polar d 0

/-- Normal of the line through F perpendicular to OF: the line is {v | ⟨v, n⟩ = 0}. -/
noncomputable def n (d : ℝ) : P3 := ⟨sinh d, cosh d, 0⟩

/-- The point of the line FP in direction θ from O. -/
noncomputable def P (d θ : ℝ) : P3 :=
  ⟨cosh d * cos θ * (Q d θ)⁻¹, sinh d * cos θ * (Q d θ)⁻¹, sinh d * sin θ * (Q d θ)⁻¹⟩

theorem F_on_line (d : ℝ) : mf (F d) (n d) = 0 := by
  simp only [mf, F, polar, n, cos_zero, sin_zero]; ring

/-- The line meets OF at a right angle at F: its direction (0, 0, 1) at F is orthogonal to the
direction of OF at F. -/
theorem right_angle_at_F (d : ℝ) :
    mf ⟨0, 0, 1⟩ (F d) = 0 ∧ mf ⟨0, 0, 1⟩ (n d) = 0 ∧ mf ⟨0, 0, 1⟩ (dpolar_t d 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mf, F, polar, n, dpolar_t]

theorem P_on_line (d θ : ℝ) : mf (P d θ) (n d) = 0 := by
  simp only [mf, P, n]; ring

/-- `P d θ` is a point of the plane, provided the line reaches direction θ. -/
theorem P_on_plane (d θ : ℝ) (h : (sin θ * cosh d) ^ 2 < 1) : mf (P d θ) (P d θ) = -1 := by
  have hpos : 0 < 1 - (sin θ * cosh d) ^ 2 := by linarith
  have hQ : Q d θ ^ 2 = 1 - (sin θ * cosh d) ^ 2 := by
    unfold Q; exact Real.sq_sqrt hpos.le
  have hQ0 : Q d θ ≠ 0 := by unfold Q; exact Real.sqrt_ne_zero'.mpr hpos
  have hI : Q d θ * (Q d θ)⁻¹ = 1 := mul_inv_cancel₀ hQ0
  simp only [mf, P]
  linear_combination (Q d θ)⁻¹ ^ 2 * (hQ + (-cos θ ^ 2 - sin θ ^ 2) * cosh_sq d
      - cos_sq_add_sin_sq θ) - ((Q d θ)⁻¹ * Q d θ + 1) * hI

/-- `P d θ` lies in direction θ (its spatial part is (sinh d / Q)·(cos θ, sin θ)), at the
distance r from O with cosh r = −⟨O, P⟩ = cosh d · cos θ / Q. -/
theorem P_polar (d θ : ℝ) :
    (P d θ).x = sinh d * (Q d θ)⁻¹ * cos θ ∧ (P d θ).y = sinh d * (Q d θ)⁻¹ * sin θ ∧
    -mf O (P d θ) = cosh d * cos θ * (Q d θ)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mf, O, P] <;> ring

set_option maxHeartbeats 1000000 in
/-- **Area of the right triangle O F P** (angle φ at O): the slices θ ∈ [0, φ] have area
cosh r(θ) − 1 = −⟨O, P d θ⟩ − 1 (`slice_area`), and in total
arcsin(sin φ · cosh d) − φ. -/
theorem triangle_area (d φ : ℝ) (hφ0 : 0 < φ) (hφ : φ ≤ π / 2)
    (hex : sin φ * cosh d < 1) :
    ∫ θ in (0:ℝ)..φ, (-mf O (P d θ) - 1) = arcsin (sin φ * cosh d) - φ := by
  have hC : 0 < cosh d := cosh_pos d
  -- on [0, φ]:  0 ≤ sin θ · cosh d < 1
  have hrange : ∀ θ ∈ Set.uIcc (0:ℝ) φ, 0 ≤ sin θ * cosh d ∧ sin θ * cosh d < 1 := by
    intro θ hθ
    rw [Set.uIcc_of_le hφ0.le] at hθ
    obtain ⟨h0, h1⟩ := hθ
    have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have hs1 : sin θ ≤ sin φ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hφ h1
    exact ⟨mul_nonneg hs0 hC.le, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs1 hC.le) hex⟩
  have hderiv : ∀ θ ∈ Set.uIcc (0:ℝ) φ,
      HasDerivAt (fun x => arcsin (sin x * cosh d) - x)
        (cos θ * cosh d / √(1 - (sin θ * cosh d) ^ 2) - 1) θ := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hrange θ hθ
    have hne1 : sin θ * cosh d ≠ -1 := ne_of_gt (by linarith)
    have hne2 : sin θ * cosh d ≠ 1 := h1.ne
    have hin : HasDerivAt (fun x => sin x * cosh d) (cos θ * cosh d) θ :=
      (hasDerivAt_sin θ).mul_const (cosh d)
    have hA : HasDerivAt arcsin (1 / √(1 - (sin θ * cosh d) ^ 2)) (sin θ * cosh d) :=
      hasDerivAt_arcsin hne1 hne2
    have harc : HasDerivAt (arcsin ∘ fun x => sin x * cosh d)
        (1 / √(1 - (sin θ * cosh d) ^ 2) * (cos θ * cosh d)) θ :=
      HasDerivAt.comp θ hA hin
    have hF : HasDerivAt (fun x => arcsin (sin x * cosh d) - x)
        (1 / √(1 - (sin θ * cosh d) ^ 2) * (cos θ * cosh d) - 1) θ :=
      harc.sub (hasDerivAt_id' θ)
    have heq : cos θ * cosh d / √(1 - (sin θ * cosh d) ^ 2) - 1
        = 1 / √(1 - (sin θ * cosh d) ^ 2) * (cos θ * cosh d) - 1 := by ring
    rw [heq]
    exact hF
  have hnum : Continuous (fun θ : ℝ => cos θ * cosh d) :=
    continuous_cos.mul continuous_const
  have hden : Continuous (fun θ : ℝ => √(1 - (sin θ * cosh d) ^ 2)) :=
    (continuous_const.sub ((continuous_sin.mul continuous_const).pow 2)).sqrt
  have hden0 : ∀ θ ∈ Set.uIcc (0:ℝ) φ, √(1 - (sin θ * cosh d) ^ 2) ≠ 0 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hrange θ hθ
    apply Real.sqrt_ne_zero'.mpr
    nlinarith
  have hcont : ContinuousOn (fun θ => cos θ * cosh d / √(1 - (sin θ * cosh d) ^ 2) - 1)
      (Set.uIcc (0:ℝ) φ) :=
    (hnum.continuousOn.div hden.continuousOn hden0).sub continuousOn_const
  have hfun : (fun θ => -mf O (P d θ) - 1)
      = (fun θ => cos θ * cosh d / √(1 - (sin θ * cosh d) ^ 2) - 1) := by
    funext θ; simp only [mf, O, P, Q]; ring
  rw [hfun, integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [sin_zero, zero_mul, arcsin_zero, sub_zero]

/-- **§43: Δ = z i²** (i = 1) for the right triangle O F P: if β ∈ [0, π] is the angle at P,
so that cos β = cosh d · sin φ (§31 II), the area equals the defect π − (φ + π/2 + β). -/
theorem sec43 (d φ β : ℝ) (hφ0 : 0 < φ) (hφ : φ ≤ π / 2) (hex : sin φ * cosh d < 1)
    (hβ0 : 0 ≤ β) (hβπ : β ≤ π) (hβ : cos β = cosh d * sin φ) :
    ∫ θ in (0:ℝ)..φ, (-mf O (P d θ) - 1) = π - (φ + π / 2 + β) := by
  rw [triangle_area d φ hφ0 hφ hex]
  have h : arcsin (sin φ * cosh d) = π / 2 - β := by
    rw [arcsin_eq_pi_div_two_sub_arccos, show sin φ * cosh d = cos β by rw [hβ]; ring,
      arccos_cos hβ0 hβπ]
  linarith

/-! ## 4. Squaring the circle -/

/-- The golden ratio (1 + √5)/2. -/
noncomputable def gold : ℝ := (1 + √5) / 2

theorem gold_pos : 0 < gold := by unfold gold; positivity

theorem gold_sq : gold ^ 2 = gold + 1 := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold gold; linear_combination h5 / 4

/-- **Squaring the circle in S** (i = 1): Bolyai's figure made of eight right triangles with
angles R, ½R, ¼R has area 8 · (π − (π/2 + π/4 + π/8)) = π, and the disc of radius
2·log((1 + √5)/2) also has area π(e^x − 2 + e^(−x)) = π. -/
theorem quadrature :
    8 * (π - (π / 2 + π / 4 + π / 8)) = π ∧
    π * (exp (2 * log gold) - 2 + exp (-(2 * log gold))) = π := by
  refine ⟨by ring, ?_⟩
  have hg := gold_pos
  have h2 : 2 * log gold = log (gold ^ 2) := by rw [Real.log_pow]; norm_num
  have hinv : (gold ^ 2)⁻¹ = 2 - gold := by
    have : (2 - gold) * gold ^ 2 = 1 := by linear_combination (1 - gold) * gold_sq
    exact (eq_inv_of_mul_eq_one_left this).symm
  rw [h2, exp_neg, exp_log (pow_pos hg 2), hinv, gold_sq]
  ring

end Bolyai.Sec43
