import Bolyai.Limit

/-!
# The sphere by triangles and by rings (§42 and §32, VI)

In `Excess` the size of the whole sphere was assumed, to fix the unit of area.  Here the unit is
fixed by small plots, as in the plane, and the surface p² : π of §32, VI is a consequence.

* `excess_half`: the excess of a triangle by two sides and the angle between them;
* `chord_law`: the chord by the angle at the centre, for Σ and S at once;
* `FlatSphere`: small right triangles have nearly the area ½dd′;
* `excess_flat`, `flat_unit`: the excess times (p/2π)² has this property, and no other area has it;
* `cap_limit`: n triangles around a pole, as n grows;
* `LFrame.bolyai_42_rings`: the areas by triangles and by rings agree.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The excess from two sides and the angle between them -/

section RealExcess

open Filter Topology

/-- **The excess of a triangle by two sides and their angle**: tan ½e = sin a sin b sin γ : (1 + cos a +
cos b + cos c).  x, y, z are the cosines of the sides, p, q, r their sines. -/
theorem excess_half {x y z p q r a b c : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (px : p ^ 2 = 1 - x ^ 2)
    (qy : q ^ 2 = 1 - y ^ 2) (rz : r ^ 2 = 1 - z ^ 2) (a0 : 0 < a) (a1 : a < Real.pi) (b0 : 0 < b)
    (b1 : b < Real.pi) (c0 : 0 < c) (c1 : c < Real.pi) (ha : x = y * z + q * r * Real.cos a)
    (hb : y = z * x + r * p * Real.cos b) (hc : z = x * y + p * q * Real.cos c) (D0 : 0 < 1 + x + y + z) :
    0 < a + b + c - Real.pi ∧ a + b + c - Real.pi < Real.pi ∧
      Real.sin ((a + b + c - Real.pi) / 2) * (1 + x + y + z) =
        Real.cos ((a + b + c - Real.pi) / 2) * (p * q * Real.sin c) := by
  have e0 := excess_pos hp hq hr px qy rz a0 b0 b1 c0 c1 ha hb hc
  have sa := Real.sin_pos_of_pos_of_lt_pi a0 a1
  have sb := Real.sin_pos_of_pos_of_lt_pi b0 b1
  have sc := Real.sin_pos_of_pos_of_lt_pi c0 c1
  have ia := Real.sin_sq_add_cos_sq a
  have ib := Real.sin_sq_add_cos_sq b
  have ic := Real.sin_sq_add_cos_sq c
  have ca : q * r * Real.cos a = x - y * z := by linarith
  have cb : r * p * Real.cos b = y - z * x := by linarith
  have cc : p * q * Real.cos c = z - x * y := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = p * q * Real.sin c := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have D1 : N ^ 2 = 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z := by
    have : N ^ 2 = p ^ 2 * q ^ 2 - (p * q * Real.cos c) ^ 2 := by
      rw [hN]; linear_combination p ^ 2 * q ^ 2 * ic
    rw [this, cc, px, qy]; ring
  have nb : r * p * Real.sin b = N := by
    refine (sq_eq_sq₀ (by positivity) N0.le).1 ?_
    have : (r * p * Real.sin b) ^ 2 = r ^ 2 * p ^ 2 - (r * p * Real.cos b) ^ 2 := by
      linear_combination r ^ 2 * p ^ 2 * ib
    rw [this, cb, px, rz, D1]; ring
  have na : q * r * Real.sin a = N := by
    refine (sq_eq_sq₀ (by positivity) N0.le).1 ?_
    have : (q * r * Real.sin a) ^ 2 = q ^ 2 * r ^ 2 - (q * r * Real.cos a) ^ 2 := by
      linear_combination q ^ 2 * r ^ 2 * ia
    rw [this, ca, qy, rz, D1]; ring
  -- the common factor
  have lt1 : ∀ {s t : ℝ}, 0 < s → s ^ 2 = 1 - t ^ 2 → 0 < 1 - t ∧ 0 < 1 + t := fun {s t} h e => by
    have h2 := pow_pos h 2
    rw [e] at h2
    have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one t).1 (by linarith))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  obtain ⟨x1, x2⟩ := lt1 hp px
  obtain ⟨y1, y2⟩ := lt1 hq qy
  obtain ⟨z1, z2⟩ := lt1 hr rz
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - x) * (1 - y) * (1 - z) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + x) * (1 + y) * (1 + z) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have K0 : 0 < K := by rw [hK]; positivity
  have pq : p ^ 2 * q ^ 2 * r ^ 2 = M * K := by rw [px, qy, rz, hM, hK]; ring
  obtain ⟨e, he⟩ : ∃ e, e = a + b + c - Real.pi := ⟨_, rfl⟩
  have ce : Real.cos e = -(Real.cos a * Real.cos b * Real.cos c - Real.sin a * Real.sin b * Real.cos c -
      Real.sin a * Real.cos b * Real.sin c - Real.cos a * Real.sin b * Real.sin c) := by
    rw [he, Real.cos_sub_pi, Real.cos_add, Real.cos_add, Real.sin_add]; ring
  have se : Real.sin e = -(Real.sin a * Real.cos b * Real.cos c + Real.cos a * Real.sin b * Real.cos c +
      Real.cos a * Real.cos b * Real.sin c - Real.sin a * Real.sin b * Real.sin c) := by
    rw [he, Real.sin_sub_pi, Real.sin_add, Real.cos_add, Real.sin_add]; ring
  have C : Real.cos e * K = (1 + x + y + z) ^ 2 - K := by
    refine mul_left_cancel₀ M0.ne' ?_
    have h1 : M * (Real.cos e * K) = -((q * r * Real.cos a) * (r * p * Real.cos b) * (p * q * Real.cos c) -
        (q * r * Real.sin a) * (r * p * Real.sin b) * (p * q * Real.cos c) -
        (q * r * Real.sin a) * (p * q * Real.sin c) * (r * p * Real.cos b) -
        (r * p * Real.sin b) * (p * q * Real.sin c) * (q * r * Real.cos a)) := by
      rw [show M * (Real.cos e * K) = Real.cos e * (M * K) by ring, ← pq, ce]; ring
    rw [h1, na, nb, ← hN, ca, cb, cc, hM, hK]
    linear_combination (x - y * z + (y - z * x) + (z - x * y)) * D1
  have S : Real.sin e * K = (1 + x + y + z) * N := by
    refine mul_left_cancel₀ M0.ne' ?_
    have h1 : M * (Real.sin e * K) = -((q * r * Real.sin a) * ((r * p * Real.cos b) * (p * q * Real.cos c)) +
        (r * p * Real.sin b) * ((q * r * Real.cos a) * (p * q * Real.cos c)) +
        (p * q * Real.sin c) * ((q * r * Real.cos a) * (r * p * Real.cos b)) -
        (q * r * Real.sin a) * (r * p * Real.sin b) * (p * q * Real.sin c)) := by
      rw [show M * (Real.sin e * K) = Real.sin e * (M * K) by ring, ← pq, se]; ring
    rw [h1, na, nb, ← hN, ca, cb, cc, hM]
    linear_combination N * D1
  have s0 : 0 < Real.sin e := by
    by_contra h; push Not at h
    have h1 := mul_nonpos_of_nonpos_of_nonneg h K0.le
    have h2 := mul_pos D0 N0
    linarith
  have e2 : 0 < e := by rw [he]; linarith
  have e1 : e < Real.pi := by
    by_contra h; push Not at h
    have h1 : 0 ≤ Real.sin (e - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [he]; linarith)
    rw [Real.sin_sub_pi] at h1; linarith
  rw [← he]
  have c2 : 0 < Real.cos (e / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨e2, e1, ?_⟩
  have d1 := Real.sin_two_mul (e / 2)
  have d2 := Real.cos_two_mul (e / 2)
  rw [show 2 * (e / 2) = e by ring] at d1 d2
  rw [d1] at S
  rw [d2] at C
  rw [← hN]
  refine mul_left_cancel₀ (show 2 * Real.cos (e / 2) * K ≠ 0 by positivity) ?_
  linear_combination (1 + x + y + z) * S - N * C

/-- **A small right triangle**: h = sin ½a, c = cos ½a for each leg, T = tan ½e, and d the chord. -/
theorem small_excess {ρ d d' g g' h h' c c' T e η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 10)
    (d0 : 0 < d) (d0' : 0 < d') (hg : g = ρ * h) (hg' : g' = ρ * h')
    (g1 : d / 2 ≤ g) (g1' : d' / 2 ≤ g') (g2 : g ≤ (1 + η) * (d / 2)) (g2' : g' ≤ (1 + η) * (d' / 2))
    (h0 : 0 < h) (h0' : 0 < h') (h1 : h ≤ η) (h1' : h' ≤ η) (c0 : 0 < c) (c0' : 0 < c')
    (hc : h ^ 2 + c ^ 2 = 1) (hc' : h' ^ 2 + c' ^ 2 = 1) (hT : T * (c * c') = h * h')
    (e1 : e / 2 ≤ T) (e2 : T ≤ 1 → T - T ^ 3 ≤ e / 2) :
    |ρ ^ 2 * e - d * d' / 2| ≤ 3 * η * (d * d' / 2) := by
  have cl : ∀ {h c : ℝ}, 0 < h → h ≤ η → 0 < c → h ^ 2 + c ^ 2 = 1 → 1 - η ^ 2 ≤ c ∧ c ≤ 1 :=
    fun {h c} h0 h1 c0 e => by
      have a := pow_le_pow_left₀ h0.le h1 2
      have b : c ≤ 1 := by
        by_contra k; push Not at k
        have := mul_lt_mul'' k k zero_le_one zero_le_one
        linarith [pow_pos h0 2, pow_two c]
      have := mul_le_mul_of_nonneg_left b c0.le
      exact ⟨by linarith [pow_two c], b⟩
  obtain ⟨a1, a2⟩ := cl h0 h1 c0 hc
  obtain ⟨b1, b2⟩ := cl h0' h1' c0' hc'
  have η2 : η ^ 2 ≤ η / 10 := by have := mul_le_mul_of_nonneg_left η1 η0.le; linarith [pow_two η]
  have k0 : 0 < 1 - η ^ 2 := by linarith
  have cc0 : 0 < c * c' := mul_pos c0 c0'
  have cc1 : c * c' ≤ 1 := by have := mul_le_mul a2 b2 c0'.le zero_le_one; linarith
  have cc2 : (1 - η ^ 2) * (1 - η ^ 2) ≤ c * c' := mul_le_mul a1 b1 k0.le c0.le
  have hh : 0 < h * h' := mul_pos h0 h0'
  have hh2 : h * h' ≤ η * η := mul_le_mul h1 h1' h0'.le η0.le
  have T0 : 0 < T := by
    by_contra k; push Not at k
    have := mul_nonpos_of_nonpos_of_nonneg k cc0.le; linarith
  have T1 : h * h' ≤ T := by have := mul_le_mul_of_nonneg_left cc1 T0.le; linarith
  have T2 : T * ((1 - η ^ 2) * (1 - η ^ 2)) ≤ h * h' := by
    have := mul_le_mul_of_nonneg_left cc2 T0.le; linarith
  have q1 : 9 / 10 ≤ (1 - η ^ 2) * (1 - η ^ 2) := by linarith [sq_nonneg (η ^ 2)]
  have T3 : T ≤ η := by
    have := mul_le_mul_of_nonneg_left q1 T0.le
    linarith [pow_two η]
  have u0 : 0 < d * d' / 2 := by positivity
  have r1 : d * d' / 2 ≤ 2 * (g * g') := by
    have := mul_le_mul g1 g1' (by positivity) (by linarith); linarith
  have r2 : 2 * (g * g') ≤ (1 + η) * (1 + η) * (d * d' / 2) := by
    have := mul_le_mul g2 g2' (by linarith) (by positivity); linarith
  have rr : ρ ^ 2 * (h * h') = g * g' := by rw [hg, hg']; ring
  have ρ2 := sq_nonneg ρ
  -- from above
  have up : ρ ^ 2 * e ≤ (1 + 3 * η) * (d * d' / 2) := by
    have s1 := mul_le_mul_of_nonneg_left T2 ρ2
    have s2 := mul_le_mul_of_nonneg_left e1 ρ2
    rw [rr] at s1
    have s3 : (ρ ^ 2 * T) * ((1 - η ^ 2) * (1 - η ^ 2)) * 2 ≤ (1 + η) * (1 + η) * (d * d' / 2) := by linarith
    have s4 : (1 + η) * (1 + η) ≤ (1 + 3 * η) * ((1 - η ^ 2) * (1 - η ^ 2)) := by
      have : 1 ≤ (1 + 3 * η) * ((1 - η) * (1 - η)) := by
        linarith [pow_pos η0 3, pow_two η]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (1 + η) * (1 + η) by positivity)
      linarith
    have s5 := mul_le_mul_of_nonneg_right s4 u0.le
    have s6 : 2 * (ρ ^ 2 * T) ≤ (1 + 3 * η) * (d * d' / 2) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < (1 - η ^ 2) * (1 - η ^ 2) by positivity)
      linarith
    linarith
  -- from below
  have low : (1 - η) * (d * d' / 2) ≤ ρ ^ 2 * e := by
    have s1 := e2 (by linarith)
    have t2 : T ^ 2 ≤ η := by
      have := mul_le_mul T3 T3 T0.le η0.le; linarith [pow_two T, pow_two η]
    have s2 : T * (1 - η) ≤ e / 2 := by
      have := mul_le_mul_of_nonneg_left t2 T0.le; linarith
    have s3 := mul_le_mul_of_nonneg_right T1 (show 0 ≤ 1 - η by linarith)
    have s4 := mul_le_mul_of_nonneg_left (_root_.le_trans s3 s2) ρ2
    have s5 := mul_le_mul_of_nonneg_right r1 (show 0 ≤ 1 - η by linarith)
    have s6 : ρ ^ 2 * (h * h' * (1 - η)) = g * g' * (1 - η) := by rw [← rr]; ring
    linarith
  have := mul_pos η0 u0
  rw [abs_le]; constructor <;> linarith

/-- n sin(c/n) → c. -/
theorem lim_sin {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (c / n)) atTop (𝓝 c) := by
  have cz : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop c
  have h := ((Real.continuous_cos.tendsto 0).comp cz).const_mul c
  rw [Real.cos_zero, mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 (c / 2)))] with n hn <;>
    have n1 : (1:ℝ) ≤ n := _root_.le_trans (le_max_left _ _) hn <;>
    have n0 : (0:ℝ) < n := by linarith
  · have a := mul_cos_le_sin (w := c / n) (by positivity) (by
      rw [div_le_iff₀ n0]; linarith [_root_.le_trans (le_max_right _ _) hn])
    have b := mul_le_mul_of_nonneg_left a n0.le
    rw [← mul_assoc, mul_div_cancel₀ _ n0.ne'] at b
    exact b
  · have b := mul_le_mul_of_nonneg_left (sin_le_self (w := c / n) (by positivity)) n0.le
    rwa [mul_div_cancel₀ _ n0.ne'] at b

/-- **n triangles around a pole**: with the legs u and the angles 2π : n at the pole, their excesses add up
to 2π(1 − cos u) in the limit. -/
theorem cap_limit {x s : ℝ} (hs : 0 < s) (sx : s ^ 2 = 1 - x ^ 2) {e : ℕ → ℝ}
    (he : ∀ n : ℕ, 4 ≤ n → 0 < e n ∧ e n < Real.pi ∧
      Real.sin (e n / 2) * (1 + x + x + (x * x + s * s * Real.cos (2 * Real.pi / n))) =
        Real.cos (e n / 2) * (s * s * Real.sin (2 * Real.pi / n))) :
    Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 (2 * Real.pi * (1 - x))) := by
  have pi0 := Real.pi_pos
  have x1 : 0 < 1 + x := by
    have h2 := pow_pos hs 2
    have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 (by linarith))
    linarith [this.1]
  have cz : Tendsto (fun n : ℕ => 2 * Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have lc := (Real.continuous_cos.tendsto 0).comp cz
  have ls := (Real.continuous_sin.tendsto 0).comp cz
  rw [Real.cos_zero] at lc
  rw [Real.sin_zero] at ls
  have lD : Tendsto (fun n : ℕ => 1 + x + x + (x * x + s * s * Real.cos (2 * Real.pi / n))) atTop
      (𝓝 (2 * (1 + x))) := by
    have := ((lc.const_mul (s * s)).const_add (x * x)).const_add (1 + x + x)
    rwa [show 1 + x + x + (x * x + s * s * 1) = 2 * (1 + x) by linarith [pow_two s, pow_two x]] at this
  -- y is the tangent of half the excess
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun n : ℕ => s * s * Real.sin (2 * Real.pi / n) /
    (1 + x + x + (x * x + s * s * Real.cos (2 * Real.pi / n))) := ⟨_, rfl⟩
  have ly : Tendsto y atTop (𝓝 0) := by
    have := (ls.const_mul (s * s)).div lD (by positivity)
    rw [mul_zero, zero_div] at this
    rw [hy]; exact this
  have lny : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * y n)) atTop (𝓝 (2 * Real.pi * (1 - x))) := by
    have := (((lim_sin (c := 2 * Real.pi) (by positivity)).const_mul (s * s)).div lD (by positivity)).const_mul 2
    rw [show 2 * (s * s * (2 * Real.pi) / (2 * (1 + x))) = 2 * Real.pi * (1 - x) by
      rw [show s * s = (1 - x) * (1 + x) by linarith [pow_two s, pow_two x]]; field_simp] at this
    refine this.congr fun n => ?_
    simp only [hy, Pi.div_apply]; ring
  have lw : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * y n) * (1 - y n ^ 2)) atTop (𝓝 (2 * Real.pi * (1 - x))) := by
    have := lny.mul ((ly.pow 2).const_sub 1)
    rwa [show 2 * Real.pi * (1 - x) * (1 - 0 ^ 2) = 2 * Real.pi * (1 - x) by ring] at this
  have key : ∀ n : ℕ, 4 ≤ n → 0 ≤ y n ∧ e n / 2 ≤ y n ∧ (y n ≤ 1 → y n - y n ^ 3 ≤ e n / 2) := fun n hn => by
    obtain ⟨e0, e1, h⟩ := he n hn
    have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
    have w0 : 0 < 2 * Real.pi / n := by positivity
    have w1 : 2 * Real.pi / n ≤ Real.pi / 2 := by
      rw [div_le_iff₀ (by linarith)]; have := mul_le_mul_of_nonneg_left n4 pi0.le; linarith
    have c0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * Real.pi / n) (by linarith) w1
    have s0 := Real.sin_nonneg_of_nonneg_of_le_pi w0.le (by linarith)
    have Dn : 0 < 1 + x + x + (x * x + s * s * Real.cos (2 * Real.pi / n)) := by
      have a := mul_pos x1 x1
      have b := mul_nonneg (mul_pos hs hs).le c0
      linarith
    have y0 : 0 ≤ y n := by rw [hy]; exact div_nonneg (mul_nonneg (mul_pos hs hs).le s0) Dn.le
    have k : Real.sin (e n / 2) = y n * Real.cos (e n / 2) := by
      rw [hy]; simp only; rw [div_mul_eq_mul_div, eq_div_iff Dn.ne', h]; ring
    exact ⟨y0, tan_est (by linarith) (by linarith) y0 k⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lw lny ?_ ?_
  · filter_upwards [eventually_ge_atTop 4, ly.eventually (gt_mem_nhds one_pos)] with n hn h1
    have := mul_le_mul_of_nonneg_left ((key n hn).2.2 h1.le) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have := mul_le_mul_of_nonneg_left (key n hn).2.1 (Nat.cast_nonneg (α := ℝ) n)
    linarith

end RealExcess

/-! ### Chords, and small triangles on the sphere -/

section SmallSph

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **The chord by the great circle**, for Σ and S at once: with p the circumference of the great circle,
g(xy) = (p/2π) sin ½θ for the angle θ at the centre, where g(d) is ½d in Σ and i sinh(d/2i) in S; in
the small g(d) is nearly ½d. -/
theorem chord_law (F : G.Frame) {O R : P} (hOR : O ≠ R) : ∃ g : ℝ → ℝ, (∀ d, 0 ≤ d → d / 2 ≤ g d) ∧
    (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ d, 0 ≤ d → d < δ → g d ≤ (1 + ε) * (d / 2)) ∧
    ∀ {X Y : P} {a : ℝ}, G.Cong O X O R → G.Cong O Y O R → ¬ G.Col O X Y → IsAng (G := G) X O Y a →
      g (F.len ax X Y) = LFrame.girth ax F O R / (2 * Real.pi) * Real.sin (Real.pi / 2 * a / 2) := by
  by_cases hS : G.SPar
  · obtain ⟨Φ0⟩ := aframe_exists ax
    obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Φ0.O Φ0.A0 Φ0.E0
    obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ
      (show ¬ (G.planeG P0 Q0).Col ⟨Φ0.O, h1⟩ ⟨Φ0.A0, h2⟩ ⟨Φ0.E0, h3⟩ from Φ0.nE)
    obtain ⟨i, hi, T⟩ := LFrame.trig_any ax hup hn F L hS
    have gv : LFrame.girth ax F O R = 2 * Real.pi * i * Real.sinh (F.len ax O R / i) := by
      unfold LFrame.girth
      rw [circ_value ax hup hn F hi (fun {_ _} hPQ {_ _ _} n => by
        obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
        obtain ⟨Φ⟩ := aframe_exists axT
        exact ⟨axT, h9, Φ, T hPQ n axT h9 Φ⟩) O R]
      refine ENNReal.toReal_ofReal ?_
      have := sinh_nn (div_nonneg (F.len_nonneg ax O R) hi.le)
      positivity
    refine ⟨fun d => i * Real.sinh (d / i / 2), fun d d0 => ?_, fun ε hε => ?_, fun {X Y a} eX eY n h => ?_⟩
    · have := mul_le_mul_of_nonneg_left (self_le_sinh (show 0 ≤ d / i / 2 by positivity)) hi.le
      rwa [show i * (d / i / 2) = d / 2 by field_simp] at this
    · refine ⟨2 * i * (ε / (1 + ε)), by positivity, fun d d0 hd => ?_⟩
      have y0 : 0 ≤ d / i / 2 := by positivity
      have c := cosh_near hε y0 (by rw [div_div, div_le_iff₀ (by positivity)]; linarith)
      have a := _root_.le_trans (sinh_le_mul_cosh y0) (mul_le_mul_of_nonneg_left c y0)
      have b := mul_le_mul_of_nonneg_left a hi.le
      rwa [show i * (d / i / 2 * (1 + ε)) = (1 + ε) * (d / 2) by field_simp] at b
    · obtain ⟨P1, Q1, hP1, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h
      subst ex eo ey
      obtain ⟨t, hT⟩ := T hP1 n axT h9 Φ
      have k := iso_chord axT h9 Φ t hT (A := o) (X := x) (Y := y) (r := F.len ax o.1 R)
        (fun k => n (by have k' : G.Col x.1 o.1 y.1 := k; cp ax k')) (F.len_cong ax eX) (F.len_cong ax eY)
      change i * Real.sinh (F.len ax x.1 y.1 / i / 2) = _
      rw [k, gv, e]; field_simp
  · have g0 := (LFrame.bolyai_32_sigma ax hup hn hS F).1 O R
    refine ⟨fun d => d / 2, fun d _ => le_rfl, fun ε hε => ⟨1, one_pos, fun d d0 _ => ?_⟩,
      fun {X Y a} eX eY n h => ?_⟩
    · have := mul_nonneg hε.le (show 0 ≤ d / 2 by positivity)
      linarith
    · obtain ⟨P1, Q1, hP1, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h
      subst ex eo ey
      have k : F.len ax x.1 y.1 = _ := chord_len axT h9 Φ (LFrame.plane_isLen ax F)
        (fun h => hS (LFrame.S_of_plane ax hup hP1 h)) (A := o) (X := x) (Y := y) (r := F.len ax o.1 R)
        (fun k => n (by have k' : G.Col x.1 o.1 y.1 := k; cp ax k')) (F.len_cong ax eX) (F.len_cong ax eY)
      simp only
      rw [k, g0, e]; field_simp

/-- A right angle of space is measured by 1. -/
theorem isAng_right {X O Y : P} (n : ¬ G.Col O X Y) (p : G.Per X O Y) : IsAng (G := G) X O Y 1 := by
  obtain ⟨P0, Q0, hPQ, hX, hO, hY⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X O Y
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨X, hX⟩ ⟨Y, hY⟩ from n)
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨h1, h2, -⟩ := ncne ax n
  exact ⟨P0, Q0, hPQ, axT, h9, Φ, ⟨X, hX⟩, ⟨O, hO⟩, ⟨Y, hY⟩, rfl, rfl, rfl,
    (ang_right axT h9 Φ (X := ⟨X, hX⟩) (Y := ⟨O, hO⟩) (Z := ⟨Y, hY⟩) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
      (fun e => h1 (congrArg Subtype.val e).symm) (fun e => h2 (congrArg Subtype.val e).symm)).symm⟩

variable {f : P → P → ℝ} (pf : PrLen G f)
include pf

/-- **The excess of abc by the sides ca, cb and the angle at c.** -/
theorem tri_half {O A B C : P} {a b c x y : ℝ} (h : Solid4 G O A B C) (ha : IsDih G O A B C a)
    (hb : IsDih G O B C A b) (hc : IsDih G O C A B c) (hx : IsAng (G := G) B O C x)
    (hy : IsAng (G := G) C O A y)
    (D0 : 0 < 1 + Real.cos (Real.pi / 2 * x) + Real.cos (Real.pi / 2 * y) +
      (Real.cos (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * y) +
        Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi / 2 * y) * Real.cos (Real.pi / 2 * c))) :
    0 < Real.pi / 2 * (a + b + c - 2) ∧ Real.pi / 2 * (a + b + c - 2) < Real.pi ∧
      Real.sin (Real.pi / 2 * (a + b + c - 2) / 2) *
        (1 + Real.cos (Real.pi / 2 * x) + Real.cos (Real.pi / 2 * y) +
          (Real.cos (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * y) +
            Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi / 2 * y) * Real.cos (Real.pi / 2 * c))) =
      Real.cos (Real.pi / 2 * (a + b + c - 2) / 2) *
        (Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi / 2 * y) * Real.sin (Real.pi / 2 * c)) := by
  have hB := h.swap12.swap23
  have hC := h.swap23.swap12
  have n1 := hB.ncol ax hn
  have n2 := hC.ncol ax hn
  have n3 := h.ncol ax hn
  obtain ⟨z, hz⟩ := isAng_exists ax hup hn n3
  have k1 := sphere_cos ax hup hn pf h hx (isAng_comm ax n2 hy) hz ha
  have k2 := sphere_cos ax hup hn pf hB hy (isAng_comm ax n3 hz) hx hb
  have k3 := sphere_cos ax hup hn pf hC hz (isAng_comm ax n1 hx) hy hc
  have pi0 := half_pos Real.pi_pos
  have r : ∀ {x : ℝ}, 0 < x ∧ x < 2 → 0 < Real.pi / 2 * x ∧ Real.pi / 2 * x < Real.pi := fun h =>
    ⟨mul_pos pi0 h.1, by linarith [mul_lt_mul_of_pos_left h.2 pi0]⟩
  have sp : ∀ {x : ℝ}, 0 < x ∧ x < 2 → 0 < Real.sin (Real.pi / 2 * x) := fun h =>
    Real.sin_pos_of_pos_of_lt_pi (r h).1 (r h).2
  have ra := r (dih_range ax hup hn pf h ha)
  have rb := r (dih_range ax hup hn pf hB hb)
  have rc := r (dih_range ax hup hn pf hC hc)
  have k := excess_half (sp (isAng_pr ax pf n1 hx).2) (sp (isAng_pr ax pf n2 hy).2)
    (sp (isAng_pr ax pf n3 hz).2) (Real.sin_sq _) (Real.sin_sq _) (Real.sin_sq _) ra.1 ra.2 rb.1 rb.2
    rc.1 rc.2 k1 k2 k3 (by rw [k3]; exact D0)
  rw [k3, show Real.pi / 2 * a + Real.pi / 2 * b + Real.pi / 2 * c - Real.pi =
    Real.pi / 2 * (a + b + c - 2) by ring] at k
  exact k

omit ax hup hn pf in
/-- **The unit of area on the sphere, fixed in the small**: right triangles with small legs, of the chords
d, d′, have the area ½dd′, up to any relative error, as in the plane (`FlatSmall`). -/
def FlatSphere (T : Tarski P) (O R : P) (l : P → P → ℝ) (μ : P → P → P → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : P}, SphTri T O R A B C → IsDih T O C A B 1 →
    l B C < δ → l A C < δ → |μ A B C - l B C * l A C / 2| ≤ ε * (l B C * l A C / 2)

/-- **The excess times (p/2π)² is flat in the small.** -/
theorem excess_flat (F : G.Frame) {O R : P} (hOR : O ≠ R) : FlatSphere G O R (F.len ax)
    (fun A B C => LFrame.girth ax F O R ^ 2 / (8 * Real.pi) * excess G O A B C) := by
  have pi0 := Real.pi_pos
  obtain ⟨g, g1, g2, g3⟩ := chord_law ax hup hn F hOR
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = LFrame.girth ax F O R / (2 * Real.pi) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := girth_pos ax hup hn F hOR; positivity
  intro ε hε
  obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ 3 * η ≤ ε :=
    ⟨min (1 / 10) (ε / 3), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 10) (ε / 3)]⟩
  obtain ⟨δ, d0, H⟩ := g2 η η0
  refine ⟨min δ (ρ * η), by positivity, fun {A B C} t hc h1 h2 => ?_⟩
  obtain ⟨a, b, c, ha, hb, hc', e⟩ := excess_spec ax hup hn pf t.solid
  have ec := dih_unique ax hup hn pf t.solid.swap23.swap12 hc' hc
  subst ec
  have n1 := t.solid.swap12.swap23.ncol ax hn
  have n2 := t.solid.swap23.swap12.ncol ax hn
  obtain ⟨x, hx⟩ := isAng_exists ax hup hn n1
  obtain ⟨y, hy⟩ := isAng_exists ax hup hn n2
  obtain ⟨-, x0, x2⟩ := isAng_pr ax pf n1 hx
  obtain ⟨-, y0, y2⟩ := isAng_pr ax pf n2 hy
  have gx := g3 t.b t.c n1 hx
  have gy := g3 t.c t.a n2 hy
  rw [← hρ] at gx gy
  rw [F.len_comm ax C A] at gy
  have dx := F.len_pos ax (ncne ax n1).2.2
  have dy := F.len_pos ax (ncne ax (fun k => n2 (by cp ax k) : ¬ G.Col O A C)).2.2
  -- the half sides
  have half : ∀ {x : ℝ}, 0 < x → x < 2 → 0 < Real.sin (Real.pi / 2 * x / 2) ∧ 0 < Real.cos (Real.pi / 2 * x / 2) ∧
      Real.sin (Real.pi / 2 * x) = 2 * Real.sin (Real.pi / 2 * x / 2) * Real.cos (Real.pi / 2 * x / 2) ∧
      1 + Real.cos (Real.pi / 2 * x) = 2 * Real.cos (Real.pi / 2 * x / 2) ^ 2 := fun {x} h1 h2 => by
    have a := mul_pos (half_pos pi0) h1
    have b := mul_lt_mul_of_pos_left h2 (half_pos pi0)
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [← Real.sin_two_mul]; ring_nf
    · have := Real.cos_two_mul (Real.pi / 2 * x / 2)
      rw [show 2 * (Real.pi / 2 * x / 2) = Real.pi / 2 * x by ring] at this
      linarith
  obtain ⟨p1, p2, p3, p4⟩ := half x0 x2
  obtain ⟨q1, q2, q3, q4⟩ := half y0 y2
  have T := tri_half ax hup hn pf t.solid ha hb hc hx hy (by
    rw [mul_one, Real.cos_pi_div_two, mul_zero, add_zero]
    have := mul_pos (show 0 < 1 + Real.cos (Real.pi / 2 * x) by rw [p4]; positivity)
      (show 0 < 1 + Real.cos (Real.pi / 2 * y) by rw [q4]; positivity)
    linarith)
  rw [← e] at T
  obtain ⟨E0, E1, T⟩ := T
  rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero, mul_one,
    show 1 + Real.cos (Real.pi / 2 * x) + Real.cos (Real.pi / 2 * y) +
      Real.cos (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * y) =
      (1 + Real.cos (Real.pi / 2 * x)) * (1 + Real.cos (Real.pi / 2 * y)) by ring, p4, q4, p3, q3] at T
  obtain ⟨l1, l2⟩ := lt_min_iff.1 h1
  obtain ⟨l3, l4⟩ := lt_min_iff.1 h2
  have small : ∀ {d s : ℝ}, 0 < d → d < δ → d < ρ * η → g d = ρ * s → s ≤ η := fun {d s} h0 h1 h2 h3 => by
    have a := H _ h0.le h1
    have b := mul_le_mul_of_nonneg_right η1 h0.le
    exact le_of_mul_le_mul_left (by linarith) ρ0
  have est := tan_est (b := Real.pi / 2 * excess G O A B C / 2)
    (y := Real.sin (Real.pi / 2 * x / 2) * Real.sin (Real.pi / 2 * y / 2) /
      (Real.cos (Real.pi / 2 * x / 2) * Real.cos (Real.pi / 2 * y / 2)))
    (by linarith) (by linarith) (by positivity) (by
      refine ((eq_div_iff (by positivity)).2 ?_).trans (div_mul_eq_mul_div _ _ _).symm
      refine mul_left_cancel₀ (show 4 * (Real.cos (Real.pi / 2 * x / 2) * Real.cos (Real.pi / 2 * y / 2)) ≠ 0 by
        positivity) ?_
      linear_combination T)
  have r := small_excess (ρ := ρ) η0 η1 dx dy gx gy (g1 _ dx.le) (g1 _ dy.le) (H _ dx.le l1) (H _ dy.le l3)
    p1 q1 (small dx l1 l2 gx) (small dy l3 l4 gy) p2 q2 (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
    (div_mul_cancel₀ _ (by positivity)) est.1 est.2
  have ek : ρ ^ 2 * (Real.pi / 2 * excess G O A B C) =
      LFrame.girth ax F O R ^ 2 / (8 * Real.pi) * excess G O A B C := by rw [hρ]; field_simp; ring
  rw [ek] at r
  exact _root_.le_trans r (mul_le_mul_of_nonneg_right η2 (by positivity))

/-- **There are right triangles as small as we please.** -/
theorem small_sph (F : G.Frame) {O R : P} (hOR : O ≠ R) {δ : ℝ} (hδ : 0 < δ) : ∃ A B C, SphTri G O R A B C ∧
    IsDih G O C A B 1 ∧ F.len ax B C < δ ∧ F.len ax A C < δ := by
  have pi0 := Real.pi_pos
  obtain ⟨g, g1, -, g3⟩ := chord_law ax hup hn F hOR
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = LFrame.girth ax F O R / (2 * Real.pi) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := girth_pos ax hup hn F hOR; positivity
  obtain ⟨C, U, V, q⟩ := quarter_exists ax hup hn pf hOR one_pos one_lt_two
  have nU := q.tri.solid.ncol ax hn
  have nUV := q.tri.solid.swap12.swap23.ncol ax hn
  -- u and v are at right angles as well
  have pUV : G.Per U O V := per_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (conga_of_isAng ax pf nU nUV (isAng_right ax hup hn nU q.pU) q.ang) q.pU
  obtain ⟨a, a0, a1, a2⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ρ * Real.pi * a < δ := by
    refine ⟨min (1 / 2) (δ / (2 * (ρ * Real.pi))), by positivity,
      _root_.lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have := min_le_right (1 / 2) (δ / (2 * (ρ * Real.pi)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have cut : ∀ {U V : P}, SphTri G O R C U V → G.Per C O U → G.Per C O V → G.Per U O V →
      ∃ A, OnArc G O C U A ∧ G.Cong O A O R ∧ IsAng (G := G) C O A a := fun {U V} t p1 p2 p3 => by
    have q' : Quarter G O R V C U (a + (1 - a)) := ⟨t.swap23.swap12, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2, per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p3, by
      rw [add_sub_cancel]; exact isAng_right ax hup hn (t.solid.ncol ax hn) p1⟩
    obtain ⟨A, s, r, -⟩ := quarter_cut ax hup hn pf q' a0 (by linarith)
    exact ⟨A, s, r.tri.c, r.ang⟩
  obtain ⟨A, sA, eA, iA⟩ := cut q.tri q.pU q.pV pUV
  obtain ⟨B, sB, eB, iB⟩ := cut q.tri.swap23 q.pV q.pU (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pUV)
  have t1 : Solid4 G O V C A := q.tri.solid.swap23.swap12.arc ax sA
  have t2 : Solid4 G O A C B := t1.swap12.swap23.swap12.arc ax sB
  have oA : G.OS O C U A := arc_side ax hup hn pf q.tri.solid.swap23.swap12 sA
  have oB : G.OS O C V B := arc_side ax hup hn pf q.tri.solid.swap12 sB
  have len : ∀ {X : P}, G.Cong O X O R → ¬ G.Col O C X → IsAng (G := G) C O X a → F.len ax X C < δ :=
    fun {X} eX n h => by
      have k := g3 q.tri.a eX n h
      have k1 := g1 _ (F.len_nonneg ax C X)
      have k2 := mul_le_mul_of_nonneg_left (sin_le_self (show 0 ≤ Real.pi / 2 * a / 2 by positivity)) ρ0.le
      rw [k, ← hρ] at k1
      rw [F.len_comm ax]
      have := mul_pos (mul_pos ρ0 pi0) a0
      linarith
  refine ⟨A, B, C, ⟨eA, eB, q.tri.a, t2.swap23⟩, dih_side ax oA oB (q.dih ax hup hn), len eB ?_ iB, len eA ?_ iA⟩
  · obtain ⟨_, -, t⟩ := oB; exact t.1
  · obtain ⟨_, -, t⟩ := oA; exact t.1

omit pf in
/-- **The rule for small plots gives the unit of area on the sphere**: Δ = ep² : 4π², with nothing assumed
about the whole surface. -/
theorem flat_unit (F : G.Frame) {O R : P} (hOR : O ≠ R) {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (hf : FlatSphere G O R (F.len ax) μ) {A B C : P} {a b c : ℝ} (t : SphTri G O R A B C)
    (ha : IsDih G O A B C a) (hb : IsDih G O B C A b) (hc : IsDih G O C A B c) :
    μ A B C = LFrame.girth ax F O R ^ 2 / (8 * Real.pi) * (a + b + c - 2) := by
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  obtain ⟨k, k0, K, -⟩ := sph_excess ax hup hn pf hOR hμ
  obtain ⟨q, hq⟩ : ∃ q, q = LFrame.girth ax F O R ^ 2 / (8 * Real.pi) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; have := girth_pos ax hup hn F hOR; positivity
  rw [K t ha hb hc, ← hq]
  suffices h : k = q by rw [h]
  refine eq_of_near q0 fun ε hε hε1 => ?_
  obtain ⟨δ1, d1, H1⟩ := hf ε hε
  obtain ⟨δ2, d2, H2⟩ := excess_flat ax hup hn pf F hOR ε hε
  obtain ⟨A, B, C, t, r, l1, l2⟩ := small_sph ax hup hn pf F hOR (lt_min d1 d2)
  have e1 := H1 t r (lt_min_iff.1 l1).1 (lt_min_iff.1 l2).1
  have e2 := H2 t r (lt_min_iff.1 l1).2 (lt_min_iff.1 l2).2
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf t.solid
  have s0 := excess_gt ax hup hn pf t.solid
  simp only at e2
  rw [K t ha hb hc, ← e] at e1
  rw [← hq] at e2
  obtain ⟨s, hs⟩ : ∃ s, s = excess G O A B C := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = F.len ax B C * F.len ax A C / 2 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by
    rw [hv]; have := F.len_nonneg ax B C; have := F.len_nonneg ax A C; positivity
  rw [← hs, ← hv] at e1 e2
  rw [← hs] at s0
  have v1 : v ≤ 2 * (q * s) := by
    have := mul_le_mul_of_nonneg_right hε1 v0
    linarith [(abs_le.1 e2).1]
  have v2 := mul_le_mul_of_nonneg_left v1 hε.le
  have h : |k - q| * s ≤ 10 * ε * q * s := by
    rw [← abs_of_pos s0, ← abs_mul, abs_of_pos s0, show (k - q) * s = (k * s - v) - (q * s - v) by ring]
    have := mul_pos (mul_pos hε q0) s0
    linarith [abs_sub (k * s - v) (q * s - v)]
  exact le_of_mul_le_mul_right h s0

end SmallSph

/-! ### The rings of §32 VI and the triangles -/

section Pole

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {f : P → P → ℝ} (pf : PrLen G f)
include ax hup hn pf

/-- Around a pole there are triangles with any equal legs u and any angle. -/
theorem pole_exists {O R : P} (hOR : O ≠ R) {u w : ℝ} (u0 : 0 < u) (u2 : u < 2) (w0 : 0 < w) (w2 : w < 2) :
    ∃ Z X Y, SphTri G O R Z X Y ∧ IsAng (G := G) Z O X u ∧ IsAng (G := G) Z O Y u ∧ IsDih G O Z X Y w := by
  obtain ⟨Z, U, V, q⟩ := quarter_exists ax hup hn pf hOR w0 w2
  obtain ⟨Z1, U1, V1, q1⟩ := quarter_exists ax hup hn pf hOR u0 u2
  have nU := q.tri.solid.ncol ax hn
  have nV := q.tri.solid.swap23.ncol ax hn
  have n1 := q1.tri.solid.swap12.swap23.ncol ax hn
  have hOZ := (ncne ax nU).1
  -- a point at the angle u from z on the half circle through a given point
  have at_u : ∀ {U : P}, ¬ G.Col O Z U → ∃ X, G.Cong O X O R ∧ G.OS O Z U X ∧ IsAng (G := G) Z O X u :=
    fun {U} n => by
      obtain ⟨X0, g, os⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := U1) (B := O) (C := V1) (D := Z) (E := O) (Pp := U) n1 hOZ.symm n
      have n0 : ¬ G.Col O Z X0 := by obtain ⟨_, t, -⟩ := os; exact t.1
      obtain ⟨X, o, e⟩ := LFrame.ray_pt ax (ncne ax n0).2.1.symm hOR
      have os' : G.OS O Z U X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm os) (cll ax _ _) (out_symm o)
      have nX : ¬ G.Col O Z X := by obtain ⟨_, -, t⟩ := os'; exact t.1
      have g' := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax g.1) (orefl ax g.2.1) (orefl ax hOZ.symm) o
      obtain ⟨b, hb⟩ := isAng_exists ax hup hn nX
      exact ⟨X, e, os', isAng_conga ax pf n1 nX g' q1.ang hb ▸ hb⟩
  obtain ⟨X, eX, oX, aX⟩ := at_u nU
  obtain ⟨Y, eY, oY, aY⟩ := at_u nV
  exact ⟨Z, X, Y, ⟨q.tri.a, eX, eY, fun ⟨P0, Q0, a, b, c, d, e⟩ => q.tri.solid
    ⟨P0, Q0, a, b, c, os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOZ b c d oX, os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOZ b c e oY⟩⟩, aX, aY,
    dih_side ax oX oY (q.dih ax hup hn)⟩

end Pole

namespace LFrame

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **The area of the sphere by triangles (§42) and by rings (§32, VI) is the same**, in absolute space.
The sphere is about o through r, p the circumference of its great circle.  Areas of spherical triangles
are taken by their properties (`IsSphArea`), and the unit by the rule for small plots (`FlatSphere`):
small right triangles have nearly half the product of their legs.  Nothing is assumed about the whole
surface.
1. There is such an area.
2. It is ep² : 4π² for the excess e of the angles over 2R; in particular (z/2π)·(p²/2π) for two right
   angles and the third angle z.
3. The eight triangles of three great circles make p² : π, which is the area of the whole sphere by rings.
4. For every segment of the sphere, of the angle u < π from its pole z: the n triangles zxy with the legs
   u and the angles 4R : n at z, which close around the pole, have together an area that tends to the
   area of the segment by rings, (1 − cos u) p² : 2π, as n grows; and such triangles exist. -/
theorem bolyai_42_rings {O R : P} (hOR : O ≠ R) :
    (∃ μ, IsSphArea G O R μ ∧ FlatSphere G O R ((L.amFrame ax).len ax) μ) ∧
    ∀ {μ : P → P → P → ℝ}, IsSphArea G O R μ → FlatSphere G O R ((L.amFrame ax).len ax) μ →
      (∀ {A B C : P} {a b c : ℝ}, SphTri G O R A B C →
        IsDih G O A B C a → IsDih G O B C A b → IsDih G O C A B c →
        (∀ {e : ℝ}, e = Real.pi / 2 * (a + b + c - 2) →
          μ A B C = e * girth ax (L.amFrame ax) O R ^ 2 / (4 * Real.pi ^ 2)) ∧
        ∀ {z : ℝ}, z = Real.pi / 2 * a → b = 1 → c = 1 →
          μ A B C = z / (2 * Real.pi) * (girth ax (L.amFrame ax) O R ^ 2 / (2 * Real.pi))) ∧
      -- the rings, in any plane through the centre
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
        (Φ : (G.planeG P0 Q0).AFrame)
        {l o : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
        (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1)
        (_ : o = fun X Y => girth ax (L.amFrame ax) X.1 Y.1)
        {A U N : {X : P // G.Cong X P0 X Q0}}, A.1 = O → ¬ (G.planeG P0 Q0).Col A U N →
        ∀ {B : ℝ → ℝ → ℝ},
          SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N ((L.amFrame ax).len ax O R) B →
          (∀ {A A' B1 B1' C C' : P}, SphTri G O R A B1 C → G.Midpoint O A A' → G.Midpoint O B1 B1' →
            G.Midpoint O C C' → eight μ A A' B1 B1' C C' = B 0 Real.pi ∧
              eight μ A A' B1 B1' C C' = girth ax (L.amFrame ax) O R ^ 2 / Real.pi) ∧
          ∀ {u : ℝ}, 0 < u → u < Real.pi →
            (∀ n : ℕ, 3 ≤ n → ∃ Z X Y, SphTri G O R Z X Y ∧ IsAng (G := G) Z O X (u / (Real.pi / 2)) ∧
              IsAng (G := G) Z O Y (u / (Real.pi / 2)) ∧ IsDih G O Z X Y (4 / n)) ∧
            ∀ {Z X Y : ℕ → P}, (∀ n : ℕ, 3 ≤ n → SphTri G O R (Z n) (X n) (Y n) ∧
              IsAng (G := G) (Z n) O (X n) (u / (Real.pi / 2)) ∧
              IsAng (G := G) (Z n) O (Y n) (u / (Real.pi / 2)) ∧ IsDih G O (Z n) (X n) (Y n) (4 / n)) →
              Tendsto (fun n : ℕ => (n : ℝ) * μ (Z n) (X n) (Y n)) atTop (𝓝 (B 0 u)) := by
  have pi0 := Real.pi_pos
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  have p0 := girth_pos ax hup hn (L.amFrame ax) hOR
  refine ⟨⟨_, excess_area ax hup hn pf (by positivity), excess_flat ax hup hn pf (L.amFrame ax) hOR⟩,
    fun {μ} hμ hf => ?_⟩
  have unit := fun {A B C : P} {a b c : ℝ} => flat_unit ax hup hn (L.amFrame ax) hOR hμ hf
    (A := A) (B := B) (C := C) (a := a) (b := b) (c := c)
  refine ⟨fun {A B C a b c} t ha hb hc => ⟨fun {e} he => ?_, fun {z} hz b1 c1 => ?_⟩,
    fun {P0 Q0} hPQ axT h9 Φ {l o} hl ho {A U N} hA n {B} b => ?_⟩
  · rw [unit t ha hb hc, he]; field_simp; ring
  · rw [unit t ha hb hc, hz, b1, c1]; field_simp; ring
  -- the rings
  obtain ⟨i, hi, -, -, H⟩ := L.bolyai_32_absolute ax hup hn
  have hx := (L.amFrame ax).len_nonneg ax O R
  obtain ⟨F0, hF0⟩ : ∃ F0 : {X : P // G.Cong X P0 X Q0}, l A F0 = (L.amFrame ax).len ax O R := by
    obtain ⟨X, -, e⟩ := slay axT (plane_isLen ax (L.amFrame ax)) (ncne axT n).1
      ((L.amFrame ax).len_pos ax hOR)
    exact ⟨X, by rw [hl]; exact e⟩
  obtain ⟨v1, v2⟩ := (((H hPQ axT h9 Φ hl ho).2.2.2 n).1 hx).2 b hF0
  have oF : o A F0 = girth ax (L.amFrame ax) O R := by
    rw [ho]
    refine girth_congr ax _ (((L.amFrame ax).cong_iff_len_eq ax).2 ?_)
    rw [← hF0, hl]
  rw [oF] at v1 v2
  refine ⟨fun {A A' B1 B1' C C'} t mA mB mC => ?_, fun {u} u0 u1 => ⟨fun n hn3 => ?_, fun {Z X Y} h => ?_⟩⟩
  · obtain ⟨k, -, K, W⟩ := sph_excess ax hup hn pf hOR hμ
    obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf t.solid
    have g := excess_gt ax hup hn pf t.solid
    have q := (K t ha hb hc).symm.trans (unit t ha hb hc)
    rw [← e] at q
    have w : eight μ A A' B1 B1' C C' = girth ax (L.amFrame ax) O R ^ 2 / Real.pi := by
      rw [W t mA mB mC, mul_right_cancel₀ g.ne' q]; field_simp
    exact ⟨by rw [w, v2], w⟩
  · have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn3
    refine pole_exists ax hup hn pf hOR (by positivity) ?_ (by positivity) ?_
    · rw [div_lt_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  · have eu : Real.pi / 2 * (u / (Real.pi / 2)) = u := by field_simp
    have s0 := Real.sin_pos_of_pos_of_lt_pi u0 u1
    have ex : ∀ n : ℕ, ∃ e : ℝ, 3 ≤ n → e = Real.pi / 2 * excess G O (Z n) (X n) (Y n) := fun n => ⟨_, fun _ => rfl⟩
    choose e he using ex
    have lim := cap_limit (x := Real.cos u) (e := e) s0 (Real.sin_sq u) (fun n hn4 => by
      have hn3 : 3 ≤ n := by omega
      obtain ⟨t, h1, h2, h3⟩ := h n hn3
      have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn4
      have h2' := h2
      obtain ⟨a, b, c, ha, hb, hc, ee⟩ := excess_spec ax hup hn pf t.solid
      have ea := dih_unique ax hup hn pf t.solid ha h3
      have t' := t.solid.swap12.swap23
      have ew : Real.pi / 2 * (4 / (n:ℝ)) = 2 * Real.pi / n := by ring
      have c0 : 0 ≤ Real.cos (2 * Real.pi / n) := by
        refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
        · have : 0 < 2 * Real.pi / n := by positivity
          linarith
        · rw [div_le_iff₀ (by linarith)]; have := mul_le_mul_of_nonneg_left n4 pi0.le; linarith
      have x1 : 0 < 1 + Real.cos u := by
        have h2 := pow_pos s0 2
        rw [Real.sin_sq] at h2
        have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (Real.cos u)).1 (by linarith))
        linarith [this.1]
      -- the pole is the third vertex
      have T := tri_half ax hup hn pf t' hb hc ha (isAng_comm ax (t.solid.swap23.ncol ax hn) h2) h1 (by
        rw [eu, ea, ew]
        have a1 := mul_pos x1 x1
        have a2 := mul_nonneg (mul_pos s0 s0).le c0
        linarith)
      rw [eu, ea, ew, show b + c + 4 / (n:ℝ) - 2 = excess G O (Z n) (X n) (Y n) by rw [ee, ea]; ring,
        ← he n hn3] at T
      exact T)
    rw [v1 u0 u1.le]
    have r := lim.const_mul (girth ax (L.amFrame ax) O R ^ 2 / (4 * Real.pi ^ 2))
    rw [show girth ax (L.amFrame ax) O R ^ 2 / (4 * Real.pi ^ 2) * (2 * Real.pi * (1 - Real.cos u)) =
      (1 - Real.cos u) / (2 * Real.pi) * girth ax (L.amFrame ax) O R ^ 2 by field_simp; ring] at r
    refine r.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn3
    obtain ⟨t, -, -, -⟩ := h n hn3
    obtain ⟨a, b, c, ha, hb, hc, ee⟩ := excess_spec ax hup hn pf t.solid
    rw [unit t ha hb hc, ← ee, he n hn3]; field_simp; ring

end LFrame

end Tarski
end Bolyai.Absolute
