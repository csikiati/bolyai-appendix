import Bolyai.Curvature

/-!
# Evolutes and evolvents (§32, III)

"Superficies quoque corporum in S determinari possunt, nec non curvaturae, evolutae,
evolventesque linearum qualiumvis &."  Bolyai only names them.

* `centre`: the centre of a plane section that is a circle, in the three coordinates;
* `centre_deriv`: the centre of curvature moves along the normal of the curve, because it is
  perpendicular to the first two derivatives;
* `chord_quot`: the limits for the chord of a curve given by its coordinates;
* `centre_limit`, `circles_limit`: the centres of the circles through three points of the curve;
* `right_limit`, `touch_limit`: the normal of the curve touches the evolute;
* `evolute_arc`: the arc of the evolute is the difference of the radii;
* `LFrame.bolyai_32_evolute`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Three coordinates that depend on x -/

section Real3

open Filter Topology

/-- The three coordinates p have the derivatives q at x. -/
def D3 (p : ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ × ℝ) (x : ℝ) : Prop :=
  HasDerivAt (fun r => (p r).1) q.1 x ∧ HasDerivAt (fun r => (p r).2.1) q.2.1 x ∧
    HasDerivAt (fun r => (p r).2.2) q.2.2 x

theorem D3.fm {p q : ℝ → ℝ × ℝ × ℝ} {p1 q1 : ℝ × ℝ × ℝ} {x : ℝ} (hp : D3 p p1 x) (hq : D3 q q1 x) :
    HasDerivAt (fun r => Tarski.fm (p r) (q r)) (Tarski.fm p1 (q x) + Tarski.fm (p x) q1) x :=
  (((hp.1.mul hq.1).sub (hp.2.1.mul hq.2.1)).sub (hp.2.2.mul hq.2.2)).congr_deriv (by
    simp only [Tarski.fm]; ring)

theorem D3.const (z : ℝ × ℝ × ℝ) (x : ℝ) : D3 (fun _ => z) 0 x :=
  ⟨hasDerivAt_const x _, hasDerivAt_const x _, hasDerivAt_const x _⟩

theorem D3.cont {p : ℝ → ℝ × ℝ × ℝ} {p1 : ℝ × ℝ × ℝ} {x : ℝ} (hp : D3 p p1 x) : ContinuousAt p x :=
  hp.1.continuousAt.prodMk (hp.2.1.continuousAt.prodMk hp.2.2.continuousAt)

/-- **The centre of the plane section** through x with the normal c, when the section is a circle. -/
noncomputable def centre (x c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (dot x c / √(dot x c ^ 2 * fm c c)) • (c.1, -c.2.1, -c.2.2)

theorem centre_fm (x c y : ℝ × ℝ × ℝ) : fm (centre x c) y = dot x c / √(dot x c ^ 2 * fm c c) * dot y c := by
  simp only [centre, fm, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem centre_one {x c : ℝ × ℝ × ℝ} (h : 0 < dot x c ^ 2 * fm c c) : fm (centre x c) (centre x c) = 1 := by
  have e : fm (centre x c) (centre x c) = dot x c ^ 2 * fm c c / √(dot x c ^ 2 * fm c c) ^ 2 := by
    simp only [centre, fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [e, Real.sq_sqrt h.le, div_self h.ne']

theorem centre_self {x c : ℝ × ℝ × ℝ} (h : 0 < dot x c ^ 2 * fm c c) : 0 < fm (centre x c) x := by
  have a : dot x c ≠ 0 := fun k => by rw [k] at h; norm_num at h
  have b := Real.sqrt_pos.2 h
  rw [centre_fm, div_mul_eq_mul_div]
  exact div_pos (by rw [← pow_two]; positivity) b

theorem centre_smul {r : ℝ} (hr : r ≠ 0) (x c : ℝ × ℝ × ℝ) : centre x (r • c) = centre x c := by
  have a : dot x (r • c) = r * dot x c := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have b : fm (r • c) (r • c) = r ^ 2 * fm c c := by
    simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have e : r * dot x c / √((r * dot x c) ^ 2 * (r ^ 2 * fm c c)) * r = dot x c / √(dot x c ^ 2 * fm c c) := by
    rw [show (r * dot x c) ^ 2 * (r ^ 2 * fm c c) = (r ^ 2) ^ 2 * (dot x c ^ 2 * fm c c) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg r), div_mul_eq_mul_div,
      show r * dot x c * r = r ^ 2 * dot x c by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  rw [centre, centre, a, b, ← e]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem smul_dot {r : ℝ} (x c : ℝ × ℝ × ℝ) :
    dot x (r • c) ^ 2 * fm (r • c) (r • c) = (r ^ 2) ^ 2 * (dot x c ^ 2 * fm c c) := by
  simp only [dot, fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- A point with equal products with x, x + p, x + q is the centre. -/
theorem centre_eq {m x p q : ℝ × ℝ × ℝ} (m1 : fm m m = 1) (hx : 0 < fm m x) (hp : fm m p = 0) (hq : fm m q = 0)
    (c0 : crs p q ≠ 0) : centre x (crs p q) = m := by
  have m0 : m ≠ 0 := fun e => by rw [e] at m1; simp [fm] at m1
  obtain ⟨r, hr⟩ := normal_of m0 hp hq
  have a1 := hr (1, 0, 0)
  have a2 := hr (0, 1, 0)
  have a3 := hr (0, 0, 1)
  have n : crs p q = r • (m.1, -m.2.1, -m.2.2) := by
    simp only [dot, fm] at a1 a2 a3
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
  have r0 : r ≠ 0 := fun k => c0 (by rw [n, k, zero_smul])
  rw [n, centre_smul r0, centre, show dot x (m.1, -m.2.1, -m.2.2) = fm m x by simp only [dot, fm]; ring,
    show fm (m.1, -m.2.1, -m.2.2) (m.1, -m.2.1, -m.2.2) = fm m m by simp only [fm]; ring, m1, mul_one,
    Real.sqrt_sq hx.le, div_self hx.ne', one_smul]
  simp

/-- With a point of the upper sheet a positive product: again a point of the upper sheet. -/
theorem upper {w y : ℝ × ℝ × ℝ} (hw : fm w w = 1) (hy : fm y y = 1) (y0 : 0 < y.1) (h : 0 < fm w y) :
    0 < w.1 := by
  by_contra k
  have k := not_lt.1 k
  simp only [fm] at hw hy h
  have a : 0 ≤ -(w.1 * y.1) := by nlinarith
  nlinarith [sq_nonneg (w.2.1 * y.2.2 - w.2.2 * y.2.1), sq_nonneg y.1]

/-- **The centre moves along the normal.**  O is perpendicular to v′ and v″; so its derivative is
perpendicular to v′ and to O, and it lies in the plane of v and O. -/
theorem centre_deriv {v v1 v2 : ℝ → ℝ × ℝ × ℝ} {v3 : ℝ × ℝ × ℝ} {a b x : ℝ} (ha : a < x) (hb : x < b)
    (h1 : ∀ r, a ≤ r → r ≤ b → D3 v (v1 r) r) (h2 : ∀ r, a ≤ r → r ≤ b → D3 v1 (v2 r) r) (h3 : D3 v2 v3 x)
    (o : fm (v x) (v1 x) = 0) (g : fm (v x) (v x) = 1) (n : v1 x ≠ 0)
    (p : ∀ r, a ≤ r → r ≤ b → 0 < dot (v r) (crs (v1 r) (v2 r)) ^ 2 * fm (crs (v1 r) (v2 r)) (crs (v1 r) (v2 r))) :
    ∃ O1, D3 (fun r => centre (v r) (crs (v1 r) (v2 r))) O1 x ∧ fm O1 (v1 x) = 0 ∧
      fm O1 O1 * (fm (centre (v x) (crs (v1 x) (v2 x))) (v x) ^ 2 - 1) = -fm O1 (v x) ^ 2 := by
  have k1 := h1 x ha.le hb.le
  have k2 := h2 x ha.le hb.le
  have dv := And.intro k1.1.differentiableAt (And.intro k1.2.1.differentiableAt k1.2.2.differentiableAt)
  have dv1 := And.intro k2.1.differentiableAt (And.intro k2.2.1.differentiableAt k2.2.2.differentiableAt)
  have dv2 := And.intro h3.1.differentiableAt (And.intro h3.2.1.differentiableAt h3.2.2.differentiableAt)
  obtain ⟨e1, e2, e3⟩ := dv
  obtain ⟨e4, e5, e6⟩ := dv1
  obtain ⟨e7, e8, e9⟩ := dv2
  have dA : DifferentiableAt ℝ (fun r => dot (v r) (crs (v1 r) (v2 r))) x := by
    simp only [dot, crs]; fun_prop
  have dN : DifferentiableAt ℝ (fun r => fm (crs (v1 r) (v2 r)) (crs (v1 r) (v2 r))) x := by
    simp only [fm, crs]; fun_prop
  have dq := dA.div (((dA.pow 2).mul dN).sqrt (p x ha.le hb.le).ne') (Real.sqrt_pos.2 (p x ha.le hb.le)).ne'
  have c1 : DifferentiableAt ℝ (fun r => (crs (v1 r) (v2 r)).1) x := by simp only [crs]; fun_prop
  have c2 : DifferentiableAt ℝ (fun r => (crs (v1 r) (v2 r)).2.1) x := by simp only [crs]; fun_prop
  have c3 : DifferentiableAt ℝ (fun r => (crs (v1 r) (v2 r)).2.2) x := by simp only [crs]; fun_prop
  obtain ⟨O, hO⟩ : ∃ O : ℝ → ℝ × ℝ × ℝ, O = fun r => centre (v r) (crs (v1 r) (v2 r)) := ⟨_, rfl⟩
  have D : ∃ O1, D3 O O1 x := by
    rw [hO]
    exact ⟨(_, _, _), (dq.mul c1).hasDerivAt, (dq.mul c2.neg).hasDerivAt, (dq.mul c3.neg).hasDerivAt⟩
  obtain ⟨O1, D⟩ := D
  have near : ∀ᶠ r in 𝓝 x, a ≤ r ∧ r ≤ b := by
    filter_upwards [Ioo_mem_nhds ha hb] with r hr; exact ⟨hr.1.le, hr.2.le⟩
  have z1 : ∀ r, fm (O r) (v1 r) = 0 := fun r => by
    rw [hO]; simp only [centre_fm]
    rw [show dot (v1 r) (crs (v1 r) (v2 r)) = 0 by simp only [dot, crs]; ring, mul_zero]
  have z2 : fm (O x) (v2 x) = 0 := by
    rw [hO]; simp only [centre_fm]
    rw [show dot (v2 x) (crs (v1 x) (v2 x)) = 0 by simp only [dot, crs]; ring, mul_zero]
  have u : fm O1 (v1 x) = 0 := by
    have := (D.fm k2).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall z1))
    rw [z2, add_zero] at this; exact this
  have w : fm O1 (O x) = 0 := by
    have := (D.fm D).unique ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [near] with r hr; rw [hO]; exact centre_one (p r hr.1 hr.2)))
    rw [fm_comm (O x) O1] at this; linarith
  have O2 : fm (O x) (O x) = 1 := by rw [hO]; exact centre_one (p x ha.le hb.le)
  refine ⟨O1, by rw [← hO]; exact D, u, ?_⟩
  obtain ⟨r, hr⟩ := normal_of n (p := v x) (q := O1) (by rw [fm_comm]; exact o) (by rw [fm_comm]; exact u)
  have t := hr (O x)
  rw [fm_comm, z1, mul_zero] at t
  have s := dt_sq (O x) (v x) O1
  rw [show dt (O x) (v x) O1 = 0 from t, O2, g, fm_comm (O x) O1, w, fm_comm (v x) O1] at s
  rw [show centre (v x) (crs (v1 x) (v2 x)) = O x by rw [hO]]
  linear_combination s

/-- A length d ≥ 0 has a derivative where cosh d has one and d > 0. -/
theorem len_deriv {φ d : ℝ → ℝ} {φ1 x : ℝ} (h : HasDerivAt φ φ1 x) (d0 : 0 < d x)
    (e : ∀ᶠ r in 𝓝 x, 0 ≤ d r ∧ Real.cosh (d r) = φ r) : ∃ d1, HasDerivAt d d1 x ∧ Real.sinh (d x) * d1 = φ1 := by
  have ex := e.self_of_nhds.2
  have p1 : 0 < φ x ^ 2 - 1 := by
    rw [← ex, Real.cosh_sq]; have := LFrame.sinh_pos_of_pos d0; nlinarith
  have p2 : 0 < φ x + √(φ x ^ 2 - 1) := by
    rw [← ex]; have := Real.cosh_pos (d x); positivity
  have k := (slope_log p2).deriv.comp x (h.add (((h.pow 2).sub_const 1).sqrt p1.ne'))
  have D := k.congr_of_eventuallyEq (f₁ := d) (by
    filter_upwards [e] with r hr
    have s : 0 ≤ Real.sinh (d r) := by
      rcases eq_or_lt_of_le hr.1 with q | q
      · rw [← q, Real.sinh_zero]
      · exact (LFrame.sinh_pos_of_pos q).le
    change d r = Real.log (φ r + √(φ r ^ 2 - 1))
    rw [← hr.2, Real.cosh_sq, add_sub_cancel_right, Real.sqrt_sq s, Real.cosh_add_sinh, Real.log_exp])
  exact ⟨_, D, (D.cosh).unique (h.congr_of_eventuallyEq (by filter_upwards [e] with r hr; exact hr.2))⟩

/-- The slope of a function that does not decrease between s and t. -/
theorem slope_nonneg {f : ℝ → ℝ} {s t x D : ℝ} (hst : s < t) (x0 : s ≤ x) (x1 : x ≤ t)
    (m : MonotoneOn f (Set.Icc s t)) (h : Slope f x D) : 0 ≤ D := by
  by_contra k
  have k := not_le.1 k
  obtain ⟨δ, d0, H⟩ := h.near (show 0 < -D / 2 by linarith)
  by_cases c : x < t
  · have y1 : x < min t (x + δ / 2) := lt_min c (by linarith)
    have y2 : min t (x + δ / 2) ≤ x + δ / 2 := min_le_right _ _
    have y3 : min t (x + δ / 2) ≤ t := min_le_left _ _
    generalize min t (x + δ / 2) = y at *
    have q := H y (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (show 0 < y - x by linarith)] at q
    have r := m ⟨x0, x1⟩ ⟨x0.trans y1.le, y3⟩ y1.le
    nlinarith [(abs_le.1 q).2]
  · have y1 : max s (x - δ / 2) < x := max_lt (by linarith) (by linarith)
    have y2 : x - δ / 2 ≤ max s (x - δ / 2) := le_max_right _ _
    have y3 : s ≤ max s (x - δ / 2) := le_max_left _ _
    generalize max s (x - δ / 2) = y at *
    have q := H y (by rw [abs_of_neg (by linarith)]; linarith)
    rw [abs_of_neg (show y - x < 0 by linarith)] at q
    have r := m ⟨y3, y1.le.trans x1⟩ ⟨x0, x1⟩ y1.le
    nlinarith [(abs_le.1 q).1]

/-- The quotient of the increments of a product with a fixed z. -/
theorem fm_quot {p : ℝ → ℝ × ℝ × ℝ} {p1 : ℝ × ℝ × ℝ} {x : ℝ} (hp : D3 p p1 x) (z : ℝ × ℝ × ℝ) :
    Tendsto (fun y => (fm z (p y) - fm z (p x)) / (y - x)) (𝓝[≠] x) (𝓝 (fm z p1)) := by
  have h := ((D3.const z x).fm hp).tendsto_slope
  rw [show fm 0 (p x) + fm z p1 = fm z p1 by simp [fm]] at h
  refine h.congr fun y => ?_
  rw [slope_def_field]

/-- The chord by the coordinates. -/
theorem chord_quot {p : ℝ → ℝ × ℝ × ℝ} {p1 : ℝ × ℝ × ℝ} {x g : ℝ} (hp : D3 p p1 x) (g0 : 0 ≤ g)
    (hg : fm p1 p1 = -g ^ 2) {u : ℝ → ℝ} (u0 : ∀ y, 0 ≤ u y)
    (e : ∀ᶠ y in 𝓝 x, fm (p y) (p y) = 1 ∧ Real.cosh (u y) = fm (p x) (p y)) :
    Tendsto (fun y => u y / |y - x|) (𝓝[≠] x) (𝓝 g) ∧
      Tendsto (fun y => Real.sinh (u y) / |y - x|) (𝓝[≠] x) (𝓝 g) ∧
      Tendsto (fun y => (Real.cosh (u y) - 1) / |y - x|) (𝓝[≠] x) (𝓝 0) := by
  have en : ∀ᶠ y in 𝓝[≠] x, (fm (p y) (p y) = 1 ∧ Real.cosh (u y) = fm (p x) (p y)) ∧ y ≠ x :=
    (e.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have ex := e.self_of_nhds.1
  have h0 : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => |y - x|) (𝓝 x) (𝓝 |x - x|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto x
    rw [sub_self, abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- 2 sinh ½u : |dx|
  have q : Tendsto (fun y => 2 * Real.sinh (u y / 2) / |y - x|) (𝓝[≠] x) (𝓝 g) := by
    have t1 := hp.1.tendsto_slope
    have t2 := hp.2.1.tendsto_slope
    have t3 := hp.2.2.tendsto_slope
    have k := (((t1.mul t1).sub (t2.mul t2)).sub (t3.mul t3)).neg
    rw [show -(p1.1 * p1.1 - p1.2.1 * p1.2.1 - p1.2.2 * p1.2.2) = g ^ 2 from by
      rw [show p1.1 * p1.1 - p1.2.1 * p1.2.1 - p1.2.2 * p1.2.2 = fm p1 p1 from rfl, hg]; ring] at k
    have k2 := (Real.continuous_sqrt.tendsto _).comp k
    rw [Real.sqrt_sq g0] at k2
    refine k2.congr' ?_
    filter_upwards [en] with y hy
    have n := sub_ne_zero.2 hy.2
    have s : 0 ≤ Real.sinh (u y / 2) := (div_nonneg (u0 y) zero_le_two).trans (self_le_sinh (div_nonneg (u0 y) zero_le_two))
    have a := Real.cosh_two_mul (u y / 2)
    have b := Real.cosh_sq (u y / 2)
    rw [show 2 * (u y / 2) = u y by ring, hy.1.2, b] at a
    have r : -(slope (fun r => (p r).1) x y * slope (fun r => (p r).1) x y -
        slope (fun r => (p r).2.1) x y * slope (fun r => (p r).2.1) x y -
        slope (fun r => (p r).2.2) x y * slope (fun r => (p r).2.2) x y) = (2 * Real.sinh (u y / 2) / |y - x|) ^ 2 := by
      rw [div_pow, sq_abs, slope_def_field, slope_def_field, slope_def_field]
      have c := hy.1.1
      simp only [fm] at a c ex
      field_simp
      linear_combination 2 * a - c - ex
    exact (congrArg Real.sqrt r).trans (Real.sqrt_sq (by positivity))
  have s0 : Tendsto (fun y => Real.sinh (u y / 2)) (𝓝[≠] x) (𝓝 0) := by
    have := (q.mul h0).div_const 2
    rw [mul_zero, zero_div] at this
    refine this.congr' ?_
    filter_upwards [en] with y hy
    have n := abs_pos.2 (sub_ne_zero.2 hy.2)
    field_simp
  have c1 : Tendsto (fun y => Real.cosh (u y / 2)) (𝓝[≠] x) (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto _).comp ((s0.pow 2).add_const 1)
    rw [show √((0:ℝ) ^ 2 + 1) = 1 by norm_num] at this
    refine this.congr fun y => ?_
    change √(Real.sinh (u y / 2) ^ 2 + 1) = _
    rw [← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]
  have low := q.div c1 one_ne_zero
  rw [div_one] at low
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' low q ?_ ?_, ?_, ?_⟩
  · filter_upwards [en] with y hy
    have n := abs_pos.2 (sub_ne_zero.2 hy.2)
    have a := sinh_le_mul_cosh (div_nonneg (u0 y) zero_le_two)
    have b := Real.cosh_pos (u y / 2)
    change 2 * Real.sinh (u y / 2) / |y - x| / Real.cosh (u y / 2) ≤ _
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ n.le
    rw [div_le_iff₀ b]; linarith
  · filter_upwards [en] with y hy
    have n := abs_pos.2 (sub_ne_zero.2 hy.2)
    refine div_le_div_of_nonneg_right ?_ n.le
    linarith [self_le_sinh (div_nonneg (u0 y) zero_le_two)]
  · have := q.mul c1
    rw [mul_one] at this
    refine this.congr fun y => ?_
    have a := Real.sinh_two_mul (u y / 2)
    rw [show 2 * (u y / 2) = u y by ring] at a
    rw [a]; ring
  · have := q.mul s0
    rw [mul_zero] at this
    refine this.congr fun y => ?_
    have a := Real.cosh_two_mul (u y / 2)
    have b := Real.cosh_sq (u y / 2)
    rw [show 2 * (u y / 2) = u y by ring, b] at a
    rw [a]; ring

end Real3

/-! ### The curve in three coordinates, and the limit of the centres -/

section Curve3

open Filter Topology

/-- The point at the height f(r) over the abscissa r, and its first two derivatives. -/
noncomputable def cv (f : ℝ → ℝ) (i r : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cosh (f r / i) * Real.cosh (r / i), Real.cosh (f r / i) * Real.sinh (r / i), Real.sinh (f r / i))

@[inherit_doc cv]
noncomputable def cv1 (f f' : ℝ → ℝ) (i r : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh (f r / i) * (f' r / i) * Real.cosh (r / i) + Real.cosh (f r / i) * (Real.sinh (r / i) * (1 / i)),
   Real.sinh (f r / i) * (f' r / i) * Real.sinh (r / i) + Real.cosh (f r / i) * (Real.cosh (r / i) * (1 / i)),
   Real.cosh (f r / i) * (f' r / i))

@[inherit_doc cv]
noncomputable def cv2 (f f' f'' : ℝ → ℝ) (i r : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cosh (f r / i) * (f' r / i) ^ 2 * Real.cosh (r / i) + Real.sinh (f r / i) * (f'' r / i) * Real.cosh (r / i)
    + 2 * Real.sinh (f r / i) * (f' r / i) * Real.sinh (r / i) * (1 / i) +
    Real.cosh (f r / i) * Real.cosh (r / i) * (1 / i) ^ 2,
   Real.cosh (f r / i) * (f' r / i) ^ 2 * Real.sinh (r / i) + Real.sinh (f r / i) * (f'' r / i) * Real.sinh (r / i)
    + 2 * Real.sinh (f r / i) * (f' r / i) * Real.cosh (r / i) * (1 / i) +
    Real.cosh (f r / i) * Real.sinh (r / i) * (1 / i) ^ 2,
   Real.sinh (f r / i) * (f' r / i) ^ 2 + Real.cosh (f r / i) * (f'' r / i))

variable {f f' f'' f3 : ℝ → ℝ} {i r : ℝ}

theorem cv_D3 (h : HasDerivAt f (f' r) r) : D3 (cv f i) (cv1 f f' i r) r := by
  have X : HasDerivAt (fun r => r / i) (1 / i) r := (hasDerivAt_id r).div_const i
  have F := h.div_const i
  exact ⟨F.cosh.mul X.cosh, F.cosh.mul X.sinh, F.sinh⟩

theorem cv1_D3 (h : HasDerivAt f (f' r) r) (h' : HasDerivAt f' (f'' r) r) :
    D3 (cv1 f f' i) (cv2 f f' f'' i r) r := by
  have X : HasDerivAt (fun r => r / i) (1 / i) r := (hasDerivAt_id r).div_const i
  have F := h.div_const i
  have F' := h'.div_const i
  have s : HasDerivAt (fun r => Real.sinh (f r / i) * (f' r / i)) (Real.cosh (f r / i) * (f' r / i) * (f' r / i) +
    Real.sinh (f r / i) * (f'' r / i)) r := F.sinh.mul F'
  refine ⟨?_, ?_, ?_⟩
  · exact ((s.mul X.cosh).add (F.cosh.mul (X.sinh.mul_const (1 / i)))).congr_deriv (by simp only [cv2]; ring)
  · exact ((s.mul X.sinh).add (F.cosh.mul (X.cosh.mul_const (1 / i)))).congr_deriv (by simp only [cv2]; ring)
  · exact (F.cosh.mul F').congr_deriv (by simp only [cv2]; ring)

theorem cv2_D3 (h : HasDerivAt f (f' r) r) (h' : HasDerivAt f' (f'' r) r) (h'' : HasDerivAt f'' (f3 r) r) :
    ∃ v3, D3 (cv2 f f' f'' i) v3 r := by
  have a := h.differentiableAt
  have b := h'.differentiableAt
  have c := h''.differentiableAt
  refine ⟨(_, _, _), DifferentiableAt.hasDerivAt ?_, DifferentiableAt.hasDerivAt ?_,
    DifferentiableAt.hasDerivAt ?_⟩ <;> simp only [cv2] <;> fun_prop

theorem cv_rel (hi : 0 < i) (r : ℝ) : fm (cv f i r) (cv f i r) = 1 ∧ 0 < (cv f i r).1 ∧
    fm (cv f i r) (cv1 f f' i r) = 0 ∧ fm (cv1 f f' i r) (cv1 f f' i r) < 0 := by
  have A := Real.cosh_sq (r / i)
  have B := Real.cosh_sq (f r / i)
  have c0 := Real.cosh_pos (f r / i)
  refine ⟨?_, mul_pos c0 (Real.cosh_pos _), ?_, ?_⟩
  · simp only [cv, fm]; linear_combination Real.cosh (f r / i) ^ 2 * A + B
  · simp only [cv, cv1, fm]
    linear_combination Real.cosh (f r / i) * Real.sinh (f r / i) * (f' r / i) * A
  · have e : fm (cv1 f f' i r) (cv1 f f' i r) = -((f' r / i) ^ 2 + Real.cosh (f r / i) ^ 2 * (1 / i) ^ 2) := by
      simp only [cv1, fm]
      linear_combination (f' r / i * Real.sinh (f r / i) - Real.cosh (f r / i) * (1 / i)) *
        (f' r / i * Real.sinh (f r / i) + Real.cosh (f r / i) * (1 / i)) * A - (f' r / i) ^ 2 * B
    rw [e]
    have : 0 < (f' r / i) ^ 2 + Real.cosh (f r / i) ^ 2 * (1 / i) ^ 2 := by positivity
    linarith

/-- The curvature in these coordinates, and what κ > 1 says. -/
theorem cv_curv (hi : 0 < i) {κ : ℝ} (hκ : κ = |Real.sinh (f r / i) * (2 * f' r ^ 2 + Real.cosh (f r / i) ^ 2) -
      i * Real.cosh (f r / i) * f'' r| / √((f' r ^ 2 + Real.cosh (f r / i) ^ 2) ^ 3)) (k1 : 1 < κ) {c : ℝ × ℝ × ℝ}
    (hc : c = crs (cv1 f f' i r) (cv2 f f' f'' i r)) : 0 < dot (cv f i r) c ^ 2 * fm c c ∧
      κ ^ 2 * (fm (centre (cv f i r) c) (cv f i r) ^ 2 - 1) = fm (centre (cv f i r) c) (cv f i r) ^ 2 := by
  have k := frenet (Real.cosh_sq (r / i)) (Real.cosh_sq (f r / i)) (v := cv f i r) (v1 := cv1 f f' i r)
    (v2 := cv2 f f' f'' i r) (p := f' r / i) (q := f'' r / i) (j := 1 / i) rfl rfl rfl
  rw [← hc] at k
  have e1 : dot (cv f i r) c = (i * Real.cosh (f r / i) * f'' r - Real.sinh (f r / i) *
      (2 * f' r ^ 2 + Real.cosh (f r / i) ^ 2)) / i ^ 3 := by rw [k.1]; field_simp; ring
  have e2 : dot (cv f i r) c ^ 2 - fm c c = (f' r ^ 2 + Real.cosh (f r / i) ^ 2) ^ 3 / (i ^ 3) ^ 2 := by
    rw [k.2]; field_simp
  have p : 0 < dot (cv f i r) c ^ 2 - fm c c := by rw [e2]; positivity
  have K : κ ^ 2 * (dot (cv f i r) c ^ 2 - fm c c) = dot (cv f i r) c ^ 2 := by
    rw [hκ, e2, e1, div_pow, Real.sq_sqrt (by positivity), sq_abs]
    field_simp; ring
  have N : 0 < fm c c := by
    have : 1 < κ ^ 2 := by nlinarith
    nlinarith
  have d2 : 0 < dot (cv f i r) c ^ 2 := by linarith
  refine ⟨mul_pos d2 N, ?_⟩
  have q := Real.sq_sqrt (mul_pos d2 N).le
  have Z : fm (centre (cv f i r) c) (cv f i r) ^ 2 = dot (cv f i r) c ^ 2 / fm c c := by
    rw [centre_fm, div_mul_eq_mul_div, div_pow, q]; field_simp
  rw [Z]; field_simp
  linear_combination K

theorem centre_cont {x p q : ℝ × ℝ × ℝ} (h : 0 < dot x (crs p q) ^ 2 * fm (crs p q) (crs p q)) (z : ℝ × ℝ × ℝ) :
    ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      dot w.1 (crs w.2.1 w.2.2) ^ 2 * fm (crs w.2.1 w.2.2) (crs w.2.1 w.2.2)) (x, p, q) ∧
    ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => fm (centre w.1 (crs w.2.1 w.2.2)) z)
      (x, p, q) := by
  have A : ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot w.1 (crs w.2.1 w.2.2))
      (x, p, q) := by simp only [dot, crs]; fun_prop
  have B : ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      fm (crs w.2.1 w.2.2) (crs w.2.1 w.2.2)) (x, p, q) := by simp only [fm, crs]; fun_prop
  have Z : ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot z (crs w.2.1 w.2.2))
      (x, p, q) := by simp only [dot, crs]; fun_prop
  have AB := (A.pow 2).mul B
  refine ⟨AB, ?_⟩
  simp only [centre_fm]
  exact (A.div (Real.continuous_sqrt.continuousAt.comp AB) (Real.sqrt_pos.2 h).ne').mul Z

theorem centre_near0 {x p q : ℝ × ℝ × ℝ} (h : 0 < dot x (crs p q) ^ 2 * fm (crs p q) (crs p q)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ y P Q : ℝ × ℝ × ℝ, dist y x < η → dist P p < η → dist Q q < η →
      0 < dot y (crs P Q) ^ 2 * fm (crs P Q) (crs P Q) ∧
        fm (centre y (crs P Q)) (centre x (crs p q)) < 1 + ε := by
  obtain ⟨A, B⟩ := centre_cont h (centre x (crs p q))
  have v := centre_one h
  obtain ⟨η1, p1, H1⟩ := Metric.eventually_nhds_iff.1 (A.eventually (lt_mem_nhds h))
  obtain ⟨η2, p2, H2⟩ := Metric.continuousAt_iff.1 B ε hε
  refine ⟨min η1 η2, lt_min p1 p2, fun y P Q hy hP hQ => ?_⟩
  rw [lt_min_iff] at hy hP hQ
  have k1 := H1 (y := (y, P, Q)) (max_lt hy.1 (max_lt hP.1 hQ.1))
  have k2 := H2 (x := (y, P, Q)) (max_lt hy.2 (max_lt hP.2 hQ.2))
  rw [Real.dist_eq, abs_lt] at k2
  exact ⟨k1, by linarith [k2.2]⟩

theorem centre_near {x p q : ℝ × ℝ × ℝ} (h : 0 < dot x (crs p q) ^ 2 * fm (crs p q) (crs p q)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ y P Q : ℝ × ℝ × ℝ, dist y x < η → dist P p < η →
      dist Q ((1 / 2 : ℝ) • q) < η → 0 < dot y (crs P Q) ^ 2 * fm (crs P Q) (crs P Q) ∧
        fm (centre y (crs P Q)) (centre x (crs p q)) < 1 + ε := by
  have half : crs p ((1 / 2 : ℝ) • q) = (1 / 2 : ℝ) • crs p q := by
    ext <;> simp only [crs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have k := centre_near0 (x := x) (p := p) (q := (1 / 2 : ℝ) • q) (by
    rw [half, smul_dot]; exact mul_pos (by norm_num) h) hε
  rwa [half, centre_smul (by norm_num)] at k

/-- **The centres of the circles through three points that run together** tend to the centre at x. -/
theorem centre_limit {v v1 v2 : ℝ → ℝ × ℝ × ℝ} {a b x : ℝ} (h1 : ∀ r, a ≤ r → r ≤ b → D3 v (v1 r) r)
    (h2 : ∀ r, a ≤ r → r ≤ b → D3 v1 (v2 r) r) (c0 : ContinuousAt v x) (c1 : ContinuousAt v1 x)
    (c2 : ContinuousAt v2 x) (p : 0 < dot (v x) (crs (v1 x) (v2 x)) ^ 2 * fm (crs (v1 x) (v2 x)) (crs (v1 x) (v2 x)))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
      0 < dot (v r) (crs (v s - v r) (v u - v r)) ^ 2 *
        fm (crs (v s - v r) (v u - v r)) (crs (v s - v r) (v u - v r)) ∧
      fm (centre (v r) (crs (v s - v r) (v u - v r))) (centre (v x) (crs (v1 x) (v2 x))) < 1 + ε := by
  obtain ⟨η, η0, H⟩ := centre_near p hε
  obtain ⟨δ0, p0, H0⟩ := Metric.continuousAt_iff.1 c0 η η0
  obtain ⟨δ1, p1, H1⟩ := Metric.continuousAt_iff.1 c1 η η0
  obtain ⟨δ2, p2, H2⟩ := Metric.continuousAt_iff.1 (c2.const_smul (1 / 2 : ℝ)) η η0
  refine ⟨min δ0 (min δ1 δ2), lt_min p0 (lt_min p1 p2), fun r s u ar rs su ub hr hu => ?_⟩
  have near : ∀ {ξ}, r ≤ ξ ∧ ξ ≤ u → dist ξ x < δ0 ∧ dist ξ x < δ1 ∧ dist ξ x < δ2 := fun {ξ} h => by
    have : |ξ - x| < min δ0 (min δ1 δ2) := by
      rw [abs_lt] at hr hu ⊢; constructor <;> linarith [hr.1, hu.2, h.1, h.2]
    rw [lt_min_iff, lt_min_iff] at this
    exact this
  obtain ⟨D, ξ1, ξ2, ξ3, ζ1, ζ2, ζ3, D0, a1, a2, a3, b1, b2, b3, key⟩ := chords_mean (v := v) (v1 := v1)
    (v2 := v2) rs su (fun x x0 x1 => h1 x (ar.trans x0) (x1.trans ub))
    (fun x x0 x1 => h2 x (ar.trans x0) (x1.trans ub))
  have q1 := fun {ξ} (h : r ≤ ξ ∧ ξ ≤ u) => dist3.1 (H1 (near h).2.1)
  have q2 := fun {ξ} (h : r ≤ ξ ∧ ξ ≤ u) => dist3.1 (H2 (near h).2.2)
  have k := H (v r) ((v1 ξ1).1, (v1 ξ2).2.1, (v1 ξ3).2.2)
    (1 / 2 * (v2 ζ1).1, 1 / 2 * (v2 ζ2).2.1, 1 / 2 * (v2 ζ3).2.2) (H0 (near ⟨le_rfl, (rs.trans su).le⟩).1) (dist3.2 ⟨(q1 a1).1, (q1 a2).2.1, (q1 a3).2.2⟩)
    (dist3.2 ⟨(q2 b1).1, (q2 b2).2.1, (q2 b3).2.2⟩)
  rw [key, centre_smul D0, smul_dot]
  have : 0 < (D ^ 2) ^ 2 := by positivity
  exact ⟨mul_pos this k.1, k.2⟩

end Curve3

/-! ### The evolute in the plane -/

section EvoluteS

open Filter Topology

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)
include ax h9 t hS

/-- **The distance from a straight line xz** by the coordinates: it is given by a w perpendicular to x and z. -/
theorem foot_dist {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) {X Z : P} (h : X ≠ Z) :
    ∃ w, fm w w = -1 ∧ fm w (V X) = 0 ∧ fm w (V Z) = 0 ∧
      ∀ {Y H}, IsFoot G X Z H Y → Real.sinh (d H Y) = |fm w (V Y)| := by
  obtain ⟨N', nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
  obtain ⟨w, T, q⟩ := transfer4 M' M (0, 0, -1)
  obtain ⟨eX, eZ⟩ := model_axis ax Φ t M' h
  refine ⟨w, by rw [← q]; simp [fm], by rw [← T, eX]; simp [fm], by rw [← T, eZ]; simp [fm],
    fun {Y H} hH => ?_⟩
  obtain ⟨ξ, η, co⟩ := M'.ex Y
  rw [← T, M'.coord co, show fm (0, 0, -1) (Real.cosh η * Real.cosh ξ, Real.cosh η * Real.sinh ξ,
    Real.sinh η) = Real.sinh η by simp only [fm]; ring]
  obtain ⟨H', cH, p, -, hη⟩ := co
  have e : H' = H := foot_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH p hH.1 hH.2
  subst e
  rcases hη with ⟨a, b⟩ | ⟨a, -, b⟩ | ⟨a, -, b⟩
  · rw [a, b, dself ax Φ t, Real.sinh_zero, abs_zero]
  · rw [b, abs_of_pos (LFrame.sinh_pos_of_pos a)]
  · have := LFrame.sinh_pos_of_pos (show 0 < -η by linarith)
    rw [Real.sinh_neg] at this
    rw [b, Real.sinh_neg, abs_of_neg (by linarith)]

omit ax h9 t hS in
/-- Two normals of the plane of x and z are proportional. -/
theorem normals {w m x z : ℝ × ℝ × ℝ} (w0 : w ≠ 0) (m0 : m ≠ 0) (c0 : crs x z ≠ 0) (h1 : fm w x = 0)
    (h2 : fm w z = 0) (h3 : fm m x = 0) (h4 : fm m z = 0) : ∃ s : ℝ, s ≠ 0 ∧ ∀ y, fm w y = s * fm m y := by
  obtain ⟨r, hr⟩ := normal_of w0 h1 h2
  obtain ⟨r', hr'⟩ := normal_of m0 h3 h4
  have nz : ∀ {r : ℝ} {w : ℝ × ℝ × ℝ}, (∀ x', dot x' (crs x z) = r * fm w x') → r ≠ 0 := fun {r w} H e => c0 (by
    have a1 := H (1, 0, 0)
    have a2 := H (0, 1, 0)
    have a3 := H (0, 0, 1)
    simp only [dot, e, zero_mul] at a1 a2 a3
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
  have a := nz hr
  have b := nz hr'
  refine ⟨r' / r, div_ne_zero b a, fun y => ?_⟩
  have := (hr y).symm.trans (hr' y)
  rw [div_mul_eq_mul_div, eq_div_iff a]; linarith

/-- **The chord makes a right angle in the limit with a line that is perpendicular to the derivative.** -/
theorem right_limit {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) {X : ℝ → P} {p : ℝ → ℝ × ℝ × ℝ}
    {p1 : ℝ × ℝ × ℝ} {x : ℝ} (hp : D3 p p1 x) (n : fm p1 p1 < 0) (hX : ∀ᶠ y in 𝓝 x, V (X y) = p y) {Z : P}
    (hZ : Z ≠ X x) (o : fm (p x) p1 = 0) (oZ : fm (V Z) p1 = 0) :
    Tendsto (fun y => ang ax Φ Z (X x) (X y)) (𝓝[≠] x) (𝓝 1) := by
  have pi0 := Real.pi_pos
  have ex := hX.self_of_nhds
  obtain ⟨g, hg⟩ : ∃ g, g = √(-fm p1 p1) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 (by linarith)
  have g2 : fm p1 p1 = -g ^ 2 := by rw [hg, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨-, q1, q2⟩ := chord_quot hp g0.le g2 (u := fun y => d (X x) (X y)) (fun y => dnn ax Φ t _ _) (by
    filter_upwards [hX] with y hy
    exact ⟨by rw [← hy]; exact M.one _, by rw [M.dist, ex, hy]⟩)
  obtain ⟨w, w1, wZ, wX, H⟩ := foot_dist ax h9 Φ t hS M hZ
  have p0 : p1 ≠ 0 := fun e => by rw [e] at n; simp [fm] at n
  have w0 : w ≠ 0 := fun e => by rw [e] at w1; simp [fm] at w1
  have D0 := t.pos hZ
  have s0 := LFrame.sinh_pos_of_pos D0
  have c0 : crs (V Z) (V (X x)) ≠ 0 := fun e => by
    have k := fm_sq (V Z) (V (X x))
    rw [e, M.one, M.one, ← M.dist, Real.cosh_sq] at k
    simp only [Prod.fst_zero, Prod.snd_zero] at k
    nlinarith
  obtain ⟨s, hs, hw⟩ := normals w0 p0 c0 wZ wX (by rw [fm_comm]; exact oZ) (by rw [fm_comm, ex]; exact o)
  -- the points of the curve are not on the line
  have nc : ∀ᶠ y in 𝓝[≠] x, fm w (p y) ≠ 0 := by
    have k := fm_quot hp w
    have ne : fm w p1 ≠ 0 := by rw [hw]; exact mul_ne_zero hs n.ne
    filter_upwards [k.eventually_ne ne] with y hy e
    apply hy
    rw [e, ← ex, wX, sub_zero, zero_div]
  have q3 : Tendsto (fun y => (fm (V Z) (p y) - fm (V Z) (p x)) / |y - x|) (𝓝[≠] x) (𝓝 0) := by
    have k := fm_quot hp (V Z)
    rw [oZ] at k
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (((tendsto_zero_iff_abs_tendsto_zero _).1 k).congr fun y => ?_)
    simp only [Function.comp, abs_div, abs_abs]
  have top := ((q2.const_mul (Real.cosh (d Z (X x)))).sub q3).div (q1.const_mul (Real.sinh (d Z (X x))))
    (mul_pos s0 g0).ne'
  rw [mul_zero, sub_zero, zero_div] at top
  have cs : Tendsto (fun y => Real.cos (Real.pi / 2 * ang ax Φ Z (X x) (X y))) (𝓝[≠] x) (𝓝 0) := by
    refine top.congr' ?_
    filter_upwards [nc, hX.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2 h3
    have n3 := abs_pos.2 (sub_ne_zero.2 h3)
    have col : ¬ G.Col Z (X x) (X y) := fun k => h1 (by
      have := H (Y := X y) (H := X y) ⟨k, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W (X y)⟩
      rw [dself ax Φ t, Real.sinh_zero, h2] at this
      exact abs_eq_zero.1 this.symm)
    have xy : X x ≠ X y := (ncne ax col).2.2
    have l := law_cos ax h9 Φ t hS (A := X x) (B := Z) (C := X y) (fun k => col (by cp ax k))
    have sy := trig_sinh_pos ax Φ t xy
    rw [M.dist, h2, dcomm ax Φ t (X x) Z] at l
    have e : fm (V Z) (p x) = Real.cosh (d Z (X x)) := by rw [M.dist, ex]
    change (Real.cosh (d Z (X x)) * ((Real.cosh (d (X x) (X y)) - 1) / |y - x|) -
      (fm (V Z) (p y) - fm (V Z) (p x)) / |y - x|) / (Real.sinh (d Z (X x)) *
        (Real.sinh (d (X x) (X y)) / |y - x|)) = _
    rw [e, l]; field_simp; ring
  have r := ((Real.continuous_arccos.tendsto _).comp cs).const_mul (2 / Real.pi)
  rw [Real.arccos_zero, show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at r
  refine r.congr fun y => ?_
  have b1 := Φ.ameas_nonneg ax Z (X x) (X y)
  have b2 := Φ.ameas_le_two ax Z (X x) (X y)
  change 2 / Real.pi * Real.arccos (Real.cos (Real.pi / 2 * ang ax Φ Z (X x) (X y))) = _
  rw [Real.arccos_cos (by positivity) (by nlinarith)]; field_simp

/-- **The line touches the curve** when the derivative is in its plane: the distance of the next points from it
is small against the chord. -/
theorem touch_limit {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) {X : ℝ → P} {p : ℝ → ℝ × ℝ × ℝ}
    {p1 m : ℝ × ℝ × ℝ} {x g : ℝ} (hp : D3 p p1 x) (g0 : 0 < g) (hg : fm p1 p1 = -g ^ 2)
    (hX : ∀ᶠ y in 𝓝 x, V (X y) = p y) {Z : P} (hZ : Z ≠ X x) (m0 : m ≠ 0) (o1 : fm m (V Z) = 0)
    (o2 : fm m (p x) = 0) (o3 : fm m p1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] x, X y ≠ X x ∧ ∀ H, IsFoot G Z (X x) H (X y) → d H (X y) ≤ ε * d (X x) (X y) := by
  have ex := hX.self_of_nhds
  obtain ⟨q1, -, -⟩ := chord_quot hp g0.le hg (u := fun y => d (X x) (X y)) (fun y => dnn ax Φ t _ _) (by
    filter_upwards [hX] with y hy
    exact ⟨by rw [← hy]; exact M.one _, by rw [M.dist, ex, hy]⟩)
  obtain ⟨w, w1, wZ, wX, H⟩ := foot_dist ax h9 Φ t hS M hZ
  have w0 : w ≠ 0 := fun e => by rw [e] at w1; simp [fm] at w1
  have s0 := trig_sinh_pos ax Φ t hZ
  have c0 : crs (V Z) (V (X x)) ≠ 0 := fun e => by
    have k := fm_sq (V Z) (V (X x))
    rw [e, M.one, M.one, ← M.dist, Real.cosh_sq] at k
    simp only [Prod.fst_zero, Prod.snd_zero] at k
    nlinarith
  obtain ⟨s, hs, hw⟩ := normals w0 m0 c0 wZ wX o1 (by rw [ex]; exact o2)
  have k := (fm_quot hp w).abs
  rw [show fm w p1 = 0 by rw [hw, o3, mul_zero], abs_zero] at k
  filter_upwards [k.eventually (gt_mem_nhds (show 0 < ε * (g / 2) by positivity)),
    q1.eventually (lt_mem_nhds (show g / 2 < g by linarith)), hX.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y h1 h2 h3 h4
  have n := abs_pos.2 (sub_ne_zero.2 h4)
  rw [← ex, wX, sub_zero, abs_div, div_lt_iff₀ n] at h1
  rw [lt_div_iff₀ n] at h2
  refine ⟨fun e => ?_, fun K hK => ?_⟩
  · rw [e, dself ax Φ t] at h2; nlinarith
  · have a := self_le_sinh (dnn ax Φ t K (X y))
    rw [H hK, h3] at a
    have : ε * (g / 2 * |y - x|) ≤ ε * d (X x) (X y) := mul_le_mul_of_nonneg_left h2.le hε.le
    linarith

omit h9 hS in
/-- **The centre of the circle through three points**, by the coordinates. -/
theorem circle_centre {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A B N V) {R S U : P} {c : ℝ × ℝ × ℝ}
    (hc : c = crs (V S - V R) (V U - V R)) (p : 0 < dot (V R) c ^ 2 * fm c c) :
    (∃ O, G.Cong O R O S ∧ G.Cong O R O U) ∧ ∀ O, G.Cong O R O S → G.Cong O R O U → V O = centre (V R) c := by
  have e1 : dot (V S) c = dot (V R) c := by
    rw [hc]; simp only [dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : dot (V U) c = dot (V R) c := by
    rw [hc]; simp only [dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
  have sub3 : ∀ m x y : ℝ × ℝ × ℝ, fm m (y - x) = fm m y - fm m x := fun m x y => by
    simp only [fm, Prod.fst_sub, Prod.snd_sub]; ring
  constructor
  · obtain ⟨X, hX⟩ := M.surj _ (centre_one p) (upper (centre_one p) (M.one R) (M.pos R) (centre_self p))
    refine ⟨X, t.eq (d_eq_of_cosh ax Φ t ?_), t.eq (d_eq_of_cosh ax Φ t ?_)⟩
    · rw [M.dist, M.dist, hX, centre_fm, centre_fm, e1]
    · rw [M.dist, M.dist, hX, centre_fm, centre_fm, e2]
  · intro X c1 c2
    have f1 : fm (V X) (V R) = fm (V X) (V S) := by rw [← M.dist, ← M.dist, t.cong c1]
    have f2 : fm (V X) (V R) = fm (V X) (V U) := by rw [← M.dist, ← M.dist, t.cong c2]
    have c0 : crs (V S - V R) (V U - V R) ≠ 0 := fun e => by
      rw [hc, e] at p; simp [dot, fm] at p
    rw [hc]
    exact (centre_eq (M.one X) (by rw [← M.dist]; exact Real.cosh_pos _) (by rw [sub3, f1, sub_self])
      (by rw [sub3, f2, sub_self]) c0).symm

end EvoluteS

section Evolute

open Filter Topology

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
include ax h9 hi t hS

/-- The centre at r, in coordinates. -/
noncomputable def evo (f f' f'' : ℝ → ℝ) (i r : ℝ) : ℝ × ℝ × ℝ :=
  centre (cv f i r) (crs (cv1 f f' i r) (cv2 f f' f'' i r))

omit ax h9 hi t hS in
theorem evo_perp (f f' f'' : ℝ → ℝ) (i r : ℝ) : fm (evo f f' f'' i r) (cv1 f f' i r) = 0 := by
  rw [evo, centre_fm, show dot (cv1 f f' i r) (crs (cv1 f f' i r) (cv2 f f' f'' i r)) = 0 by
    simp only [dot, crs]; ring, mul_zero]

omit ax h9 hi t hS in
theorem near_mem {a b x : ℝ} (x0 : a < x) (x1 : x < b) : ∀ᶠ r in 𝓝 x, a ≤ r ∧ r ≤ b := by
  filter_upwards [Ioo_mem_nhds x0 x1] with r hr; exact ⟨hr.1.le, hr.2.le⟩

omit h9 hS in
theorem len_nn (X Y : P) : 0 ≤ l X Y := by
  have := mul_nonneg (dnn ax Φ t X Y) hi.le
  simp only [div_mul_cancel₀ _ hi.ne'] at this
  exact this

omit h9 hS in
/-- **The centres of curvature** are points E(r), and γ(r) is at the distance of the radius from them. -/
theorem evolute_points {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G (fun X Y => l X Y / i) A B N V)
    {f f' f'' κ : ℝ → ℝ} {a b : ℝ} {γ : ℝ → P} (c : IsCurve G l A B N f a b γ)
    (hκ : κ = fun x => |Real.sinh (f x / i) * (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2) -
      i * Real.cosh (f x / i) * f'' x| / √((f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3))
    (k1 : ∀ r, a ≤ r → r ≤ b → 1 < κ r) : ∃ E : ℝ → P, ∀ r, a ≤ r → r ≤ b →
      V (E r) = evo f f' f'' i r ∧ Real.cosh (l (E r) (γ r) / i) = fm (evo f f' f'' i r) (cv f i r) ∧
      0 < l (E r) (γ r) ∧ κ r = Real.cosh (l (E r) (γ r) / i) / Real.sinh (l (E r) (γ r) / i) ∧ E r ≠ γ r := by
  have hV : ∀ r, a ≤ r → r ≤ b → V (γ r) = cv f i r := fun r r0 r1 => curve_coord ax Φ hi t M c r0 r1
  have rel := fun r => cv_rel (f := f) (f' := f') hi r
  have cc := fun r r0 r1 => cv_curv (f := f) (f' := f') (f'' := f'') hi (congrFun hκ r) (k1 r r0 r1) rfl
  have ex : ∀ r, ∃ X, a ≤ r → r ≤ b → V X = evo f f' f'' i r := fun r => by
    by_cases h : a ≤ r ∧ r ≤ b
    · have p := (cc r h.1 h.2).1
      obtain ⟨X, hX⟩ := M.surj (evo f f' f'' i r) (centre_one p)
        (upper (centre_one p) (rel r).1 (rel r).2.1 (centre_self p))
      exact ⟨X, fun _ _ => hX⟩
    · exact ⟨A, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose E hE using ex
  refine ⟨E, fun r r0 r1 => ?_⟩
  have e : Real.cosh (l (E r) (γ r) / i) = fm (evo f f' f'' i r) (cv f i r) := by
    rw [M.dist, hE r r0 r1, hV r r0 r1]
  have k := (cc r r0 r1).2
  rw [← evo, ← e] at k
  have k0 := k1 r r0 r1
  have ps : 0 < l (E r) (γ r) := by
    refine lt_of_le_of_ne (len_nn ax Φ hi t _ _) fun z => ?_
    rw [← z, zero_div, Real.cosh_zero] at k; norm_num at k
  have s0 := LFrame.sinh_pos_of_pos (div_pos ps hi)
  refine ⟨hE r r0 r1, e, ps, ?_, fun q => ?_⟩
  · rw [eq_div_iff s0.ne']
    refine (pow_left_inj₀ (by positivity) (Real.cosh_pos _).le two_ne_zero).1 ?_
    rw [mul_pow, ← k, Real.cosh_sq]; ring
  · have z := dself ax Φ t (γ r)
    rw [q] at ps
    exact absurd z (div_pos ps hi).ne'

omit h9 hS in
/-- The derivatives of the centre and of the radius. -/
theorem evolute_deriv {f f' f'' f3 : ℝ → ℝ} {a b x : ℝ} {E γ : ℝ → P} (x0 : a < x) (x1 : x < b)
    (h1 : ∀ r, a ≤ r → r ≤ b → Slope f r (f' r)) (h2 : ∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r))
    (h3 : ∀ r, a ≤ r → r ≤ b → Slope f'' r (f3 r))
    (p : ∀ r, a ≤ r → r ≤ b → 0 < dot (cv f i r) (crs (cv1 f f' i r) (cv2 f f' f'' i r)) ^ 2 *
      fm (crs (cv1 f f' i r) (cv2 f f' f'' i r)) (crs (cv1 f f' i r) (cv2 f f' f'' i r)))
    (ch : ∀ r, a ≤ r → r ≤ b → Real.cosh (l (E r) (γ r) / i) = fm (evo f f' f'' i r) (cv f i r))
    (ps : 0 < l (E x) (γ x)) : ∃ O1 D, D3 (evo f f' f'' i) O1 x ∧ fm O1 (cv1 f f' i x) = 0 ∧
      fm O1 O1 = -D ^ 2 ∧ HasDerivAt (fun r => l (E r) (γ r) / i) D x := by
  obtain ⟨v3, d3⟩ := cv2_D3 (i := i) (h1 x x0.le x1.le).deriv (h2 x x0.le x1.le).deriv (h3 x x0.le x1.le).deriv
  have r := cv_rel (f := f) (f' := f') hi x
  have n1 : cv1 f f' i x ≠ 0 := fun e => by have := r.2.2.2; rw [e] at this; simp [fm] at this
  have d1 := cv_D3 (i := i) (h1 x x0.le x1.le).deriv
  obtain ⟨O1, a1, a2, a3⟩ := centre_deriv x0 x1 (fun r r0 r1 => cv_D3 (h1 r r0 r1).deriv)
    (fun r r0 r1 => cv1_D3 (h1 r r0 r1).deriv (h2 r r0 r1).deriv) d3 r.2.2.1 r.1 n1 p
  change D3 (evo f f' f'' i) O1 x at a1
  have D := a1.fm d1
  rw [evo_perp, add_zero] at D
  obtain ⟨D1, b1, b2⟩ := len_deriv D (d := fun r => l (E r) (γ r) / i) (div_pos ps hi) (by
    filter_upwards [near_mem x0 x1] with r hr
    exact ⟨div_nonneg (len_nn ax Φ hi t _ _) hi.le, ch r hr.1 hr.2⟩)
  refine ⟨O1, D1, a1, a2, ?_, b1⟩
  have s0 := LFrame.sinh_pos_of_pos (div_pos ps hi)
  rw [← evo, ← ch x x0.le x1.le, Real.cosh_sq, add_sub_cancel_right, ← b2] at a3
  refine mul_right_cancel₀ (pow_pos s0 2).ne' ?_
  rw [a3]; ring

omit ax h9 t hS in
theorem slope_scale {g : ℝ → ℝ} {x D : ℝ} (h : HasDerivAt (fun r => g r / i) D x) : Slope g x (i * D) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (h.const_mul i)).congr fun u => ?_
  rw [smul_eq_mul]; field_simp

omit h9 hS in
/-- **The centres of the circles through three points near x.** -/
theorem circles_limit {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G (fun X Y => l X Y / i) A B N V)
    {f f' f'' f3 : ℝ → ℝ} {a b x : ℝ} {γ : ℝ → P} (c : IsCurve G l A B N f a b γ) (x0 : a < x) (x1 : x < b)
    (h1 : ∀ r, a ≤ r → r ≤ b → Slope f r (f' r)) (h2 : ∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r))
    (h3 : ∀ r, a ≤ r → r ≤ b → Slope f'' r (f3 r))
    (p : 0 < dot (cv f i x) (crs (cv1 f f' i x) (cv2 f f' f'' i x)) ^ 2 *
      fm (crs (cv1 f f' i x) (cv2 f f' f'' i x)) (crs (cv1 f f' i x) (cv2 f f' f'' i x)))
    {E : P} (hE : V E = evo f f' f'' i x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
      (∃ O, G.Cong O (γ r) O (γ s) ∧ G.Cong O (γ r) O (γ u)) ∧
      ∀ O, G.Cong O (γ r) O (γ s) → G.Cong O (γ r) O (γ u) → l O E < ε := by
  have hV : ∀ r, a ≤ r → r ≤ b → V (γ r) = cv f i r := fun r r0 r1 => curve_coord ax Φ hi t M c r0 r1
  have d1 : ∀ r, a ≤ r → r ≤ b → D3 (cv f i) (cv1 f f' i r) r := fun r r0 r1 => cv_D3 (h1 r r0 r1).deriv
  have d2 : ∀ r, a ≤ r → r ≤ b → D3 (cv1 f f' i) (cv2 f f' f'' i r) r := fun r r0 r1 =>
    cv1_D3 (h1 r r0 r1).deriv (h2 r r0 r1).deriv
  have pe := one_lt_cosh (div_pos hε hi)
  obtain ⟨v3, d3⟩ := cv2_D3 (i := i) (h1 x x0.le x1.le).deriv (h2 x x0.le x1.le).deriv (h3 x x0.le x1.le).deriv
  obtain ⟨δ, δ0, H⟩ := centre_limit d1 d2 (d1 x x0.le x1.le).cont (d2 x x0.le x1.le).cont d3.cont
    p (sub_pos.2 pe)
  refine ⟨δ, δ0, fun r s u ar rs su ub hr hu => ?_⟩
  obtain ⟨p, q⟩ := H r s u ar rs su ub hr hu
  have vr := hV r ar (rs.le.trans (su.le.trans ub))
  have vs := hV s (ar.trans rs.le) (su.le.trans ub)
  have vu := hV u (ar.trans (rs.le.trans su.le)) ub
  rw [← vr, ← vs, ← vu] at p q
  obtain ⟨a1, a2⟩ := circle_centre ax Φ t M rfl p
  refine ⟨a1, fun X c1 c2 => ?_⟩
  rw [← a2 X c1 c2, ← evo, ← hE, ← M.dist, add_sub_cancel] at q
  by_contra g
  have g := cosh_mono (div_pos hε hi).le (div_le_div_of_nonneg_right (not_lt.1 g) hi.le)
  linarith

omit h9 hS in
/-- **The arc of the evolute** is the difference of the radii. -/
theorem evolute_arc {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G (fun X Y => l X Y / i) A B N V)
    (tri : ∀ X Y Z, l X Z ≤ l X Y + l Y Z) {O : ℝ → ℝ × ℝ × ℝ} {E γ : ℝ → P} {a b s u : ℝ}
    (hE : ∀ r, a ≤ r → r ≤ b → V (E r) = O r) (key : ∀ x, a < x → x < b → ∃ O1 D, D3 O O1 x ∧
      fm O1 O1 = -D ^ 2 ∧ HasDerivAt (fun r => l (E r) (γ r) / i) D x) (s0 : a < s) (su : s < u) (u1 : u < b) :
    (MonotoneOn (fun r => l (E r) (γ r)) (Set.Icc s u) → ArcOf l E s u (l (E u) (γ u) - l (E s) (γ s))) ∧
      (AntitoneOn (fun r => l (E r) (γ r)) (Set.Icc s u) → ArcOf l E s u (l (E s) (γ s) - l (E u) (γ u))) := by
  have self : ∀ X, l X X = 0 := fun X => by
    have := dself ax Φ t X
    simpa [hi.ne'] using this
  have sy : ∀ X Y, l X Y = l Y X := fun X Y => by
    have := dcomm ax Φ t X Y
    simp only [div_left_inj₀ hi.ne'] at this
    exact this
  have K : ∀ x, ∃ D, a < x → x < b → HasDerivAt (fun r => l (E r) (γ r) / i) D x ∧
      ∃ O1, D3 O O1 x ∧ fm O1 O1 = -D ^ 2 := fun x => by
    by_cases h : a < x ∧ x < b
    · obtain ⟨O1, D, a1, a3, a4⟩ := key x h.1 h.2
      exact ⟨D, fun _ _ => ⟨a4, O1, a1, a3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using K
  have main : ∀ {Z : ℝ → ℝ}, (∀ x, s ≤ x → x ≤ u → Slope Z x (i * |D x|)) → ArcOf l E s u (Z u - Z s) := by
    intro Z hZ
    refine arc_of_slope self sy tri su.le (g := fun x => i * |D x|) (fun x x0 x1 ε hε => ?_) hZ
    have y0 := s0.trans_le x0
    have y1 := x1.trans_lt u1
    obtain ⟨-, O1, a1, a3⟩ := hD x y0 y1
    have ex := hE x y0.le y1.le
    obtain ⟨q, -, -⟩ := chord_quot a1 (abs_nonneg (D x)) (by rw [a3, sq_abs]) (u := fun y => l (E x) (E y) / i)
      (fun y => dnn ax Φ t _ _) (by
        filter_upwards [near_mem y0 y1] with y hy
        have e := hE y hy.1 hy.2
        exact ⟨by rw [← e]; exact M.one _, by rw [M.dist, ex, e]⟩)
    rw [Metric.tendsto_nhdsWithin_nhds] at q
    obtain ⟨δ, δ0, Q⟩ := q (ε / i) (div_pos hε hi)
    refine ⟨δ, δ0, fun y _ _ hy => ?_⟩
    by_cases e : y = x
    · rw [e, self]; simp
    have nn := abs_pos.2 (sub_ne_zero.2 e)
    have k := Q (show y ∈ ({x}ᶜ : Set ℝ) from e) hy
    rw [Real.dist_eq] at k
    have z : l (E x) (E y) - i * |D x| * |y - x| = (l (E x) (E y) / i / |y - x| - |D x|) * (i * |y - x|) := by
      field_simp
    rw [z, abs_mul, abs_of_pos (mul_pos hi nn)]
    have := mul_le_mul_of_nonneg_right k.le (mul_pos hi nn).le
    rwa [show ε / i * (i * |y - x|) = ε * |y - x| by field_simp] at this
  have sl := fun x (x0 : s ≤ x) (x1 : x ≤ u) => slope_scale hi (hD x (s0.trans_le x0) (x1.trans_lt u1)).1
  constructor
  · intro m
    refine main (Z := fun r => l (E r) (γ r)) fun x x0 x1 => ?_
    have k := slope_nonneg su x0 x1 m (sl x x0 x1)
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_right k hi)]
    exact sl x x0 x1
  · intro m
    have := main (Z := fun r => -1 * l (E r) (γ r)) fun x x0 x1 => by
      have h := (sl x x0 x1).const_mul (-1)
      have k := slope_nonneg su x0 x1 (fun p hp q hq pq => by
        have := m hp hq pq; simp only at this ⊢; linarith) h
      have : D x ≤ 0 := by
        by_contra g; have := mul_pos hi (not_le.1 g); linarith
      rw [abs_of_nonpos this, show i * -D x = -1 * (i * D x) by ring]
      exact h
    rwa [show -1 * l (E u) (γ u) - -1 * l (E s) (γ s) = l (E s) (γ s) - l (E u) (γ u) by ring] at this

/-- **The evolute**, in lengths l and with the angles of Φ. -/
theorem evolute_exists {A B N : P} (n : ¬ G.Col A B N) {f f' f'' f3 κ : ℝ → ℝ} {a b : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (h1 : ∀ r, a ≤ r → r ≤ b → Slope f r (f' r))
    (h2 : ∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r)) (h3 : ∀ r, a ≤ r → r ≤ b → Slope f'' r (f3 r))
    (hκ : κ = fun x => |Real.sinh (f x / i) * (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2) -
      i * Real.cosh (f x / i) * f'' x| / √((f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3))
    (k1 : ∀ r, a ≤ r → r ≤ b → 1 < κ r) (tri : ∀ X Y Z, l X Z ≤ l X Y + l Y Z) : ∃ E : ℝ → P,
      (∀ x, a < x → x < b →
        (0 < l (E x) (γ x) ∧ κ x = Real.cosh (l (E x) (γ x) / i) / Real.sinh (l (E x) (γ x) / i)) ∧
        (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
          (∃ O, G.Cong O (γ r) O (γ s) ∧ G.Cong O (γ r) O (γ u)) ∧
          ∀ O, G.Cong O (γ r) O (γ s) → G.Cong O (γ r) O (γ u) → l O (E x) < ε) ∧
        Tendsto (fun y => ang ax Φ (E x) (γ x) (γ y)) (𝓝[≠] x) (𝓝 1) ∧
        ∃ D, Slope (fun r => l (E r) (γ r)) x D ∧ (D ≠ 0 → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, y ≠ x → |y - x| < δ →
          E y ≠ E x ∧ ∀ H, IsFoot G (γ x) (E x) H (E y) → l H (E y) ≤ ε * l (E x) (E y))) ∧
      ∀ s u, a < s → s < u → u < b →
        (MonotoneOn (fun r => l (E r) (γ r)) (Set.Icc s u) → ArcOf l E s u (l (E u) (γ u) - l (E s) (γ s))) ∧
        (AntitoneOn (fun r => l (E r) (γ r)) (Set.Icc s u) → ArcOf l E s u (l (E s) (γ s) - l (E u) (γ u))) := by
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n
  have hV : ∀ r, a ≤ r → r ≤ b → V (γ r) = cv f i r := fun r r0 r1 => curve_coord ax Φ hi t M c r0 r1
  have cc := fun r r0 r1 => (cv_curv (f := f) (f' := f') (f'' := f'') hi (congrFun hκ r) (k1 r r0 r1) rfl).1
  obtain ⟨E, H⟩ := evolute_points ax Φ hi t M c hκ k1
  have key := fun x (x0 : a < x) (x1 : x < b) => evolute_deriv ax Φ hi t x0 x1 h1 h2 h3 cc
    (fun r r0 r1 => (H r r0 r1).2.1) (H x x0.le x1.le).2.2.1
  refine ⟨E, fun x x0 x1 => ?_, fun s u s0 su u1 => evolute_arc ax Φ hi t M tri
    (fun r r0 r1 => (H r r0 r1).1) (fun x x0 x1 => ?_) s0 su u1⟩
  swap
  · obtain ⟨O1, D, a1, -, a3, a4⟩ := key x x0 x1
    exact ⟨O1, D, a1, a3, a4⟩
  obtain ⟨eE, -, e1, e2, ne⟩ := H x x0.le x1.le
  have r := cv_rel (f := f) (f' := f') hi x
  refine ⟨⟨e1, e2⟩, fun ε hε => circles_limit ax Φ hi t M c x0 x1 h1 h2 h3 (cc x x0.le x1.le) eE hε, ?_, ?_⟩
  · refine right_limit ax h9 Φ t hS M (cv_D3 (h1 x x0.le x1.le).deriv) r.2.2.2 ?_ ne r.2.2.1 ?_
    · filter_upwards [near_mem x0 x1] with y hy; exact hV y hy.1 hy.2
    · rw [eE]; exact evo_perp _ _ _ _ _
  · obtain ⟨O1, D, a1, a2, a3, a4⟩ := key x x0 x1
    refine ⟨i * D, slope_scale hi a4, fun hD ε hε => ?_⟩
    have D0 : D ≠ 0 := fun e => hD (by rw [e, mul_zero])
    have n1 : cv1 f f' i x ≠ 0 := fun e => by have := r.2.2.2; rw [e] at this; simp [fm] at this
    have T := touch_limit ax h9 Φ t hS M a1 (abs_pos.2 D0) (by rw [a3, sq_abs]) (X := E)
      (by filter_upwards [near_mem x0 x1] with y hy; exact (H y hy.1 hy.2).1)
      ne.symm n1 (by rw [hV x x0.le x1.le, fm_comm]; exact r.2.2.1) (by rw [fm_comm]; exact evo_perp _ _ _ _ _)
      (by rw [fm_comm]; exact a2) hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at T
    obtain ⟨δ, δ0, T⟩ := T
    refine ⟨δ, δ0, fun y hy hd => ?_⟩
    obtain ⟨b1, b2⟩ := T (y := y) hd hy
    refine ⟨b1, fun H hH => ?_⟩
    have := b2 H hH
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hi] at this
    exact this

end Evolute

namespace LFrame

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §32, III: evolutes and evolvents** ("curvaturae, evolutae, evolventesque linearum
qualiumvis") in a plane of S.  Bolyai only names them.  Let y = f(x) be a curve γ as in `bolyai_32_curvature`,
with three derivatives, whose curvature κ is more than 1 from a to b, so that it is curved like circles.
(Where κ ≤ 1 there is no centre: the curve is curved like L or like a line at a constant distance.)
Then for a < x < b there is a point E(x), and with ρ(x) the distance of E(x) and γ(x):
1. ρ > 0 and coth(ρ/i) = κ: it is the radius of curvature.
2. Three points of the curve near x have a circle through them, and its centre tends to E(x).
3. E(x) lies on the **normal** of the curve: the angle of the line from γ(x) to E(x) with the chord from γ(x)
   tends to a right angle.
4. ρ has a slope D at x; if D ≠ 0, the normal **touches** the evolute at E(x): the distance of the next points
   E(y) from the normal is as small as we please against the chord of E(x) and E(y).
5. While ρ grows, or while it falls, **the arc of the evolute is the difference of the two radii**.
So the curve γ is an evolvent of E: γ(x) is on the tangent of E at E(x), at a distance that grows by the arc,
like the end of a thread that is unwound from E. -/
theorem bolyai_32_evolute (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame) {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) {A B N : {X : P // G.Cong X P0 X Q0}}
      {f f' f'' f3 bh sh κ : ℝ → ℝ} {a b : ℝ} {γ : ℝ → {X : P // G.Cong X P0 X Q0}},
      ¬ (G.planeG P0 Q0).Col A B N → IsCurve (G.planeG P0 Q0) l A B N f a b γ →
      (∀ r, a ≤ r → r ≤ b → Slope f r (f' r)) → (∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r)) →
      (∀ r, a ≤ r → r ≤ b → Slope f'' r (f3 r)) →
      bh = (fun x => 1 / 2 * (Real.exp (f x / i) + Real.exp (-(f x / i)))) →
      sh = (fun x => 1 / 2 * (Real.exp (f x / i) - Real.exp (-(f x / i)))) →
      κ = (fun x => |sh x * (2 * f' x ^ 2 + bh x ^ 2) - i * bh x * f'' x| / √((f' x ^ 2 + bh x ^ 2) ^ 3)) →
      (∀ r, a ≤ r → r ≤ b → 1 < κ r) →
      ∃ (E : ℝ → {X : P // G.Cong X P0 X Q0}) (ρ : ℝ → ℝ), (ρ = fun x => l (E x) (γ x)) ∧
        (∀ x, a < x → x < b →
          -- 1. the radius
          (0 < ρ x ∧ κ x = Real.cosh (ρ x / i) / Real.sinh (ρ x / i)) ∧
          -- 2. the centre
          (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
            (∃ O, (G.planeG P0 Q0).Cong O (γ r) O (γ s) ∧ (G.planeG P0 Q0).Cong O (γ r) O (γ u)) ∧
            ∀ O, (G.planeG P0 Q0).Cong O (γ r) O (γ s) → (G.planeG P0 Q0).Cong O (γ r) O (γ u) →
              l O (E x) < ε) ∧
          -- 3. the normal
          Tendsto (fun y => ang axT Φ (E x) (γ x) (γ y)) (𝓝[≠] x) (𝓝 1) ∧
          -- 4. it touches the evolute
          ∃ D, Slope ρ x D ∧ (D ≠ 0 → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, y ≠ x → |y - x| < δ →
            E y ≠ E x ∧ ∀ H, IsFoot (G.planeG P0 Q0) (γ x) (E x) H (E y) → l H (E y) ≤ ε * l (E x) (E y))) ∧
        -- 5. the arc
        ∀ s u, a < s → s < u → u < b →
          (MonotoneOn ρ (Set.Icc s u) → ArcOf l E s u (ρ u - ρ s)) ∧
          (AntitoneOn ρ (Set.Icc s u) → ArcOf l E s u (ρ s - ρ u)) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 Φ {l} hl {A B N f f' f'' f3 bh sh κ a b γ} n c h1 h2 h3 hb hs hκ k1 => ?_⟩
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  subst hl
  have ch : ∀ z : ℝ, 1 / 2 * (Real.exp z + Real.exp (-z)) = Real.cosh z := fun z => by rw [Real.cosh_eq]; ring
  have shh : ∀ z : ℝ, 1 / 2 * (Real.exp z - Real.exp (-z)) = Real.sinh z := fun z => by rw [Real.sinh_eq]; ring
  simp only [hb, hs, ch, shh] at hκ
  obtain ⟨E, e1, e2⟩ := evolute_exists axT h9 Φ hi t hT n c h1 h2 h3 hκ k1
    (fun X Y W => LFrame.len_tri ax hup hn (L.amFrame ax) _ _ _)
  exact ⟨E, _, rfl, e1, e2⟩

end LFrame

end Tarski
end Bolyai.Absolute
