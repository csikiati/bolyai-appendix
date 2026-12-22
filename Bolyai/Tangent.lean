import Bolyai.Sphere

/-!
# Any curve y = f(x): tangent, length and area (§32, I–III)

* `LFrame.bolyai_32_curve`: Bolyai's general remarks, in S, with bh = ½(e^{y/i} + e^{−y/i}) dx.
  The chord from a point b of the curve tends to the tangent, with tang hbg = lim dy/bh;
  dz² : (dy² + bh²) tends to 1; "inde z integratione reperitur"; and du/dx tends to hfcbh/dx,
  "unde u integrando prodit".
* `LFrame.bolyai_32_L`: his example, the L-line: dy/dx, dz/dx and the length z = i√(X² − 1).

The tools:
* `Slope`: the limit of dy/dx, the derivative; `Slope.comp`, `slope_exp`, `slope_log`;
* `creep`: what holds near every point and can be composed holds for the whole interval.
  It takes the place of the integral;
* `small_triangle`: from sinh² ½dz = sinh² ½dy + cosh y₁ cosh y₂ sinh² ½dx to lim dz : dx;
* `law_cos`: the law of cosines of S;
* `tube_two`: the chord and the angle of two points, by their coordinates;
* `ArcOf`: the length of a curve, the least upper bound of the inscribed polygons;
* `AreaUnder`: the area under a curve, by its properties;
* `arc_of_slope`, `area_of_slope`: from the slope to the length and to the area.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Slopes, and creeping along an interval -/

section RealCurves

open Filter Topology

/-- **dy/dx → D at x**, for y = f(x): the limit of the quotient of the increments as dx tends to 0. (This
is the derivative of f at x.) -/
def Slope (f : ℝ → ℝ) (x D : ℝ) : Prop :=
  Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 D)

/-- The same with ε and δ, for increments of either sign. -/
theorem Slope.near {f : ℝ → ℝ} {x D : ℝ} (h : Slope f x D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ t, |t - x| < δ → |f t - f x - D * (t - x)| ≤ ε * |t - x| := by
  rw [Slope, Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, d0, H⟩ := h ε hε
  refine ⟨δ, d0, fun t ht => ?_⟩
  by_cases e : t = x
  · rw [e]; simp
  have n : t - x ≠ 0 := sub_ne_zero.2 e
  have k := H (show t - x ∈ ({0}ᶜ : Set ℝ) from n) (by rw [Real.dist_eq, sub_zero]; exact ht)
  rw [Real.dist_eq, add_sub_cancel] at k
  have q : f t - f x - D * (t - x) = ((f t - f x) / (t - x) - D) * (t - x) := by field_simp
  rw [q, abs_mul]
  exact mul_le_mul_of_nonneg_right k.le (abs_nonneg _)

/-- A function with a slope is continuous. -/
theorem Slope.cont {f : ℝ → ℝ} {x D : ℝ} (h : Slope f x D) : Tendsto f (𝓝 x) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, d0, H⟩ := h.near one_pos
  have p : 0 < |D| + 2 := by have := abs_nonneg D; linarith
  refine ⟨min δ (ε / (|D| + 2)), lt_min d0 (div_pos hε p), fun {t} ht => ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have h1 := H t (lt_of_lt_of_le ht (min_le_left _ _))
  have h2 := lt_of_lt_of_le ht (min_le_right _ _)
  rw [lt_div_iff₀ p] at h2
  have h3 : |f t - f x| ≤ |f t - f x - D * (t - x)| + |D * (t - x)| := by
    have := abs_add_le (f t - f x - D * (t - x)) (D * (t - x))
    rwa [sub_add_cancel] at this
  rw [abs_mul] at h3
  linarith [abs_nonneg (t - x)]

/-- **Creeping along an interval**: a relation that can be composed, and that holds for the short
intervals around every point, holds for the whole interval. -/
theorem creep {R : ℝ → ℝ → Prop} {s t : ℝ} (hst : s ≤ t)
    (tr : ∀ {u v w}, s ≤ u → u ≤ v → v ≤ w → w ≤ t → R u v → R v w → R u w)
    (loc : ∀ x, s ≤ x → x ≤ t → ∃ δ, 0 < δ ∧ ∀ u v, s ≤ u → v ≤ t → x - δ < u → u ≤ x → x ≤ v →
      v < x + δ → R u v) : R s t := by
  let S : Set ℝ := {v | s ≤ v ∧ v ≤ t ∧ R s v}
  have hs : s ∈ S := by
    obtain ⟨δ, d0, H⟩ := loc s le_rfl hst
    exact ⟨le_rfl, hst, H s s le_rfl hst (by linarith) le_rfl le_rfl (by linarith)⟩
  have bd : BddAbove S := ⟨t, fun v h => h.2.1⟩
  have c0 : s ≤ sSup S := le_csSup bd hs
  have c1 : sSup S ≤ t := csSup_le ⟨s, hs⟩ fun v h => h.2.1
  obtain ⟨δ, d0, H⟩ := loc _ c0 c1
  obtain ⟨u, hu, lu⟩ := exists_lt_of_lt_csSup ⟨s, hs⟩ (show sSup S - δ < sSup S by linarith)
  have uc : u ≤ sSup S := le_csSup bd hu
  have step : ∀ v, sSup S ≤ v → v ≤ t → v < sSup S + δ → R s v := fun v h1 h2 h3 =>
    tr le_rfl hu.1 (uc.trans h1) h2 hu.2.2 (H u v hu.1 h2 lu uc h1 h3)
  have e : sSup S = t := by
    by_contra ne
    have lt : sSup S < t := lt_of_le_of_ne c1 ne
    obtain ⟨v, v1, v2⟩ : ∃ v, v = min t (sSup S + δ / 2) ∧ sSup S < v :=
      ⟨_, rfl, lt_min lt (by linarith)⟩
    have v3 : v ≤ t := by rw [v1]; exact min_le_left _ _
    have v4 : v ≤ sSup S + δ / 2 := by rw [v1]; exact min_le_right _ _
    have : v ∈ S := ⟨c0.trans v2.le, v3, step v v2.le v3 (by linarith)⟩
    exact absurd (le_csSup bd this) (not_le.2 v2)
  have := step t e.le le_rfl (by linarith)
  exact this

/-- **From the slopes to the increments**: if the slope of f stays within ε of D, so does its chord. -/
theorem chord_slope {f f' : ℝ → ℝ} {s t D ε : ℝ} (hst : s ≤ t)
    (h : ∀ x, s ≤ x → x ≤ t → Slope f x (f' x)) (b : ∀ x, s ≤ x → x ≤ t → |f' x - D| ≤ ε) :
    |f t - f s - D * (t - s)| ≤ ε * (t - s) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, k0, k1⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (t - s) ≤ η := by
    have p : 0 < t - s + 1 := by linarith
    refine ⟨η / (t - s + 1), div_pos hη p, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ p]
    linarith
  have key : |f t - f s - D * (t - s)| ≤ (ε + κ) * (t - s) := by
    refine creep (R := fun u v => |f v - f u - D * (v - u)| ≤ (ε + κ) * (v - u)) hst ?_ ?_
    · intro u v w _ _ _ _ h1 h2
      have := abs_add_le (f v - f u - D * (v - u)) (f w - f v - D * (w - v))
      rw [show f v - f u - D * (v - u) + (f w - f v - D * (w - v)) = f w - f u - D * (w - u) by ring]
        at this
      linarith
    · intro x x0 x1
      obtain ⟨δ, d0, H⟩ := (h x x0 x1).near k0
      have B := b x x0 x1
      have one : ∀ y, |y - x| < δ → |f y - f x - D * (y - x)| ≤ (ε + κ) * |y - x| := fun y hy => by
        have h1 := H y hy
        have h2 := abs_add_le (f y - f x - f' x * (y - x)) ((f' x - D) * (y - x))
        rw [show f y - f x - f' x * (y - x) + (f' x - D) * (y - x) = f y - f x - D * (y - x) by ring,
          abs_mul] at h2
        have := mul_le_mul_of_nonneg_right B (abs_nonneg (y - x))
        linarith
      refine ⟨δ, d0, fun u v _ _ u1 u2 v1 v2 => ?_⟩
      have a1 := one u (by rw [abs_lt]; constructor <;> linarith)
      have a2 := one v (by rw [abs_lt]; constructor <;> linarith)
      rw [abs_of_nonpos (show u - x ≤ 0 by linarith), ← abs_neg] at a1
      rw [abs_of_nonneg (show 0 ≤ v - x by linarith)] at a2
      have := abs_add_le (-(f u - f x - D * (u - x))) (f v - f x - D * (v - x))
      rw [show -(f u - f x - D * (u - x)) + (f v - f x - D * (v - x)) = f v - f u - D * (v - u) by ring]
        at this
      linarith
  linarith

/-! #### The small triangle -/

variable {α : Type*} {F : Filter α}

/-- In the small sinh v may be put for v. -/
theorem sinh_ratio {u v : α → ℝ} {D : ℝ} (hu : Tendsto u F (𝓝 0)) (h0 : ∀ᶠ a in F, u a ≠ 0)
    (h : Tendsto (fun a => v a / u a) F (𝓝 D)) :
    Tendsto (fun a => Real.sinh (v a) / u a) F (𝓝 D) := by
  have hv : Tendsto v F (𝓝 0) := by
    have := h.mul hu
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [h0] with a ha
    field_simp
  have bound : ∀ x : ℝ, |Real.sinh x - x| ≤ |x| * (Real.cosh x - 1) := by
    have pos : ∀ x : ℝ, 0 ≤ x → |Real.sinh x - x| ≤ |x| * (Real.cosh x - 1) := fun x hx => by
      have a := self_le_sinh hx
      have b := sinh_le_mul_cosh hx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]; linarith
    intro x
    rcases le_total 0 x with hx | hx
    · exact pos x hx
    · have := pos (-x) (by linarith)
      rw [Real.sinh_neg, Real.cosh_neg, abs_neg, ← abs_neg] at this
      rwa [show -(-Real.sinh x - -x) = Real.sinh x - x by ring] at this
  have hc : Tendsto (fun a => |v a / u a| * (Real.cosh (v a) - 1)) F (𝓝 0) := by
    have c := (Real.continuous_cosh.tendsto 0).comp hv
    rw [Real.cosh_zero] at c
    have := h.abs.mul (c.sub_const 1)
    simpa using this
  have z : Tendsto (fun a => Real.sinh (v a) / u a - v a / u a) F (𝓝 0) := by
    refine squeeze_zero_norm (fun a => ?_) hc
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (bound _) (abs_nonneg _)
  have := z.add h
  simpa using this

/-- **The small triangle** ("Demonstrari potest, esse dz² / (dy² + bh²) → 1"): if dx = u and dy = v
tend to 0 with v : u → D, and the side e over them is given by
sinh² ½e = sinh² ½v + cosh y₁ cosh y₂ sinh² ½u, then e : |u| → √(D² + cosh² y). -/
theorem small_triangle {u v y1 y2 e : α → ℝ} {D Y : ℝ} (hu : Tendsto u F (𝓝 0))
    (h0 : ∀ᶠ a in F, u a ≠ 0) (hv : Tendsto (fun a => v a / u a) F (𝓝 D)) (h1 : Tendsto y1 F (𝓝 Y))
    (h2 : Tendsto y2 F (𝓝 Y)) (e0 : ∀ᶠ a in F, 0 ≤ e a)
    (h : ∀ᶠ a in F, Real.sinh (e a / 2) ^ 2 =
      Real.sinh (v a / 2) ^ 2 + Real.cosh (y1 a) * Real.cosh (y2 a) * Real.sinh (u a / 2) ^ 2) :
    Tendsto (fun a => e a / |u a|) F (𝓝 √(D ^ 2 + Real.cosh Y ^ 2)) := by
  have hu2 : Tendsto (fun a => u a / 2) F (𝓝 0) := by simpa using hu.div_const 2
  have n2 : ∀ᶠ a in F, u a / 2 ≠ 0 := by
    filter_upwards [h0] with a ha; exact div_ne_zero ha two_ne_zero
  have r1 := sinh_ratio (v := fun a => v a / 2) hu2 n2 (hv.congr fun a => by
    rw [div_div_div_cancel_right₀ two_ne_zero])
  have r2 := sinh_ratio (v := fun a => u a / 2) (D := 1) hu2 n2 (tendsto_const_nhds.congr' (by
    filter_upwards [n2] with a ha; rw [div_self ha]))
  have c1 := (Real.continuous_cosh.tendsto Y).comp h1
  have c2 := (Real.continuous_cosh.tendsto Y).comp h2
  have lim := (r1.pow 2).add ((c1.mul c2).mul (r2.pow 2))
  rw [one_pow, mul_one, ← pow_two] at lim
  -- the ratio of sinh ½e
  have r3 : Tendsto (fun a => Real.sinh (e a / 2) / |u a / 2|) F (𝓝 √(D ^ 2 + Real.cosh Y ^ 2)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp lim).congr' ?_
    filter_upwards [h, e0, n2] with a ha ea na
    have s := sinh_nn (show 0 ≤ e a / 2 by linarith)
    have p := abs_pos.2 na
    change √((Real.sinh (v a / 2) / (u a / 2)) ^ 2 + Real.cosh (y1 a) * Real.cosh (y2 a) *
      (Real.sinh (u a / 2) / (u a / 2)) ^ 2) = _
    rw [show (Real.sinh (v a / 2) / (u a / 2)) ^ 2 + Real.cosh (y1 a) * Real.cosh (y2 a) *
      (Real.sinh (u a / 2) / (u a / 2)) ^ 2 = (Real.sinh (e a / 2) / |u a / 2|) ^ 2 by
        rw [div_pow _ |u a / 2|, sq_abs, ha, div_pow, div_pow]; ring]
    exact Real.sqrt_sq (div_nonneg s p.le)
  -- sinh ½e → 0, so cosh ½e → 1
  have s0 : Tendsto (fun a => Real.sinh (e a / 2)) F (𝓝 0) := by
    have := r3.mul hu2.abs
    rw [abs_zero, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [n2] with a na
    exact div_mul_cancel₀ _ (abs_pos.2 na).ne'
  have k0 : Tendsto (fun a => Real.cosh (e a / 2)) F (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto _).comp ((s0.pow 2).add_const 1)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sqrt_one] at this
    refine this.congr fun a => ?_
    change √(Real.sinh (e a / 2) ^ 2 + 1) = _
    rw [← Real.cosh_sq]; exact Real.sqrt_sq (Real.cosh_pos _).le
  have low := r3.div k0 one_ne_zero
  rw [div_one] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low r3 ?_ ?_
  · filter_upwards [e0, n2] with a ea na
    have p := abs_pos.2 na
    have b := sinh_le_mul_cosh (show 0 ≤ e a / 2 by linarith)
    have : e a / |u a| = (e a / 2) / |u a / 2| := by
      rw [abs_div, abs_two, div_div_div_cancel_right₀ two_ne_zero]
    rw [this]
    change Real.sinh (e a / 2) / |u a / 2| / Real.cosh (e a / 2) ≤ _
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ p.le
    rwa [div_le_iff₀ (Real.cosh_pos _)]
  · filter_upwards [e0, n2] with a ea na
    have p := abs_pos.2 na
    have b := self_le_sinh (show 0 ≤ e a / 2 by linarith)
    have : e a / |u a| = (e a / 2) / |u a / 2| := by
      rw [abs_div, abs_two, div_div_div_cancel_right₀ two_ne_zero]
    rw [this]
    exact div_le_div_of_nonneg_right b p.le

end RealCurves

/-! ### The law of cosines in S -/

section LawCos

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
include ax h9 t

/-- **The law of cosines of S**: cosh a = cosh b cosh c − sinh b sinh c cos α, lengths in units of i. -/
theorem law_cos (hS : G.SPar) {A B C : P} (n : ¬ G.Col A B C) :
    Real.cosh (d B C) = Real.cosh (d A B) * Real.cosh (d A C) -
      Real.sinh (d A B) * Real.sinh (d A C) * Real.cos (Real.pi / 2 * ang ax Φ B A C) := by
  obtain ⟨hAB, hAC, -⟩ := ncne ax n
  have cm : ∀ X Y : P, d X Y = d Y X := fun X Y => t.cong (ax.h1 X Y)
  obtain ⟨H, cH, p⟩ := foot_ex ax C A B
  have hCH : H ≠ C := fun e => n (by rw [← e]; exact cH)
  -- the side a over the foot
  have side : ∀ {W}, G.Col A B W → W ≠ H → Real.cosh (d W C) = Real.cosh (d C H) * Real.cosh (d W H) :=
    fun {W} cW hW => t.pyth (fun k => hCH (((per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W cW) k).resolve_left hW).symm)) (p W cW)
  have zero : ∀ X : P, d X X = 0 := fun X => by
    have := t.add (betl ax X X); linarith
  have cBC : Real.cosh (d B C) = Real.cosh (d C H) * Real.cosh (d B H) := by
    by_cases h : B = H
    · rw [h, zero, Real.cosh_zero, mul_one, cm C H]
    · exact side (crr ax _ _) h
  by_cases hHA : H = A
  · have a : ang ax Φ B A C = 1 := ang_right ax h9 Φ (by rw [← hHA]; exact p B (crr ax _ _)) hAB.symm hAC.symm
    rw [a, mul_one, Real.cos_pi_div_two, mul_zero, sub_zero, cBC, hHA, cm C A, cm B A, mul_comm]
  have nH : ¬ G.Col A H C := fun k => n (c3 ax (Ne.symm hHA) (cll ax _ _) (by cp ax cH) k)
  have cAC := side (cll ax _ _) (Ne.symm hHA)
  have co := trig_cos ax h9 Φ t hS nH (p A (cll ax _ _))
  have cma := ang_comm ax Φ (X := C) (Y := A) (Z := H) (fun k => nH (by cp ax k))
  rw [cma] at co
  by_cases b : G.Bet H A B
  · have s : ang ax Φ H A C + ang ax Φ C A B = 2 :=
      Φ.ameas_supp ax h9 (A := H) (B := A) (C := C) (D := B) nH b hAB.symm
    have c := ang_comm ax Φ (X := C) (Y := A) (Z := B) (fun k => n (by cp ax k))
    have e : Real.cos (Real.pi / 2 * ang ax Φ B A C) = -Real.cos (Real.pi / 2 * ang ax Φ H A C) := by
      rw [show ang ax Φ B A C = 2 - ang ax Φ H A C by linarith,
        show Real.pi / 2 * (2 - ang ax Φ H A C) = Real.pi - Real.pi / 2 * ang ax Φ H A C by ring,
        Real.cos_pi_sub]
    have l := t.add b
    rw [cBC, e, cAC, cm B H, l, Real.cosh_add, cm H A]
    linear_combination -(Real.sinh (d A B)) * co
  · have o : G.Out A H B := by
      rcases cH with k | k | k
      · exact ⟨hHA, hAB.symm, Or.inr k⟩
      · exact ⟨hHA, hAB.symm, Or.inl (bs ax k)⟩
      · exact absurd k b
    have e := ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := H) (Z' := C) (fun k => n (by cp ax k)) o
      (orefl ax hAC.symm)
    have l : Real.cosh (d B H) = Real.cosh (d A B - d A H) := by
      rcases o.2.2 with k | k
      · have := t.add k; rw [cm B H, show d H B = d A B - d A H by linarith]
      · have := t.add k; rw [show d A B - d A H = -d B H by linarith, Real.cosh_neg]
    rw [cBC, e, cAC, l, Real.cosh_sub]
    linear_combination (Real.sinh (d A B)) * co

/-- **Two points over a line**: hx and ky are perpendicular to hk, on one side.  Then
cosh xy = cosh hx cosh ky cosh hk − sinh hx sinh ky, and the angle hxy is given too. -/
theorem over_line (hS : G.SPar) {X H K Y : P} (hHK : H ≠ K) (hX : X ≠ H) (hY : Y ≠ K)
    (pX : G.Per X H K) (pY : G.Per H K Y) (os : G.OS H K X Y) :
    Real.cosh (d X Y) = Real.cosh (d H X) * Real.cosh (d K Y) * Real.cosh (d H K) -
        Real.sinh (d H X) * Real.sinh (d K Y) ∧
      Real.cos (Real.pi / 2 * ang ax Φ H X Y) * Real.sinh (d X Y) =
        Real.sinh (d H X) * Real.cosh (d K Y) * (Real.cosh (d H K) - 1) -
          Real.sinh (d K Y - d H X) := by
  have cm : ∀ X Y : P, d X Y = d Y X := fun X Y => t.cong (ax.h1 X Y)
  obtain ⟨-, n1, -, s, -⟩ := right_quad ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX)
    (os_symm (os_swap ax.h3 ax.h4 ax.h6 ax.h7 os))
  have nK : ¬ G.Col H K Y := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY k).elim hHK hY
  have py := t.pyth nK pY
  have si := trig_sin ax h9 Φ t hS nK pY
  have nXY : ¬ G.Col H X Y := fun k => n1 (by cp ax k)
  have c1 := ang_comm ax Φ (X := X) (Y := H) (Z := Y) nXY
  have c2 := ang_comm ax Φ (X := K) (Y := H) (Z := Y) (fun k => nK (by cp ax k))
  have lc := law_cos ax h9 Φ t hS nXY
  have e : Real.cos (Real.pi / 2 * ang ax Φ X H Y) = Real.sin (Real.pi / 2 * ang ax Φ Y H K) := by
    rw [show ang ax Φ X H Y = 1 - ang ax Φ Y H K by linarith, mul_sub, mul_one,
      Real.cos_pi_div_two_sub]
  have F1 : Real.cosh (d X Y) = Real.cosh (d H X) * Real.cosh (d K Y) * Real.cosh (d H K) -
      Real.sinh (d H X) * Real.sinh (d K Y) := by
    rw [lc, e, py, ← cm K Y] at *
    linear_combination Real.sinh (d H X) * si
  refine ⟨F1, ?_⟩
  have lc2 := law_cos ax h9 Φ t hS (A := X) (B := H) (C := Y) (fun k => nXY (by cp ax k))
  have sX := trig_sinh_pos ax Φ t hX.symm
  rw [cm X H] at lc2
  refine mul_left_cancel₀ sX.ne' ?_
  have q := Real.cosh_sq (d H X)
  rw [cm Y K] at py
  rw [Real.sinh_sub]
  linear_combination lc2 - py + Real.cosh (d H X) * F1 +
    Real.cosh (d K Y) * Real.cosh (d H K) * q

end LawCos

/-! ### Points over a line, by their coordinates -/

section TubeTwo

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
include ax h9 hi t hS

omit h9 hS in
/-- Distances on a ray. -/
theorem ray_dist {A B U V : P} {u v : ℝ} (oU : G.OnRay A B U) (oV : G.OnRay A B V) (eU : l A U = u)
    (eV : l A V = v) : l U V = |v - u| := by
  rcases oU with k | k
  · rw [k, tself ax hi t] at eU
    rw [k, eV, ← eU, sub_zero, abs_of_nonneg (by rw [← eV]; exact tnn ax hi t _ _)]
  rcases oV with k' | k'
  · rw [k', tself ax hi t] at eV
    rw [k', (tcong hi t).1 (ax.h1 U A), eU, ← eV, zero_sub, abs_neg,
      abs_of_nonneg (by rw [← eU]; exact tnn ax hi t _ _)]
  rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm k')).2.2 with b | b
  · have a := tadd hi t b
    rw [abs_of_nonneg (by linarith [tnn ax hi t U V])]; linarith
  · have a := tadd hi t b
    rw [(tcong hi t).1 (ax.h1 U V), abs_of_nonpos (by linarith [tnn ax hi t V U])]; linarith

/-- **Two points by their coordinates**: x at the height r over the abscissa s, y at r′ over s′.  The
chord, and the angle that it makes with the ordinate at x. -/
theorem tube_two {A B N X Y H : P} (hAB : A ≠ B) {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : s ≠ s') (pX : AtTube G l A B N r s X) (pY : AtTube G l A B N r' s' Y)
    (pH : AtTube G l A B N 0 s H) :
    Real.cosh (l X Y / i) = Real.cosh (r / i) * Real.cosh (r' / i) * Real.cosh ((s' - s) / i) -
        Real.sinh (r / i) * Real.sinh (r' / i) ∧
      Real.cos (Real.pi / 2 * ang ax Φ H X Y) * Real.sinh (l X Y / i) =
        Real.sinh (r / i) * Real.cosh (r' / i) * (Real.cosh ((s' - s) / i) - 1) -
          Real.sinh ((r' - r) / i) := by
  obtain ⟨H1, cH1, p1⟩ := foot_ex ax X A B
  obtain ⟨K, cK, q⟩ := foot_ex ax Y A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH1, p1⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pY ⟨cK, q⟩
  -- the foot of x is the given one
  obtain ⟨H2, oH2, f1, -, f2, -⟩ := pH
  have hH2 : H2 = H := teq hi t f2
  rw [hH2] at oH2 f1
  have ray := fun {U V : P} {u v : ℝ} => ray_dist ax Φ hi t (A := A) (B := B) (U := U) (V := V) (u := u) (v := v)
  have h1 : H1 = H := teq hi t (by rw [ray o oH2 e1 f1, sub_self, abs_zero])
  rw [h1] at cH1 p1 o e1 e2 d
  have lHK := ray o o' e1 e1'
  have hHK : H ≠ K := fun k => by
    rw [k, tself ax hi t] at lHK
    exact hs (sub_eq_zero.1 (abs_eq_zero.1 lHK.symm)).symm
  have hX : X ≠ H := fun k => by rw [k, tself ax hi t] at e2; linarith
  have hY : Y ≠ K := fun k => by rw [k, tself ax hi t] at e2'; linarith
  have os := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d.resolve_left hX)) (d'.resolve_left hY)
  have k := over_line ax h9 Φ t hS hHK hX hY (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p1 K cK)) (q H cH1)
    (os_sameline ax hAB hHK cH1 cK os)
  simp only [e2, e2', lHK] at k
  have c : Real.cosh (|s' - s| / i) = Real.cosh ((s' - s) / i) := by
    have : |s' - s| / i = |(s' - s) / i| := by rw [abs_div, abs_of_pos hi]
    rw [this, Real.cosh_abs]
  rw [c] at k
  rw [sub_div r' r i]
  exact k

omit h9 hS in
/-- The point at given coordinates is one point. -/
theorem tube_one (h9 : G.A9) {A B N X X' : P} (hAB : A ≠ B) {r s : ℝ} (hr : 0 < r)
    (pX : AtTube G l A B N r s X) (pX' : AtTube G l A B N r s X') : X = X' := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨K, cK, q⟩ := foot_ex ax X' A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH, p⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pX' ⟨cK, q⟩
  have hHK : H = K := by
    rcases o with k | k
    · rw [k, tself ax hi t] at e1
      rw [k]; exact teq hi t (by rw [e1', e1])
    rcases o' with k' | k'
    · rw [k', tself ax hi t] at e1'
      rw [k']; exact (teq hi t (by rw [e1, e1'])).symm
    · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm k')) ((tcong hi t).2 (by rw [e1, e1']))
  subst hHK
  have hX : X ≠ H := fun k => by rw [k, tself ax hi t] at e2; linarith
  have hX' : X' ≠ H := fun k => by rw [k, tself ax hi t] at e2'; linarith
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ W ≠ H := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k.symm)⟩
    · exact ⟨A, cll ax _ _, h⟩
  exact perp_unique ax h9 (p W cW) (q W cW) ((tcong hi t).2 (by rw [e2, e2']))
    (os_sameline ax hAB hW cW cH (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d.resolve_left hX)) (d'.resolve_left hX')))

omit h9 hS in
/-- The foot of the ordinate. -/
theorem tube_foot_ex {A B N X : P} {r s : ℝ} (p : AtTube G l A B N r s X) :
    ∃ H, AtTube G l A B N 0 s H := by
  obtain ⟨H, o, e, -, -, -⟩ := p
  exact ⟨H, H, o, e, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W H, tself ax hi t H, Or.inl rfl⟩

end TubeTwo

/-! ### A curve y = f(x) -/

section Curve

open Filter Topology

/-- The length of a curve γ from s to t: the least number not less than any inscribed polygon. -/
def ArcOf (l : P → P → ℝ) (γ : ℝ → P) (s t c : ℝ) : Prop :=
  IsLUB {a | ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = s ∧ x n = t ∧ (∀ k < n, x k ≤ x (k + 1)) ∧
    a = ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1)))} c

/-- **The area u under a curve y = f(x)**, from any abscissa to any other in [a, b]: areas add up, and
the area over a piece lies between those of the figures cabdc (§32, III) below and above it.  S p q s
says that s is the area of the figure over the length p up to the distance q. -/
structure AreaUnder (S : ℝ → ℝ → ℝ → Prop) (f : ℝ → ℝ) (a b : ℝ) (U : ℝ → ℝ → ℝ) : Prop where
  add : ∀ {s t r}, a ≤ s → s ≤ t → t ≤ r → r ≤ b → U s r = U s t + U t r
  low : ∀ {s t q c}, a ≤ s → s < t → t ≤ b → 0 < q → (∀ x, s ≤ x → x ≤ t → q ≤ f x) →
    S (t - s) q c → c ≤ U s t
  up : ∀ {s t q c}, a ≤ s → s < t → t ≤ b → 0 < q → (∀ x, s ≤ x → x ≤ t → f x ≤ q) →
    S (t - s) q c → U s t ≤ c

section Rect

variable {l : P → P → ℝ} {γ : ℝ → P}

/-- **"Inde z integratione reperitur"**: if near every x the chord is nearly g(x)|dx|, and Z is a
function with the slope g, then the length of the curve is the increment of Z. -/
theorem arc_of_slope (self : ∀ X, l X X = 0) (sy : ∀ X Y, l X Y = l Y X)
    (tri : ∀ X Y W, l X W ≤ l X Y + l Y W) {g Z : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hg : ∀ x, s ≤ x → x ≤ t → ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, s ≤ y → y ≤ t → |y - x| < δ →
      |l (γ x) (γ y) - (g x * |y - x|)| ≤ ε * |y - x|)
    (hZ : ∀ x, s ≤ x → x ≤ t → Slope Z x (g x)) : ArcOf l γ s t (Z t - Z s) := by
  have small : ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∀ u v, s ≤ u → u ≤ v → v ≤ t → κ * (v - u) ≤ η := by
    intro η hη
    have p : 0 < t - s + 1 := by linarith
    refine ⟨η / (t - s + 1), div_pos hη p, fun u v h1 h2 h3 => ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  -- around a point, a chord and the increment of Z
  have loc : ∀ ε : ℝ, 0 < ε → ∀ x, s ≤ x → x ≤ t → ∃ δ, 0 < δ ∧ ∀ y, s ≤ y → y ≤ t → |y - x| < δ →
      |l (γ x) (γ y) - (|Z y - Z x|)| ≤ ε * |y - x| ∧
      (x ≤ y → |l (γ x) (γ y) - (Z y - Z x)| ≤ ε * |y - x|) ∧
      (y ≤ x → |l (γ x) (γ y) - (Z x - Z y)| ≤ ε * |y - x|) := by
    intro ε hε x x0 x1
    obtain ⟨δ1, d1, H1⟩ := hg x x0 x1 (ε / 2) (by linarith)
    obtain ⟨δ2, d2, H2⟩ := (hZ x x0 x1).near (show 0 < ε / 2 by linarith)
    refine ⟨min δ1 δ2, lt_min d1 d2, fun y y0 y1 hy => ?_⟩
    have a := H1 y y0 y1 (lt_of_lt_of_le hy (min_le_left _ _))
    have b := H2 y (lt_of_lt_of_le hy (min_le_right _ _))
    have up : x ≤ y → |l (γ x) (γ y) - (Z y - Z x)| ≤ ε * |y - x| := fun h => by
      rw [abs_of_nonneg (show 0 ≤ y - x by linarith)] at a b ⊢
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have dn : y ≤ x → |l (γ x) (γ y) - (Z x - Z y)| ≤ ε * |y - x| := fun h => by
      rw [abs_of_nonpos (show y - x ≤ 0 by linarith)] at a b ⊢
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have l0 : 0 ≤ l (γ x) (γ y) := by
      have := tri (γ x) (γ y) (γ x); rw [self, sy (γ y)] at this; linarith
    refine ⟨?_, up, dn⟩
    rcases le_total x y with h | h
    · exact ((abs_abs_sub_abs_le _ _).trans (up h)) |> fun q => by rwa [abs_of_nonneg l0] at q
    · have q := (abs_abs_sub_abs_le _ _).trans (dn h)
      rw [abs_of_nonneg l0, abs_sub_comm (Z x)] at q; exact q
  constructor
  · -- no inscribed polygon is longer
    have chord : ∀ {u v : ℝ}, s ≤ u → u ≤ v → v ≤ t → l (γ u) (γ v) ≤ Z v - Z u := by
      intro u v hu huv hv
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨κ, k0, k1⟩ := small η hη
      have := creep (R := fun p q => l (γ p) (γ q) ≤ Z q - Z p + κ * (q - p)) huv
        (fun {p q r} _ _ _ _ h1 h2 => by linarith [tri (γ p) (γ q) (γ r)])
        (fun x x0 x1 => by
          obtain ⟨δ, d0, H⟩ := loc κ k0 x (hu.trans x0) (x1.trans hv)
          refine ⟨δ, d0, fun p q hp hq p1 p2 q1 q2 => ?_⟩
          have a := (H p (hu.trans hp) (by linarith) (by rw [abs_lt]; constructor <;> linarith)).2.2 p2
          have b := (H q (by linarith) (hq.trans hv) (by rw [abs_lt]; constructor <;> linarith)).2.1 q1
          rw [abs_of_nonpos (show p - x ≤ 0 by linarith), sy, abs_le] at a
          rw [abs_of_nonneg (show 0 ≤ q - x by linarith), abs_le] at b
          linarith [tri (γ p) (γ x) (γ q), a.2, b.2])
      linarith [k1 u v hu huv hv]
    rintro a ⟨n, x, h0, hn, mono, rfl⟩
    have ge : ∀ k ≤ n, s ≤ x k := fun k => by
      induction k with
      | zero => intro _; rw [h0]
      | succ k ih => intro h; exact (ih (by omega)).trans (mono k (by omega))
    have sum : ∀ k ≤ n, x k ≤ t → ∑ j ∈ Finset.range k, l (γ (x j)) (γ (x (j + 1))) ≤ Z (x k) - Z s := by
      intro k
      induction k with
      | zero => intro _ _; rw [h0]; simp
      | succ k ih =>
        intro h h'
        rw [Finset.sum_range_succ]
        have m := mono k (by omega)
        linarith [ih (by omega) (m.trans h'), chord (ge k (by omega)) m h']
    have := sum n le_rfl hn.le
    rwa [hn] at this
  · -- and some come as near as we please
    intro c hc
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨κ, k0, k1⟩ := small η hη
    have chain : ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = s ∧ x n = t ∧ (∀ k < n, x k ≤ x (k + 1)) ∧
        Z t - Z s - κ * (t - s) ≤ ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1))) := by
      refine creep (R := fun p q => ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = p ∧ x n = q ∧
        (∀ k < n, x k ≤ x (k + 1)) ∧
        Z q - Z p - κ * (q - p) ≤ ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1)))) hst ?_ ?_
      · rintro u v w _ _ _ _ ⟨n, x, x0, xn, mx, ex⟩ ⟨m, y, y0, ym, my, ey⟩
        obtain ⟨z, z1, z2⟩ : ∃ z : ℕ → ℝ, (∀ k ≤ n, z k = x k) ∧ ∀ k, z (n + k) = y k :=
          ⟨fun k => if k ≤ n then x k else y (k - n), fun k hk => ite_eq_left hk, fun k => by
            by_cases h : k = 0
            · subst h; rw [y0, ← xn]; exact ite_eq_left (Nat.le_refl n)
            · exact (ite_eq_right (show ¬ n + k ≤ n by omega)).trans (by rw [Nat.add_sub_cancel_left])⟩
        refine ⟨n + m, z, by rw [z1 0 (Nat.zero_le _), x0], by rw [z2, ym], fun k hk => ?_, ?_⟩
        · by_cases h : k < n
          · rw [z1 k h.le, z1 (k + 1) h]; exact mx k h
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
            rw [z2, add_assoc, z2]; exact my j (by omega)
        · rw [Finset.sum_range_add]
          have e1 : ∑ k ∈ Finset.range n, l (γ (z k)) (γ (z (k + 1))) =
              ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1))) :=
            Finset.sum_congr rfl fun k hk => by
              have := Finset.mem_range.1 hk
              rw [z1 k this.le, z1 (k + 1) this]
          have e2 : ∑ k ∈ Finset.range m, l (γ (z (n + k))) (γ (z (n + k + 1))) =
              ∑ k ∈ Finset.range m, l (γ (y k)) (γ (y (k + 1))) :=
            Finset.sum_congr rfl fun k _ => by rw [z2, add_assoc, z2]
          rw [e1, e2]; linarith
      · intro x x0 x1
        obtain ⟨δ, d0, H⟩ := loc κ k0 x x0 x1
        refine ⟨δ, d0, fun p q hp hq p1 p2 q1 q2 => ?_⟩
        have a := (H p hp (by linarith) (by rw [abs_lt]; constructor <;> linarith)).2.2 p2
        have b := (H q (by linarith) hq (by rw [abs_lt]; constructor <;> linarith)).2.1 q1
        rw [abs_of_nonpos (show p - x ≤ 0 by linarith), sy, abs_le] at a
        rw [abs_of_nonneg (show 0 ≤ q - x by linarith), abs_le] at b
        obtain ⟨z, z0, z1, z2⟩ : ∃ z : ℕ → ℝ, z 0 = p ∧ z 1 = x ∧ z 2 = q :=
          ⟨fun k => match k with | 0 => p | 1 => x | _ => q, rfl, rfl, rfl⟩
        refine ⟨2, z, z0, z2, fun k hk => ?_, ?_⟩
        · have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · rw [z0, z1]; exact p2
          · rw [z1, z2]; exact q1
        · rw [Finset.sum_range_succ, Finset.sum_range_one, z0, z1, z2]
          linarith [a.1, b.1]
    obtain ⟨n, x, h0, hn, mono, h⟩ := chain
    have := hc ⟨n, x, h0, hn, mono, rfl⟩
    linarith [k1 s t le_rfl hst le_rfl]

/-- **dz**: where the chords over [u, v] are within ε of G(v − u), so are the arcs, and they exist. -/
theorem arc_near {s t G ε : ℝ} (hst : s ≤ t)
    (h : ∀ u v, s ≤ u → u ≤ v → v ≤ t → |l (γ u) (γ v) - G * (v - u)| ≤ ε * (v - u)) :
    (∃ c, ArcOf l γ s t c) ∧ ∀ c, ArcOf l γ s t c → |c - G * (t - s)| ≤ ε * (t - s) := by
  have ub : ∀ a ∈ {a | ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = s ∧ x n = t ∧ (∀ k < n, x k ≤ x (k + 1)) ∧
      a = ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1)))}, a ≤ (G + ε) * (t - s) := by
    rintro a ⟨n, x, h0, hn, mono, rfl⟩
    have ge : ∀ k ≤ n, s ≤ x k := fun k => by
      induction k with
      | zero => intro _; rw [h0]
      | succ k ih => intro h; exact (ih (by omega)).trans (mono k (by omega))
    have sum : ∀ k ≤ n, x k ≤ t →
        ∑ j ∈ Finset.range k, l (γ (x j)) (γ (x (j + 1))) ≤ (G + ε) * (x k - s) := by
      intro k
      induction k with
      | zero => intro _ _; rw [h0]; simp
      | succ k ih =>
        intro h1 h'
        rw [Finset.sum_range_succ]
        have m := mono k (by omega)
        have := (abs_le.1 (h _ _ (ge k (by omega)) m h')).2
        linarith [ih (by omega) (m.trans h')]
    have := sum n le_rfl hn.le
    rwa [hn] at this
  have mem : l (γ s) (γ t) ∈ {a | ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = s ∧ x n = t ∧
      (∀ k < n, x k ≤ x (k + 1)) ∧ a = ∑ k ∈ Finset.range n, l (γ (x k)) (γ (x (k + 1)))} :=
    ⟨1, fun k => if k = 0 then s else t, by simp, by simp, fun k hk => by
      have : k = 0 := by omega
      subst this; simpa using hst, by simp⟩
  refine ⟨⟨_, isLUB_csSup ⟨_, mem⟩ ⟨_, ub⟩⟩, fun c hc => ?_⟩
  have a := hc.1 mem
  have b := hc.2 ub
  have d := (abs_le.1 (h s t le_rfl hst le_rfl)).1
  rw [abs_le]; constructor <;> linarith

end Rect

/-! #### The area -/

/-- **du/dx and u**: let m(q) be the area of the figure cabdc over a unit of length, S p q s ↔ s = p m(q),
m continuous and increasing.  For a continuous f > 0 the area over a short interval at x is nearly
m(f(x)) dx. -/
theorem area_near {S : ℝ → ℝ → ℝ → Prop} {m f : ℝ → ℝ} {a b : ℝ} {U : ℝ → ℝ → ℝ}
    (hS : ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ s, S p q s ↔ s = p * m q) (mc : ∀ y, Tendsto m (𝓝 y) (𝓝 (m y)))
    (hU : AreaUnder S f a b U) {x : ℝ} (fx : 0 < f x) (fc : Tendsto f (𝓝 x) (𝓝 (f x))) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ u v, a ≤ u → u ≤ v → v ≤ b → x - δ < u → v < x + δ →
      |U u v - m (f x) * (v - u)| ≤ ε * (v - u) := by
  obtain ⟨η, h0, H⟩ := Metric.tendsto_nhds_nhds.1 (mc (f x)) ε hε
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ, 0 < κ ∧ κ < η ∧ κ < f x :=
    ⟨min η (f x) / 2, by positivity, by linarith [min_le_left η (f x), lt_min h0 fx],
      by linarith [min_le_right η (f x), lt_min h0 fx]⟩
  obtain ⟨δ, d0, D⟩ := Metric.tendsto_nhds_nhds.1 fc κ k0
  refine ⟨δ, d0, fun u v hu huv hv u1 v1 => ?_⟩
  rcases eq_or_lt_of_le huv with e | lt
  · subst e
    have := hU.add hu le_rfl le_rfl hv
    rw [show U u u = 0 by linarith]; simp
  have fb : ∀ y, u ≤ y → y ≤ v → |f y - f x| < κ := fun y y0 y1 => by
    have := D (x := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have p : 0 < v - u := by linarith
  have lo := hU.low hu lt hv (show 0 < f x - κ by linarith)
    (fun y y0 y1 => by linarith [(abs_lt.1 (fb y y0 y1)).1]) ((hS p (by linarith) _).2 rfl)
  have hi := hU.up hu lt hv (show 0 < f x + κ by linarith)
    (fun y y0 y1 => by linarith [(abs_lt.1 (fb y y0 y1)).2]) ((hS p (by linarith) _).2 rfl)
  have h1 := H (x := f x - κ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h2 := H (x := f x + κ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have q1 := mul_le_mul_of_nonneg_left h1.1.le p.le
  have q2 := mul_le_mul_of_nonneg_left h2.2.le p.le
  rw [abs_le]; constructor <;> linarith

/-- **"Unde u integrando prodit"**: if V has the slope m(f(x)), then u is the increment of V; and the
increment of V is such an area. -/
theorem area_of_slope {S : ℝ → ℝ → ℝ → Prop} {m f V : ℝ → ℝ} {a b : ℝ}
    (hS : ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ s, S p q s ↔ s = p * m q) (mc : ∀ y, Tendsto m (𝓝 y) (𝓝 (m y)))
    (mm : ∀ {p q}, p ≤ q → m p ≤ m q) (f0 : ∀ x, a ≤ x → x ≤ b → 0 < f x)
    (fc : ∀ x, a ≤ x → x ≤ b → Tendsto f (𝓝 x) (𝓝 (f x)))
    (hV : ∀ x, a ≤ x → x ≤ b → Slope V x (m (f x))) :
    AreaUnder S f a b (fun s t => V t - V s) ∧
      ∀ {U}, AreaUnder S f a b U → ∀ {s t}, a ≤ s → s ≤ t → t ≤ b → U s t = V t - V s := by
  have small : ∀ {s t : ℝ}, s ≤ t → ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ κ * (t - s) ≤ η := by
    intro s t hst η hη
    have p : 0 < t - s + 1 := by linarith
    refine ⟨η / (t - s + 1), div_pos hη p, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  -- the increment of V over an interval, from bounds for the slope
  have inc : ∀ {s t c : ℝ} {σ : ℝ}, a ≤ s → s ≤ t → t ≤ b →
      (∀ x, s ≤ x → x ≤ t → 0 ≤ σ * (m (f x) - c)) → 0 ≤ σ * (V t - V s - c * (t - s)) := by
    intro s t c σ hs hst ht hc
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨κ, k0, k1⟩ := small hst η hη
    have := creep (R := fun p q => 0 ≤ σ * (V q - V p - c * (q - p)) + κ * (q - p)) hst
      (fun {p q r} _ _ _ _ h1 h2 => by linarith) (fun x x0 x1 => by
        have pσ : 0 < |σ| + 1 := by have := abs_nonneg σ; linarith
        obtain ⟨δ, d0, H⟩ := (hV x (hs.trans x0) (x1.trans ht)).near (div_pos k0 pσ)
        refine ⟨δ, d0, fun p q _ _ p1 p2 q1 q2 => ?_⟩
        have one : ∀ y, |y - x| < δ → |σ * (V y - V x - m (f x) * (y - x))| ≤ κ * |y - x| := fun y hy => by
          have := mul_le_mul_of_nonneg_left (H y hy) (abs_nonneg σ)
          rw [abs_mul]
          refine this.trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [mul_div_assoc', div_le_iff₀ pσ]
          linarith
        have a1 := one p (by rw [abs_lt]; constructor <;> linarith)
        have a2 := one q (by rw [abs_lt]; constructor <;> linarith)
        rw [abs_of_nonpos (show p - x ≤ 0 by linarith), abs_le] at a1
        rw [abs_of_nonneg (show 0 ≤ q - x by linarith), abs_le] at a2
        have := mul_nonneg (hc x x0 x1) (show 0 ≤ q - p by linarith)
        linarith [a1.2, a2.1])
    linarith
  refine ⟨⟨fun _ _ _ _ => by ring, fun {s t q c} hs hst ht hq h hc => ?_,
    fun {s t q c} hs hst ht hq h hc => ?_⟩, fun {U} hU {s t} hs hst ht => ?_⟩
  · rw [(hS (by linarith) hq _).1 hc]
    have := inc (σ := 1) (c := m q) hs hst.le ht fun x x0 x1 => by linarith [mm (h x x0 x1)]
    linarith
  · rw [(hS (by linarith) hq _).1 hc]
    have := inc (σ := -1) (c := m q) hs hst.le ht fun x x0 x1 => by linarith [mm (h x x0 x1)]
    linarith
  · refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun η hη => ?_)
    obtain ⟨κ, k0, k1⟩ := small hst η hη
    have := creep (R := fun p q => |U p q - (V q - V p)| ≤ κ * (q - p)) hst
      (fun {p q r} h1 h2 h3 h4 a1 a2 => by
        rw [hU.add (hs.trans h1) h2 h3 (h4.trans ht)]
        rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
      (fun x x0 x1 => by
        have h1 := hs.trans x0
        have h2 := x1.trans ht
        obtain ⟨δ1, d1, H1⟩ := area_near hS mc hU (f0 x h1 h2) (fc x h1 h2) (show 0 < κ / 2 by linarith)
        obtain ⟨δ2, d2, H2⟩ := (hV x h1 h2).near (show 0 < κ / 2 by linarith)
        refine ⟨min δ1 δ2, lt_min d1 d2, fun p q hp hq p1 p2 q1 q2 => ?_⟩
        have m1 := min_le_left δ1 δ2
        have m2 := min_le_right δ1 δ2
        have a0 := H1 p q (hs.trans hp) (p2.trans q1) (hq.trans ht) (by linarith) (by linarith)
        have a1 := H2 p (by rw [abs_lt]; constructor <;> linarith)
        have a2 := H2 q (by rw [abs_lt]; constructor <;> linarith)
        rw [abs_of_nonpos (show p - x ≤ 0 by linarith), abs_le] at a1
        rw [abs_of_nonneg (show 0 ≤ q - x by linarith), abs_le] at a2
        rw [abs_le] at a0 ⊢
        constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2])
    linarith

end Curve

/-! ### The slopes for the L-line -/

section Slopes

open Filter Topology

theorem Slope.of_near {f : ℝ → ℝ} {x D : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, |t - x| < δ →
    |f t - f x - D * (t - x)| ≤ ε * |t - x|) : Slope f x D := by
  rw [Slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, d0, H⟩ := h (ε / 2) (by linarith)
  refine ⟨δ, d0, fun {k} hk hd => ?_⟩
  have hk : k ≠ 0 := hk
  rw [Real.dist_eq, sub_zero] at hd
  have a := H (x + k) (by rw [add_sub_cancel_left]; exact hd)
  rw [add_sub_cancel_left] at a
  have p := abs_pos.2 hk
  rw [Real.dist_eq, show (f (x + k) - f x) / k - D = (f (x + k) - f x - D * k) / k by field_simp,
    abs_div, div_lt_iff₀ p]
  linarith [mul_pos hε p]

/-- The chain rule. -/
theorem Slope.comp {f g : ℝ → ℝ} {x D E : ℝ} (hg : Slope g (f x) E) (hf : Slope f x D) :
    Slope (fun t => g (f t)) x (E * D) := by
  refine Slope.of_near fun ε hε => ?_
  have p2 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  obtain ⟨δ1, d1, H1⟩ := hg.near (show 0 < ε / 2 / (|D| + 1) by positivity)
  obtain ⟨δ2, d2, H2⟩ := hf.near (show 0 < min 1 (ε / 2 / (|E| + 1)) by positivity)
  obtain ⟨δ3, d3, H3⟩ := Metric.tendsto_nhds_nhds.1 hf.cont δ1 d1
  refine ⟨min δ2 δ3, lt_min d2 d3, fun t ht => ?_⟩
  have a := H2 t (lt_of_lt_of_le ht (min_le_left _ _))
  have b := H1 (f t) (by
    have := H3 (x := t) (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
    rwa [Real.dist_eq] at this)
  have T := abs_nonneg (t - x)
  have a1 := a.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) T)
  have a2 := a.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) T)
  have c : |f t - f x| ≤ (|D| + 1) * |t - x| := by
    have := abs_add_le (f t - f x - D * (t - x)) (D * (t - x))
    rw [sub_add_cancel, abs_mul] at this
    linarith
  have b1 : |g (f t) - g (f x) - E * (f t - f x)| ≤ ε / 2 * |t - x| := by
    refine b.trans ?_
    calc _ ≤ ε / 2 / (|D| + 1) * ((|D| + 1) * |t - x|) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by field_simp
  have b2 : |E * (f t - f x - D * (t - x))| ≤ ε / 2 * |t - x| := by
    rw [abs_mul]
    calc _ ≤ (|E| + 1) * (ε / 2 / (|E| + 1) * |t - x|) :=
          mul_le_mul (by linarith) a2 (abs_nonneg _) p2.le
      _ = _ := by field_simp
  have := abs_add_le (g (f t) - g (f x) - E * (f t - f x)) (E * (f t - f x - D * (t - x)))
  rw [show g (f t) - g (f x) - E * (f t - f x) + E * (f t - f x - D * (t - x)) =
    g (f t) - g (f x) - E * D * (t - x) by ring] at this
  linarith

theorem Slope.add {f g : ℝ → ℝ} {x D E : ℝ} (hf : Slope f x D) (hg : Slope g x E) :
    Slope (fun t => f t + g t) x (D + E) :=
  (Tendsto.add hf hg).congr fun h => by ring

theorem Slope.const_mul {f : ℝ → ℝ} {x D : ℝ} (c : ℝ) (hf : Slope f x D) :
    Slope (fun t => c * f t) x (c * D) :=
  (Tendsto.const_mul c hf).congr fun h => by ring

theorem slope_const (c x : ℝ) : Slope (fun _ => c) x 0 :=
  tendsto_const_nhds.congr fun h => by simp

theorem slope_id (x : ℝ) : Slope (fun t => t) x 1 := by
  refine Slope.of_near fun ε hε => ⟨1, one_pos, fun t _ => ?_⟩
  rw [one_mul, sub_self, abs_zero]
  positivity

theorem slope_sq (x : ℝ) : Slope (fun t => t ^ 2) x (2 * x) := by
  refine Slope.of_near fun ε hε => ⟨ε, hε, fun t ht => ?_⟩
  rw [show t ^ 2 - x ^ 2 - 2 * x * (t - x) = (t - x) * (t - x) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

theorem slope_exp (x : ℝ) : Slope Real.exp x (Real.exp x) := by
  have h0 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h / 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_ne_zero hh two_ne_zero
  have u : Tendsto (fun h : ℝ => h / 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have a := sinh_ratio (v := fun h : ℝ => h / 2) (D := 1) u h0 (tendsto_const_nhds.congr' (by
    filter_upwards [h0] with h hh; rw [div_self hh]))
  have b := (((Real.continuous_exp.tendsto 0).comp u).mul a).const_mul (Real.exp x)
  rw [Real.exp_zero, mul_one, mul_one] at b
  refine b.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : h ≠ 0 := hh
  change Real.exp x * (Real.exp (h / 2) * (Real.sinh (h / 2) / (h / 2))) = _
  have e1 : Real.exp (h / 2) * Real.exp (h / 2) = Real.exp h := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (h / 2) * Real.exp (-(h / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq, Real.exp_add, ← e1]
  field_simp
  linear_combination -e2

/-- The slope of an inverse function. -/
theorem slope_log {w : ℝ} (hw : 0 < w) : Slope Real.log w (1 / w) := by
  have e := (slope_exp (Real.log w))
  rw [Real.exp_log hw] at e
  -- the increment of the logarithm tends to 0 and is not 0
  have c : Tendsto (fun h => Real.log (w + h) - Real.log w) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have a : Tendsto (fun h : ℝ => w + h) (𝓝 0) (𝓝 (w + 0)) := tendsto_id.const_add w
      rw [add_zero] at a
      have b := ((Real.continuousAt_log hw.ne').tendsto.comp a).sub_const (Real.log w)
      rw [sub_self] at b
      exact b.mono_left nhdsWithin_le_nhds
    · have pos : ∀ᶠ h in 𝓝[≠] (0:ℝ), -w < h :=
        nhdsWithin_le_nhds (eventually_gt_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, pos] with h hh hp k
      have hh : h ≠ 0 := hh
      have : Real.log (w + h) = Real.log w := sub_eq_zero.1 k
      have k2 : w + h = w := Real.log_injOn_pos (show 0 < w + h by linarith) hw this
      exact hh (by linarith)
  have f := (Tendsto.comp e c).inv₀ hw.ne'
  rw [← one_div] at f
  refine f.congr' ?_
  have pos : ∀ᶠ h in 𝓝[≠] (0:ℝ), -w < h := nhdsWithin_le_nhds (eventually_gt_nhds (by linarith))
  filter_upwards [pos] with h hp
  change ((Real.exp (Real.log w + (Real.log (w + h) - Real.log w)) - Real.exp (Real.log w)) /
    (Real.log (w + h) - Real.log w))⁻¹ = _
  rw [add_sub_cancel, Real.exp_log (by linarith), Real.exp_log hw, add_sub_cancel_left, inv_div]

theorem slope_sqrt {w : ℝ} (hw : 0 < w) : Slope Real.sqrt w (1 / (2 * √w)) := by
  have a : Tendsto (fun h : ℝ => w + h) (𝓝 0) (𝓝 (w + 0)) := tendsto_id.const_add w
  rw [add_zero] at a
  have b := (((Real.continuous_sqrt.tendsto w).comp a).add_const √w).inv₀ (by positivity)
  rw [← two_mul, ← one_div] at b
  refine (b.mono_left nhdsWithin_le_nhds).congr' ?_
  have pos : ∀ᶠ h in 𝓝[≠] (0:ℝ), -w < h := nhdsWithin_le_nhds (eventually_gt_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, pos] with h hh hp
  have hh : h ≠ 0 := hh
  change (√(w + h) + √w)⁻¹ = _
  have q1 := Real.sq_sqrt (show 0 ≤ w + h by linarith)
  have q2 := Real.sq_sqrt hw.le
  rw [eq_div_iff hh, inv_mul_eq_iff_eq_mul₀ (by positivity)]
  linear_combination q2 - q1

/-- **The limits of §32, II for L**, with X = e^{x/i}: y = i log(X + √(X² − 1)) has
dy/dx → X(X² − 1)^{−½}, and z = i(X² − 1)^½ has dz/dx → X²(X² − 1)^{−½}, which is √(dy² + bh²) : dx. -/
theorem slope_line {i x : ℝ} (hi : 0 < i) (hx : 0 < x) {X : ℝ} (hX : X = Real.exp (x / i)) :
    1 < X ∧
    Slope (fun s => i * Real.log (Real.exp (s / i) + √(Real.exp (s / i) ^ 2 - 1))) x (X / √(X ^ 2 - 1)) ∧
    Slope (fun s => i * √(Real.exp (s / i) ^ 2 - 1)) x (X ^ 2 / √(X ^ 2 - 1)) ∧
    √((X / √(X ^ 2 - 1)) ^ 2 + X ^ 2) = X ^ 2 / √(X ^ 2 - 1) := by
  have X1 : 1 < X := by rw [hX]; exact Real.one_lt_exp_iff.2 (div_pos hx hi)
  have r0 : 0 < X ^ 2 - 1 := by
    have : 1 * 1 < X * X := mul_lt_mul'' X1 X1 zero_le_one zero_le_one
    linarith [pow_two X]
  have s0 := Real.sqrt_pos.2 r0
  have q := Real.sq_sqrt r0.le
  have e : Slope (fun s => Real.exp (s / i)) x (X / i) := by
    have a := Slope.comp (g := Real.exp) (f := fun s => i⁻¹ * s) (slope_exp _) ((slope_id x).const_mul i⁻¹)
    have E : ∀ s : ℝ, i⁻¹ * s = s / i := fun s => by ring
    simp only [E, ← hX] at a
    rwa [mul_one_div] at a
  have e2 : Slope (fun s => Real.exp (s / i) ^ 2 - 1) x (2 * X * (X / i)) := by
    have a := (Slope.comp (g := fun t => t ^ 2) (slope_sq _) e).add (slope_const (-1) x)
    rw [add_zero, ← hX] at a
    exact a
  have r : Slope (fun s => √(Real.exp (s / i) ^ 2 - 1)) x (X ^ 2 / √(X ^ 2 - 1) / i) := by
    have a := Slope.comp (g := Real.sqrt) (slope_sqrt (by rw [← hX]; exact r0)) e2
    rw [← hX] at a
    convert a using 1
    field_simp
  refine ⟨X1, ?_, ?_, ?_⟩
  · have p : 0 < X + √(X ^ 2 - 1) := by linarith
    have a := (Slope.comp (g := Real.log) (slope_log (by rw [← hX]; exact p)) (e.add r)).const_mul i
    rw [← hX] at a
    convert a using 1
    field_simp
    ring
  · have a := r.const_mul i
    convert a using 1
    field_simp
  · rw [show (X / √(X ^ 2 - 1)) ^ 2 + X ^ 2 = (X ^ 2 / √(X ^ 2 - 1)) ^ 2 by
      rw [div_pow, div_pow, q]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)

end Slopes

/-! ### §32, I and II: the curve in the plane -/

section CurveInS

open Filter Topology

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)

/-- **The curve y = f(x)** over the abscissas from a to b: the point γ(x) is at the height f(x) > 0 over
the point of the ray ab at the distance x, on the side of n ("pro coordinatis ⊥ribus"). -/
def IsCurve (T : Tarski P) (l : P → P → ℝ) (A B N : P) (f : ℝ → ℝ) (a b : ℝ) (γ : ℝ → P) : Prop :=
  ∀ x, a ≤ x → x ≤ b → 0 < f x ∧ AtTube T l A B N (f x) x (γ x)

include ax h9 hi t hS

/-- **The side over dx and dy**, in the limit: if p and q tend to x and dy : dx → D, then the chord from
γ(p) to γ(q) is to |dx| as √(D² + cosh² y) to 1. -/
theorem curve_chord {A B N : P} (hAB : A ≠ B) {f : ℝ → ℝ} {a b x D : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) {α : Type*} {F : Filter α} {p q : α → ℝ} (hp : Tendsto p F (𝓝 x))
    (hq : Tendsto q F (𝓝 x)) (fc : Tendsto f (𝓝 x) (𝓝 (f x))) (ne : ∀ᶠ z in F, p z ≠ q z)
    (dom : ∀ᶠ z in F, a ≤ p z ∧ p z ≤ b ∧ a ≤ q z ∧ q z ≤ b)
    (hD : Tendsto (fun z => (f (q z) - f (p z)) / (q z - p z)) F (𝓝 D)) :
    Tendsto (fun z => l (γ (p z)) (γ (q z)) / |q z - p z|) F (𝓝 √(D ^ 2 + Real.cosh (f x / i) ^ 2)) := by
  have u0 : Tendsto (fun z => (q z - p z) / i) F (𝓝 0) := by
    have := (hq.sub hp).div_const i
    rwa [sub_self, zero_div] at this
  have k := small_triangle (u := fun z => (q z - p z) / i) (v := fun z => (f (q z) - f (p z)) / i)
    (y1 := fun z => f (p z) / i) (y2 := fun z => f (q z) / i)
    (e := fun z => l (γ (p z)) (γ (q z)) / i) (D := D) (Y := f x / i) u0
    (by filter_upwards [ne] with z hz; exact div_ne_zero (sub_ne_zero.2 (Ne.symm hz)) hi.ne')
    (hD.congr fun z => by rw [div_div_div_cancel_right₀ hi.ne']) ((fc.comp hp).div_const i)
    ((fc.comp hq).div_const i) (Eventually.of_forall fun z => div_nonneg (tnn ax hi t _ _) hi.le) (by
      filter_upwards [ne, dom] with z hz hd
      obtain ⟨f1, c1⟩ := c _ hd.1 hd.2.1
      obtain ⟨f2, c2⟩ := c _ hd.2.2.1 hd.2.2.2
      obtain ⟨H, hH⟩ := tube_foot_ex ax Φ hi t c1
      have r := (tube_two ax h9 Φ hi t hS hAB f1 f2 hz c1 c2 hH).1
      have h2 : ∀ w : ℝ, Real.sinh (w / 2) ^ 2 = (Real.cosh w - 1) / 2 := fun w => by
        have a := Real.cosh_two_mul (w / 2)
        have b := Real.cosh_sq (w / 2)
        rw [show 2 * (w / 2) = w by ring] at a
        linarith
      rw [h2, h2, h2, r, sub_div (f (q z)), Real.cosh_sub]
      ring)
  refine k.congr fun z => ?_
  rw [abs_div, abs_of_pos hi, div_div_div_cancel_right₀ hi.ne']

/-- The chord from γ(x), with ε and δ. -/
theorem curve_near {A B N : P} (hAB : A ≠ B) {f : ℝ → ℝ} {a b x D : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (hx : a ≤ x) (hx' : x ≤ b) (hD : Slope f x D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ y, a ≤ y → y ≤ b → |y - x| < δ →
      |l (γ x) (γ y) - (√(D ^ 2 + Real.cosh (f x / i) ^ 2) * |y - x|)| ≤ ε * |y - x| := by
  have id : Tendsto (fun y : ℝ => y) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝 x) := nhdsWithin_le_nhds
  have mem : ∀ᶠ y in 𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x, y ≠ x ∧ a ≤ y ∧ y ≤ b := self_mem_nhdsWithin
  have k := curve_chord ax h9 Φ hi t hS hAB c (F := 𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (p := fun _ => x)
    (q := fun y => y) (D := D) tendsto_const_nhds id hD.cont
    (by filter_upwards [mem] with y hy; exact hy.1.symm)
    (by filter_upwards [mem] with y hy; exact ⟨hx, hx', hy.2⟩) (by
      have s : Tendsto (fun y : ℝ => y - x) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := id.sub_const x; rwa [sub_self] at this
        · filter_upwards [mem] with y hy; exact sub_ne_zero.2 hy.1
      refine (Tendsto.comp hD s).congr fun y => ?_
      change (f (x + (y - x)) - f x) / (y - x) = _
      rw [add_sub_cancel])
  rw [Metric.tendsto_nhdsWithin_nhds] at k
  obtain ⟨δ, d0, H⟩ := k ε hε
  refine ⟨δ, d0, fun y y0 y1 hy => ?_⟩
  by_cases e : y = x
  · rw [e, tself ax hi t]; simp
  have r := H (x := y) ⟨e, y0, y1⟩ (by rw [Real.dist_eq]; exact hy)
  have p := abs_pos.2 (sub_ne_zero.2 e)
  rw [Real.dist_eq] at r
  rw [show l (γ x) (γ y) - (√(D ^ 2 + Real.cosh (f x / i) ^ 2) * |y - x|) =
    (l (γ x) (γ y) / |y - x| - √(D ^ 2 + Real.cosh (f x / i) ^ 2)) * |y - x| by field_simp, abs_mul,
    abs_of_pos p]
  exact mul_le_mul_of_nonneg_right r.le p.le

/-- The chords in a neighbourhood of x, if the slope is continuous at x. -/
theorem curve_near2 {A B N : P} (hAB : A ≠ B) {f f' : ℝ → ℝ} {a b x : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (hx : a ≤ x) (hx' : x ≤ b)
    (hf : ∀ y, a ≤ y → y ≤ b → Slope f y (f' y)) (hc : Tendsto f' (𝓝 x) (𝓝 (f' x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ u v, a ≤ u → u ≤ v → v ≤ b → x - δ < u → v < x + δ →
      |l (γ u) (γ v) - √(f' x ^ 2 + Real.cosh (f x / i) ^ 2) * (v - u)| ≤ ε * (v - u) := by
  let S : Set (ℝ × ℝ) := {z | z.1 < z.2 ∧ a ≤ z.1 ∧ z.2 ≤ b}
  have mem : ∀ᶠ z in 𝓝[S] (x, x), z ∈ S := self_mem_nhdsWithin
  have h1 : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝[S] (x, x)) (𝓝 x) :=
    (continuous_fst.tendsto (x, x)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝[S] (x, x)) (𝓝 x) :=
    (continuous_snd.tendsto (x, x)).mono_left nhdsWithin_le_nhds
  have k := curve_chord ax h9 Φ hi t hS hAB c (F := 𝓝[S] (x, x)) (D := f' x) h1 h2 (hf x hx hx').cont
    (by filter_upwards [mem] with z hz; exact hz.1.ne)
    (by filter_upwards [mem] with z hz; exact ⟨hz.2.1, hz.1.le.trans hz.2.2, hz.2.1.trans hz.1.le, hz.2.2⟩)
    (by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, d0, H⟩ := Metric.tendsto_nhds_nhds.1 hc (η / 2) (by linarith)
      filter_upwards [mem, Metric.tendsto_nhds.1 h1 δ d0, Metric.tendsto_nhds.1 h2 δ d0] with z hz e1 e2
      rw [Real.dist_eq, abs_lt] at e1 e2
      have r := chord_slope (D := f' x) (ε := η / 2) hz.1.le
        (fun y y0 y1 => hf y (hz.2.1.trans y0) (y1.trans hz.2.2)) (fun y y0 y1 => by
          have := H (x := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [e1.1, e2.2])
          rw [Real.dist_eq] at this; exact this.le)
      have p : 0 < z.2 - z.1 := by linarith [hz.1]
      rw [Real.dist_eq, show (f z.2 - f z.1) / (z.2 - z.1) - f' x =
        (f z.2 - f z.1 - f' x * (z.2 - z.1)) / (z.2 - z.1) by field_simp, abs_div, abs_of_pos p,
        div_lt_iff₀ p]
      linarith [mul_pos hη p])
  rw [Metric.tendsto_nhdsWithin_nhds] at k
  obtain ⟨δ, d0, H⟩ := k ε hε
  refine ⟨δ, d0, fun u v hu huv hv u1 v1 => ?_⟩
  rcases eq_or_lt_of_le huv with e | lt
  · rw [e, tself ax hi t]; simp
  have r := H (x := (u, v)) ⟨lt, hu, hv⟩ (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  have p : 0 < v - u := by linarith
  rw [Real.dist_eq] at r
  simp only [abs_of_pos p] at r
  rw [show l (γ u) (γ v) - √(f' x ^ 2 + Real.cosh (f x / i) ^ 2) * (v - u) =
    (l (γ u) (γ v) / (v - u) - √(f' x ^ 2 + Real.cosh (f x / i) ^ 2)) * (v - u) by field_simp, abs_mul,
    abs_of_pos p]
  exact mul_le_mul_of_nonneg_right r.le p.le

/-- **The tangent** (§32, I): let k be the foot of b = γ(x) and ψ the angle with tang ψ = lim dy/bh.  The
angle between the ordinate bk and the chord from b to the next point tends to ½π + ψ on the one side,
and to ½π − ψ on the other: the chord tends to the line that makes the angle ψ with bh. -/
theorem curve_tangent {A B N K : P} (hAB : A ≠ B) {f : ℝ → ℝ} {a b x D ψ : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (hx : a ≤ x) (hx' : x ≤ b) (hD : Slope f x D)
    (hK : AtTube G l A B N 0 x K) (h1 : -(Real.pi / 2) < ψ) (h2 : ψ < Real.pi / 2)
    (hψ : Real.cosh (f x / i) * Real.sin ψ = D * Real.cos ψ) :
    Tendsto (fun y => Real.pi / 2 * ang ax Φ K (γ x) (γ y)) (𝓝[{y | x < y ∧ y ≤ b}] x)
        (𝓝 (Real.pi / 2 + ψ)) ∧
      Tendsto (fun y => Real.pi / 2 * ang ax Φ K (γ x) (γ y)) (𝓝[{y | a ≤ y ∧ y < x}] x)
        (𝓝 (Real.pi / 2 - ψ)) := by
  have pi0 := Real.pi_pos
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh (f x / i) := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; exact Real.cosh_pos _
  obtain ⟨g, hg⟩ : ∃ g, g = √(D ^ 2 + C ^ 2) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have g2 : g ^ 2 = D ^ 2 + C ^ 2 := by rw [hg]; exact Real.sq_sqrt (by positivity)
  have cp := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have sc := Real.sin_sq_add_cos_sq ψ
  rw [← hC] at hψ
  have gc : g * Real.cos ψ = C := by
    refine (pow_left_inj₀ (by positivity) C0.le two_ne_zero).1 ?_
    rw [mul_pow, g2]
    have : (C * Real.sin ψ) ^ 2 = (D * Real.cos ψ) ^ 2 := by rw [hψ]
    rw [mul_pow, mul_pow] at this
    linear_combination -this + C ^ 2 * sc
  have gs : D / g = Real.sin ψ := by
    rw [div_eq_iff g0.ne']
    refine mul_right_cancel₀ cp.ne' ?_
    rw [← hψ, ← gc]; ring
  -- both sides at once: σ is the sign of dx
  have main : ∀ (S : Set ℝ) (σ : ℝ), (∀ y ∈ S, y ≠ x ∧ a ≤ y ∧ y ≤ b ∧ (y - x) / |y - x| = σ) →
      Tendsto (fun y => Real.pi / 2 * ang ax Φ K (γ x) (γ y)) (𝓝[S] x)
        (𝓝 (Real.arccos (-(σ * (D / g))))) := by
    intro S σ hS'
    have id : Tendsto (fun y : ℝ => y) (𝓝[S] x) (𝓝 x) := nhdsWithin_le_nhds
    have mem : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
    have dy : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[S] x) (𝓝 D) := by
      have s : Tendsto (fun y : ℝ => y - x) (𝓝[S] x) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := id.sub_const x; rwa [sub_self] at this
        · filter_upwards [mem] with y hy; exact sub_ne_zero.2 (hS' y hy).1
      refine (Tendsto.comp hD s).congr fun y => ?_
      change (f (x + (y - x)) - f x) / (y - x) = _
      rw [add_sub_cancel]
    have k := curve_chord ax h9 Φ hi t hS hAB c (F := 𝓝[S] x) (p := fun _ => x) (q := fun y => y) (D := D)
      tendsto_const_nhds id hD.cont (by filter_upwards [mem] with y hy; exact (hS' y hy).1.symm)
      (by filter_upwards [mem] with y hy; exact ⟨hx, hx', (hS' y hy).2.1, (hS' y hy).2.2.1⟩) dy
    rw [← hC, ← hg] at k
    have u0 : Tendsto (fun y : ℝ => |y - x| / i) (𝓝[S] x) (𝓝 0) := by
      have := ((id.sub_const x).abs).div_const i
      rwa [sub_self, abs_zero, zero_div] at this
    have un : ∀ᶠ y in 𝓝[S] x, |y - x| / i ≠ 0 := by
      filter_upwards [mem] with y hy
      exact div_ne_zero (abs_pos.2 (sub_ne_zero.2 (hS' y hy).1)).ne' hi.ne'
    -- the three quotients by |dx|
    have q1 := sinh_ratio (v := fun y => l (γ x) (γ y) / i) u0 un
      (k.congr fun y => by rw [div_div_div_cancel_right₀ hi.ne'])
    have q2 := sinh_ratio (v := fun y => (f y - f x) / i) (D := D * σ) u0 un ((dy.mul_const σ).congr' (by
      filter_upwards [mem] with y hy
      have h := hS' y hy
      have n := sub_ne_zero.2 h.1
      have n' := (abs_pos.2 n).ne'
      rw [← h.2.2.2, div_div_div_cancel_right₀ hi.ne']
      field_simp))
    have q3 : Tendsto (fun y : ℝ => (Real.cosh ((y - x) / i) - 1) / (|y - x| / i)) (𝓝[S] x) (𝓝 0) := by
      have w0 : Tendsto (fun y : ℝ => |y - x| / i / 2) (𝓝[S] x) (𝓝 0) := by
        have := u0.div_const 2; rwa [zero_div] at this
      have wn : ∀ᶠ y in 𝓝[S] x, |y - x| / i / 2 ≠ 0 := by
        filter_upwards [un] with y hy; exact div_ne_zero hy two_ne_zero
      have r := sinh_ratio (v := fun y => |y - x| / i / 2) (D := 1) w0 wn (tendsto_const_nhds.congr' (by
        filter_upwards [wn] with y hy; rw [div_self hy]))
      have r2 := (r.mul r).mul w0
      rw [mul_zero] at r2
      refine r2.congr' ?_
      filter_upwards [un] with y hy
      have e : Real.cosh ((y - x) / i) = Real.cosh (|y - x| / i) := by
        rw [show |y - x| / i = |(y - x) / i| by rw [abs_div, abs_of_pos hi], Real.cosh_abs]
      have a := Real.cosh_two_mul (|y - x| / i / 2)
      have b := Real.cosh_sq (|y - x| / i / 2)
      rw [show 2 * (|y - x| / i / 2) = |y - x| / i by ring] at a
      rw [e, a, b]
      field_simp
      ring
    have cy := ((Real.continuous_cosh.tendsto _).comp ((hD.cont.comp id).div_const i)).const_mul
      (Real.sinh (f x / i))
    have top := (cy.mul q3).sub q2
    rw [mul_zero, zero_sub] at top
    have cs := (top.div q1 g0.ne')
    have cs' : Tendsto (fun y => Real.cos (Real.pi / 2 * ang ax Φ K (γ x) (γ y))) (𝓝[S] x)
        (𝓝 (-(σ * (D / g)))) := by
      rw [show -(σ * (D / g)) = -(D * σ) / g by ring]
      refine cs.congr' ?_
      filter_upwards [mem, un] with y hy hn
      have h := hS' y hy
      obtain ⟨f1, c1⟩ := c x hx hx'
      obtain ⟨f2, c2⟩ := c y h.2.1 h.2.2.1
      have r := tube_two ax h9 Φ hi t hS hAB f1 f2 h.1.symm c1 c2 hK
      have ne : γ x ≠ γ y := fun e => by
        have r1 := r.1
        rw [← e, tself ax hi t, zero_div, Real.cosh_zero] at r1
        have a1 := Real.cosh_sub (f x / i) (f y / i)
        have a2 := cosh_ge (f x / i - f y / i)
        have a3 := one_lt_cosh (lt_of_le_of_ne (div_nonneg (abs_nonneg (y - x)) hi.le) (Ne.symm hn))
        rw [show |y - x| / i = |(y - x) / i| by rw [abs_div, abs_of_pos hi], Real.cosh_abs] at a3
        have a4 := mul_pos (Real.cosh_pos (f x / i)) (Real.cosh_pos (f y / i))
        linarith [mul_lt_mul_of_pos_left a3 a4]
      have s0 := trig_sinh_pos ax Φ t ne
      change (Real.sinh (f x / i) * Real.cosh (f y / i) * ((Real.cosh ((y - x) / i) - 1) / (|y - x| / i)) -
        Real.sinh ((f y - f x) / i) / (|y - x| / i)) / (Real.sinh (l (γ x) (γ y) / i) / (|y - x| / i)) = _
      rw [div_eq_iff (div_ne_zero s0.ne' hn), mul_div_assoc', ← sub_div, ← r.2]
      ring
    refine ((Real.continuous_arccos.tendsto _).comp cs').congr fun y => ?_
    refine Real.arccos_cos (mul_nonneg (half_pos pi0).le (Φ.ameas_nonneg ax _ _ _)) ?_
    have := mul_le_mul_of_nonneg_left (Φ.ameas_le_two ax K (γ x) (γ y)) (half_pos pi0).le
    linarith
  constructor
  · have r := main {y | x < y ∧ y ≤ b} 1 (fun y hy => by
      have h : 0 < y - x := by linarith [hy.1]
      exact ⟨hy.1.ne', hx.trans hy.1.le, hy.2, by rw [abs_of_pos h, div_self h.ne']⟩)
    rwa [one_mul, gs, ← Real.cos_add_pi_div_two, add_comm,
      Real.arccos_cos (by linarith) (by linarith)] at r
  · have r := main {y | a ≤ y ∧ y < x} (-1) (fun y hy => by
      have h : y - x < 0 := by linarith [hy.2]
      exact ⟨hy.2.ne, hy.1, hy.2.le.trans hx', by rw [abs_of_neg h, div_neg, div_self h.ne]⟩)
    rwa [show -(-1 * (D / g)) = D / g by ring, gs, ← Real.cos_pi_div_two_sub,
      Real.arccos_cos (by linarith) (by linarith)] at r

omit ax h9 hi t hS in
/-- From dz : |dx| → √(D² + C²) and dy : dx → D to dz² : (dy² + (C dx)²) → 1. -/
theorem quot_one {α : Type*} {F : Filter α} {e u v : α → ℝ} {D C : ℝ} (hC : 0 < C)
    (he : Tendsto (fun z => e z / |u z|) F (𝓝 √(D ^ 2 + C ^ 2))) (hv : Tendsto (fun z => v z / u z) F (𝓝 D))
    (h0 : ∀ᶠ z in F, u z ≠ 0) : Tendsto (fun z => e z ^ 2 / (v z ^ 2 + (C * u z) ^ 2)) F (𝓝 1) := by
  have p : 0 < D ^ 2 + C ^ 2 := by positivity
  have k := (he.pow 2).div ((hv.pow 2).add_const (C ^ 2)) p.ne'
  rw [Real.sq_sqrt p.le, div_self p.ne'] at k
  refine k.congr' ?_
  filter_upwards [h0] with z hz
  change (e z / |u z|) ^ 2 / ((v z / u z) ^ 2 + C ^ 2) = _
  rw [div_pow, sq_abs, div_pow, show v z ^ 2 / u z ^ 2 + C ^ 2 = (v z ^ 2 + (C * u z) ^ 2) / u z ^ 2 by
    field_simp, div_div_div_cancel_right₀ (pow_ne_zero 2 hz)]

end CurveInS

/-! ### §32, I–III: the theorems -/

namespace LFrame

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- In S, with the i of §30: the trigonometry of §31 and the arcs of §30 in every plane. -/
theorem s_plane (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧
        (G.planeG P0 Q0).SPar ∧ ArcLaw (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          (fun X Y => L.arcLen ax hup hn X.1 Y.1) i := by
  obtain ⟨i, hi, hX, hR, -⟩ := L.bolyai_30_S ax hup hn hS
  obtain ⟨j, hj, hY, h31⟩ := L.bolyai_31_S ax hup hn hS
  -- both theorems speak of the same i
  have hij : i = j := by
    obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
    have h1 : C ≠ L.A := fun e => L.hAM (by
      rw [e] at mC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC.2))
    have h2 : C ≠ L.M := fun e => L.hAM (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
    have e := Real.exp_injective ((hX L mC.1 h1 h2).symm.trans (hY L mC.1 h1 h2))
    have p := (L.amFrame ax).len_pos ax (Ne.symm h1)
    rw [div_eq_div_iff hi.ne' hj.ne'] at e
    exact (mul_left_cancel₀ p.ne' e).symm
  rw [← hij] at h31
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 Φ => ?_⟩
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  exact ⟨t, plane_S ax hup hn hS hPQ Φ.nE, L.arcLaw ax hup hn hS hX hR hPQ axT h9 Φ t⟩

/-- **Bolyai, Appendix §32, I–III: any curve y = f(x)** in a plane of S.  "Sit ab~ linea in plano, et
y = f(x) aequatio ejus (pro coordinatis ⊥ribus)".  Let i be the length of §30, f > 0 with the slope
f′(x) = lim dy/dx at every x from a to b, and bh = ½(e^{y/i} + e^{−y/i}) dx, the arc cut off by the
ordinates on the line at the distance y from the axis (clause 5 says that this is its length).
0. For every such f there is a curve.
1. **The tangent.**  Let k be the foot of the point b of the curve and tang ψ = lim dy/bh.  The angle of
   the ordinate bk and the chord from b tends to ½π + ψ for dx > 0 and to ½π − ψ for dx < 0.  So the
   tangent is determined by y and lim dy/dx; it is ⊥ bk when dy/dx → 0, as for bh itself.
2. **dz² / (dy² + bh²) → 1** for the chord dz.
3. If f′ is continuous at x, there are arcs near x, and for the arc dz too dz² / (dy² + bh²) → 1, and
   dz/dx → √((dy/dx)² + (bh/dx)²).
4. **"Inde z integratione reperitur"**: a function Z with this slope gives the length Z(t) − Z(s).
5. The line at the distance q from the axis has the length ½(e^{q/i} + e^{−q/i})(t − s).
6. **"du/dx → hfcbh/dx"**, that is ½i(e^{y/i} − e^{−y/i}), for the area u under the curve;
   **"unde u integrando prodit"**: with a function V of this slope the area is V(t) − V(s), and this is
   such an area.
The length of a curve is the least upper bound of the inscribed polygons (`ArcOf`).  Areas under the
curve are taken by their properties (`AreaUnder`). -/
theorem bolyai_32_curve (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame) {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) {A B N : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col A B N) {f f' bh : ℝ → ℝ} {a b : ℝ}
      (_ : ∀ x, a ≤ x → x ≤ b → 0 < f x) (_ : ∀ x, a ≤ x → x ≤ b → Slope f x (f' x))
      (_ : bh = fun x => 1 / 2 * (Real.exp (f x / i) + Real.exp (-(f x / i)))),
      (0 ≤ a → ∃ γ, IsCurve (G.planeG P0 Q0) l A B N f a b γ) ∧
      ∀ {γ : ℝ → {X : P // G.Cong X P0 X Q0}}, IsCurve (G.planeG P0 Q0) l A B N f a b γ →
        -- 1. the tangent
        (∀ {x ψ : ℝ} {K}, a ≤ x → x ≤ b → AtTube (G.planeG P0 Q0) l A B N 0 x K →
          -(Real.pi / 2) < ψ → ψ < Real.pi / 2 → Real.tan ψ = f' x / bh x →
          Tendsto (fun y => Real.pi / 2 * ang axT Φ K (γ x) (γ y)) (𝓝[{y | x < y ∧ y ≤ b}] x)
            (𝓝 (Real.pi / 2 + ψ)) ∧
          Tendsto (fun y => Real.pi / 2 * ang axT Φ K (γ x) (γ y)) (𝓝[{y | a ≤ y ∧ y < x}] x)
            (𝓝 (Real.pi / 2 - ψ))) ∧
        -- 2. the chord
        (∀ {x : ℝ}, a ≤ x → x ≤ b → Tendsto (fun y => l (γ x) (γ y) ^ 2 /
          ((f y - f x) ^ 2 + (bh x * (y - x)) ^ 2)) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝 1)) ∧
        -- 3. the arc
        (∀ {x : ℝ}, a ≤ x → x < b → Tendsto f' (𝓝 x) (𝓝 (f' x)) →
          (∀ᶠ h in 𝓝[>] 0, ∃ c, ArcOf l γ x (x + h) c) ∧
          ∀ {z : ℝ → ℝ}, (∀ᶠ h in 𝓝[>] 0, ArcOf l γ x (x + h) (z h)) →
            Tendsto (fun h => z h / h) (𝓝[>] 0) (𝓝 √(f' x ^ 2 + bh x ^ 2)) ∧
            Tendsto (fun h => z h ^ 2 / ((f (x + h) - f x) ^ 2 + (bh x * h) ^ 2)) (𝓝[>] 0) (𝓝 1)) ∧
        -- 4. the length
        (∀ {s t : ℝ} {Z : ℝ → ℝ}, a ≤ s → s ≤ t → t ≤ b →
          (∀ x, s ≤ x → x ≤ t → Slope Z x √(f' x ^ 2 + bh x ^ 2)) → ArcOf l γ s t (Z t - Z s)) ∧
        -- 5. the line at the distance q
        (∀ {s t q : ℝ}, a ≤ s → s ≤ t → t ≤ b → (∀ x, f x = q) →
          ArcOf l γ s t (1 / 2 * (Real.exp (q / i) + Real.exp (-(q / i))) * (t - s))) ∧
        -- 6. the area
        ∀ {μ}, IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ l →
          (∀ {U}, AreaUnder (EquiArea (G.planeG P0 Q0) μ l) f a b U → ∀ {x : ℝ}, a ≤ x → x < b →
            Tendsto (fun h => U x (x + h) / h) (𝓝[>] 0)
              (𝓝 (1 / 2 * i * (Real.exp (f x / i) - Real.exp (-(f x / i)))))) ∧
          ∀ {V : ℝ → ℝ}, (∀ x, a ≤ x → x ≤ b →
              Slope V x (1 / 2 * i * (Real.exp (f x / i) - Real.exp (-(f x / i))))) →
            AreaUnder (EquiArea (G.planeG P0 Q0) μ l) f a b (fun s t => V t - V s) ∧
            ∀ {U}, AreaUnder (EquiArea (G.planeG P0 Q0) μ l) f a b U → ∀ {s t : ℝ}, a ≤ s → s ≤ t →
              t ≤ b → U s t = V t - V s := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 Φ {l} hl {A B N} n {f f' bh a b} f0 hf hb => ?_⟩
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  subst hl
  have hAB := (ncne axT n).1
  have bC : ∀ x, bh x = Real.cosh (f x / i) := fun x => by rw [hb, Real.cosh_eq]; ring
  have b0 : ∀ x, 0 < bh x := fun x => by rw [bC]; exact Real.cosh_pos _
  have tri : ∀ X Y W : {X : P // G.Cong X P0 X Q0}, (L.amFrame ax).len ax X.1 W.1 ≤
      (L.amFrame ax).len ax X.1 Y.1 + (L.amFrame ax).len ax Y.1 W.1 := fun X Y W =>
    LFrame.len_tri ax hup hn (L.amFrame ax) _ _ _
  have self : ∀ X : {X : P // G.Cong X P0 X Q0}, (L.amFrame ax).len ax X.1 X.1 = 0 := fun X =>
    (L.amFrame ax).len_self ax _
  have sy : ∀ X Y : {X : P // G.Cong X P0 X Q0}, (L.amFrame ax).len ax X.1 Y.1 =
      (L.amFrame ax).len ax Y.1 X.1 := fun X Y => (L.amFrame ax).len_comm ax _ _
  refine ⟨fun a0 => ?_, fun {γ} c => ?_⟩
  · have e : ∀ x, ∃ X, a ≤ x → x ≤ b → AtTube (G.planeG P0 Q0)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1) A B N (f x) x X := fun x => by
      by_cases h : a ≤ x ∧ x ≤ b
      · obtain ⟨X, hX⟩ := tube_exists axT Φ hi t n (f0 x h.1 h.2).le (a0.trans h.1)
        exact ⟨X, fun _ _ => hX⟩
      · exact ⟨A, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose γ hγ using e
    exact ⟨γ, fun x h1 h2 => ⟨f0 x h1 h2, hγ x h1 h2⟩⟩
  -- the length from the slope of Z
  have arc : ∀ {s t : ℝ} {Z : ℝ → ℝ}, a ≤ s → s ≤ t → t ≤ b →
      (∀ x, s ≤ x → x ≤ t → Slope Z x √(f' x ^ 2 + bh x ^ 2)) →
      ArcOf (fun X Y : {X : P // G.Cong X P0 X Q0} => (L.amFrame ax).len ax X.1 Y.1) γ s t (Z t - Z s) := by
    intro s u Z hs hst ht hZ
    refine arc_of_slope self sy tri hst (g := fun x => √(f' x ^ 2 + bh x ^ 2)) (fun x x0 x1 ε hε => ?_) hZ
    obtain ⟨δ, d0, D⟩ := curve_near axT h9 Φ hi t hT hAB c (hs.trans x0) (x1.trans ht)
      (hf x (hs.trans x0) (x1.trans ht)) hε
    refine ⟨δ, d0, fun y y0 y1 hy => ?_⟩
    rw [bC]
    exact D y (hs.trans y0) (y1.trans ht) hy
  refine ⟨fun {x ψ K} hx hx' hK h1 h2 hψ => ?_, fun {x} hx hx' => ?_, fun {x} hx hx' hc => ?_, arc,
    fun {s u q} hs hst ht hq => ?_, fun {μ} m hflat => ?_⟩
  · refine curve_tangent axT h9 Φ hi t hT hAB c hx hx' (hf x hx hx') hK h1 h2 ?_
    have cp := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff cp.ne' (b0 x).ne'] at hψ
    rw [← bC]; linarith
  · have id : Tendsto (fun y : ℝ => y) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝 x) := nhdsWithin_le_nhds
    have mem : ∀ᶠ y in 𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x, y ≠ x ∧ a ≤ y ∧ y ≤ b := self_mem_nhdsWithin
    have dy : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝 (f' x)) := by
      have s : Tendsto (fun y : ℝ => y - x) (𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := id.sub_const x; rwa [sub_self] at this
        · filter_upwards [mem] with y hy; exact sub_ne_zero.2 hy.1
      refine (Tendsto.comp (hf x hx hx') s).congr fun y => ?_
      change (f (x + (y - x)) - f x) / (y - x) = _
      rw [add_sub_cancel]
    have k := curve_chord axT h9 Φ hi t hT hAB c (F := 𝓝[{y | y ≠ x ∧ a ≤ y ∧ y ≤ b}] x) (p := fun _ => x)
      (q := fun y => y) (D := f' x) tendsto_const_nhds id (hf x hx hx').cont
      (by filter_upwards [mem] with y hy; exact hy.1.symm)
      (by filter_upwards [mem] with y hy; exact ⟨hx, hx', hy.2⟩) dy
    rw [← bC] at k
    refine quot_one (b0 x) k dy ?_
    filter_upwards [mem] with y hy
    exact sub_ne_zero.2 hy.1
  · have h0 : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    have small : ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ), h < η := fun η hη =>
      nhdsWithin_le_nhds (eventually_lt_nhds hη)
    have near : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∃ c, ArcOf (fun X Y : {X : P // G.Cong X P0 X Q0} => (L.amFrame ax).len ax X.1 Y.1) γ x (x + h) c) ∧
        ∀ c, ArcOf (fun X Y : {X : P // G.Cong X P0 X Q0} => (L.amFrame ax).len ax X.1 Y.1) γ x (x + h) c →
          |c - √(f' x ^ 2 + bh x ^ 2) * h| ≤ ε * h := fun ε hε => by
      obtain ⟨δ, d0, D⟩ := curve_near2 axT h9 Φ hi t hT hAB c hx hx'.le hf hc hε
      filter_upwards [h0, small δ d0, small (b - x) (by linarith)] with h p1 p2 p3
      have r := arc_near (l := fun X Y : {X : P // G.Cong X P0 X Q0} => (L.amFrame ax).len ax X.1 Y.1)
        (γ := γ) (s := x) (t := x + h) (G := √(f' x ^ 2 + bh x ^ 2)) (ε := ε) (by linarith)
        (fun u v h1 h2 h3 => by
          rw [bC]
          exact D u v (hx.trans h1) h2 (by linarith) (by linarith) (by linarith))
      rw [add_sub_cancel_left] at r
      exact r
    refine ⟨(near 1 one_pos).mono fun h k => k.1, fun {z} hz => ?_⟩
    have lim : Tendsto (fun h => z h / h) (𝓝[>] 0) (𝓝 √(f' x ^ 2 + bh x ^ 2)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [near (ε / 2) (by linarith), hz, h0] with h k1 k2 k3
      have := k1.2 _ k2
      rw [Real.dist_eq, show z h / h - √(f' x ^ 2 + bh x ^ 2) = (z h - √(f' x ^ 2 + bh x ^ 2) * h) / h by
        field_simp, abs_div, abs_of_pos k3, div_lt_iff₀ k3]
      linarith [mul_pos hε k3]
    refine ⟨lim, ?_⟩
    refine quot_one (b0 x) (lim.congr' (by filter_upwards [h0] with h hh; rw [abs_of_pos hh]))
      ((hf x hx hx'.le).mono_left (nhdsWithin_mono _ fun h hh => ne_of_gt hh)) ?_
    filter_upwards [h0] with h hh
    exact hh.ne'
  · have sl : ∀ x, a ≤ x → x ≤ b → f' x = 0 := fun x x0 x1 => by
      refine tendsto_nhds_unique (hf x x0 x1) ((slope_const q x).congr fun h => ?_)
      rw [hq, hq]
    have r := arc (Z := fun x => bh s * x) hs hst ht fun x x0 x1 => by
      have := (slope_id x).const_mul (bh s)
      rw [mul_one] at this
      rw [sl x (hs.trans x0) (x1.trans ht), zero_pow two_ne_zero, zero_add, Real.sqrt_sq (b0 x).le]
      rwa [show bh x = bh s by rw [bC, bC, hq, hq]]
    rw [show 1 / 2 * (Real.exp (q / i) + Real.exp (-(q / i))) * (u - s) = bh s * u - bh s * s by
      rw [hb]; simp only [hq]; ring]
    exact r
  · have ar := area_unit axT h9 Φ hi t hT m hflat
    have eS : ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ s, EquiArea (G.planeG P0 Q0) μ
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1) p q s ↔
          s = p * (fun q => 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i)))) q := fun hp hq s => by
      rw [equi_area axT h9 Φ t ar hi hT hp hq s, Real.sinh_eq]
      constructor <;> intro e <;> rw [e] <;> ring
    have form : ∀ q : ℝ, 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i))) = i * Real.sinh (q / i) :=
      fun q => by rw [Real.sinh_eq]; ring
    have mc : ∀ y, Tendsto (fun q => 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i)))) (𝓝 y)
        (𝓝 ((fun q => 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i)))) y)) := fun y => by
      simp only [form]
      exact ((Real.continuous_sinh.tendsto _).comp (tendsto_id.div_const i)).const_mul i
    have mm : ∀ {p q : ℝ}, p ≤ q → (fun q => 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i)))) p ≤
        (fun q => 1 / 2 * i * (Real.exp (q / i) - Real.exp (-(q / i)))) q := fun {p q} h => by
      have h1 := Real.exp_le_exp.2 (div_le_div_of_nonneg_right h hi.le)
      have h2 := Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h hi.le))
      have := mul_le_mul_of_nonneg_left (show Real.exp (p / i) - Real.exp (-(p / i)) ≤
        Real.exp (q / i) - Real.exp (-(q / i)) by linarith) (show 0 ≤ 1 / 2 * i by linarith)
      exact this
    refine ⟨fun {U} hU {x} hx hx' => ?_, fun {V} hV => area_of_slope eS mc mm f0
      (fun x x0 x1 => (hf x x0 x1).cont) hV⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, d0, D⟩ := area_near eS mc hU (f0 x hx hx'.le) (hf x hx hx'.le).cont
      (show 0 < ε / 2 by linarith)
    have h0 : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    have small : ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ), h < η := fun η hη =>
      nhdsWithin_le_nhds (eventually_lt_nhds hη)
    filter_upwards [h0, small δ d0, small (b - x) (by linarith)] with h p1 p2 p3
    have r := D x (x + h) hx (by linarith) (by linarith) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at r
    rw [Real.dist_eq, show ∀ c : ℝ, U x (x + h) / h - c = (U x (x + h) - c * h) / h from
      fun c => by field_simp, abs_div, abs_of_pos p1, div_lt_iff₀ p1]
    exact lt_of_le_of_lt r (by linarith [mul_pos hε p1])

/-- **Bolyai, Appendix §32, II: the L-line as an example.**  Let γ(x) be the points of the L-line of am
through a, on one side of am, x the abscissa on am, and X = e^{x/i}.  Then it is the curve
y = i log(X + √(X² − 1)); dy/dx → X(X² − 1)^{−½}, dz/dx → X²(X² − 1)^{−½}, "unde per integrationem
invenitur z = i(X² − 1)^½": the arc between two abscissas s < t, as the limit of the inscribed polygons,
is the increment of i(X² − 1)^½.  "(uti §30.)": this is the arc of §30, measured along L. -/
theorem bolyai_32_L (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (_ : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) {X y z : ℝ → ℝ}
      (_ : X = fun x => Real.exp (x / i)) (_ : y = fun x => i * Real.log (X x + √(X x ^ 2 - 1)))
      (_ : z = fun x => i * √(X x ^ 2 - 1)),
      (∀ x, 0 < x → Slope y x (X x / √(X x ^ 2 - 1)) ∧ Slope z x (X x ^ 2 / √(X x ^ 2 - 1))) ∧
      ∀ {A M N : {X : P // G.Cong X P0 X Q0}} {γ ν c : ℝ → {X : P // G.Cong X P0 X Q0}} {s t : ℝ},
        0 < s → s ≤ t → (∀ x, s ≤ x → x ≤ t → (G.planeG P0 Q0).Corr (γ x) (ν x) A M ∧
          IsFoot (G.planeG P0 Q0) A M (c x) (γ x) ∧ l A (c x) = x ∧ (G.planeG P0 Q0).OS A M N (γ x)) →
        IsCurve (G.planeG P0 Q0) l A M N y s t γ ∧ ArcOf l γ s t (z t - z s) ∧
          ∀ x, s ≤ x → x ≤ t → z x = L.arcLen ax hup hn A.1 (γ x).1 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 {l} hl {X y z} eX ey ez => ?_⟩
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  subst hl eX ey ez
  refine ⟨fun x hx => ⟨(slope_line hi hx rfl).2.1, (slope_line hi hx rfl).2.2.1⟩,
    fun {A M N γ ν c s u} hs hst h => ?_⟩
  have sq : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 := fun x => by
    rw [pow_two, ← Real.exp_add]; ring_nf
  have pt : ∀ x, s ≤ x → x ≤ u → 0 < i * Real.log (Real.exp (x / i) + √(Real.exp (x / i) ^ 2 - 1)) ∧
      AtTube (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1) A M N
        (i * Real.log (Real.exp (x / i) + √(Real.exp (x / i) ^ 2 - 1))) x (γ x) ∧
      L.arcLen ax hup hn A.1 (γ x).1 = i * √(Real.exp (x / i) ^ 2 - 1) := fun x x0 x1 => by
    obtain ⟨h1, h2, h3, h4⟩ := h x x0 x1
    have h3 : (L.amFrame ax).len ax A.1 (c x).1 = x := h3
    obtain ⟨o, e1, e2, -⟩ := line_eq axT h9 Φ hi t hT al h1 h2
    simp only [h3, sq] at e1 e2
    have X1 := (slope_line hi (hs.trans_le x0) rfl).1
    have r := Real.sqrt_nonneg (Real.exp (x / i) ^ 2 - 1)
    refine ⟨mul_pos hi (Real.log_pos (by linarith)), ⟨c x, Or.inr o, h3, h2.2, ?_, Or.inr h4⟩, e2⟩
    rw [← e1, Real.log_exp]
    field_simp
  have cv : IsCurve (G.planeG P0 Q0) (fun X Y => (L.amFrame ax).len ax X.1 Y.1) A M N
      (fun x => i * Real.log (Real.exp (x / i) + √(Real.exp (x / i) ^ 2 - 1))) s u γ :=
    fun x x0 x1 => ⟨(pt x x0 x1).1, (pt x x0 x1).2.1⟩
  refine ⟨cv, ?_, fun x x0 x1 => (pt x x0 x1).2.2.symm⟩
  have hAM : A ≠ M := (ncne axT (h s le_rfl hst).1.1.1).1
  refine arc_of_slope (l := fun X Y : {X : P // G.Cong X P0 X Q0} => (L.amFrame ax).len ax X.1 Y.1) (γ := γ)
    (Z := fun x => i * √(Real.exp (x / i) ^ 2 - 1)) (fun X => (L.amFrame ax).len_self ax _) (fun X Y => (L.amFrame ax).len_comm ax _ _)
    (fun X Y W => LFrame.len_tri ax hup hn (L.amFrame ax) _ _ _) hst
    (g := fun x => Real.exp (x / i) ^ 2 / √(Real.exp (x / i) ^ 2 - 1)) (fun x x0 x1 ε hε => ?_)
    (fun x x0 _ => (slope_line hi (hs.trans_le x0) rfl).2.2.1)
  obtain ⟨X1, s1, -, s3⟩ := slope_line hi (hs.trans_le x0) rfl
  obtain ⟨δ, d0, D⟩ := curve_near axT h9 Φ hi t hT hAM cv x0 x1 s1 hε
  refine ⟨δ, d0, fun y y0 y1 hy => ?_⟩
  have r := D y y0 y1 hy
  -- cosh y = X
  have cX : Real.cosh (i * Real.log (Real.exp (x / i) + √(Real.exp (x / i) ^ 2 - 1)) / i) =
      Real.exp (x / i) := by
    have q := Real.sq_sqrt (show 0 ≤ Real.exp (x / i) ^ 2 - 1 by nlinarith)
    have p := Real.sqrt_nonneg (Real.exp (x / i) ^ 2 - 1)
    rw [mul_div_cancel_left₀ _ hi.ne', Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith),
      show (Real.exp (x / i) + √(Real.exp (x / i) ^ 2 - 1))⁻¹ =
        Real.exp (x / i) - √(Real.exp (x / i) ^ 2 - 1) from
        inv_eq_of_mul_eq_one_right (by linear_combination -q)]
    ring
  rw [cX, s3] at r
  exact r

end LFrame

end Tarski
end Bolyai.Absolute
