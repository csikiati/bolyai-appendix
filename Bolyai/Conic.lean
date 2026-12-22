import Bolyai.Excess
import Bolyai.Surface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The circle, the straight line and the conic sections in S (§32, III)

"Aequatione e. g. circuli (ex §31, III), rectae (ex §31, II), sectionis coni (per praec) expressis;
poterunt areae quoque his lineis clausae exprimi."

* `ordin`, `quad_area`, `quad_primitive`: the curves cosh²(y/i) · Q(x) = κ² and the area under them;
* `circle_int`, `line_int`: the integrals for the circle and the straight line;
* `circle_eq`, `line_any`, `line_angle`: the equations of the circle and of the straight line;
* `space_law`, `cone_eq`: the equation of the section of a cone;
* `LFrame.bolyai_32_conic`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The curves cosh²(y/i) · Q(x) = κ² -/

section Quad

open Filter Topology

/-- The positive number with the hyperbolic cosine w, for w > 1. -/
noncomputable def arch (w : ℝ) : ℝ := Real.log (w + √(w ^ 2 - 1))

theorem arch_val {w : ℝ} (h : 1 < w) : 0 < arch w ∧ Real.cosh (arch w) = w ∧ Real.sinh (arch w) = √(w ^ 2 - 1) := by
  have s0 : 0 < w ^ 2 - 1 := by nlinarith
  have s1 := Real.sqrt_pos.2 s0
  have s2 := Real.sq_sqrt s0.le
  have p : 0 < w + √(w ^ 2 - 1) := by linarith
  have e : Real.exp (arch w) = w + √(w ^ 2 - 1) := Real.exp_log p
  have e' : Real.exp (-arch w) = w - √(w ^ 2 - 1) := by
    rw [Real.exp_neg, e]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -s2
  exact ⟨Real.log_pos (by linarith), by rw [Real.cosh_eq, e, e']; ring, by rw [Real.sinh_eq, e, e']; ring⟩

theorem arch_cont {w : ℝ} (h : 1 < w) : ContinuousAt arch w := by
  have c : Continuous (fun w : ℝ => w + √(w ^ 2 - 1)) := by fun_prop
  have p : 0 < w + √(w ^ 2 - 1) := by linarith [Real.sqrt_nonneg (w ^ 2 - 1)]
  exact ContinuousAt.comp (f := fun w : ℝ => w + √(w ^ 2 - 1)) (g := Real.log) (Real.continuousAt_log p.ne') c.continuousAt

/-- The ordinate y = f(x) of the curve cosh²(y/i) · Q(x) = κ². -/
noncomputable def ordin (i κ : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ := i * arch (κ / √(Q x))

theorem ordin_val {i κ : ℝ} (hi : 0 < i) (hκ : 0 < κ) {Q : ℝ → ℝ} {x : ℝ} (h0 : 0 < Q x) (h1 : Q x < κ ^ 2) :
    0 < ordin i κ Q x ∧ Real.cosh (ordin i κ Q x / i) ^ 2 * Q x = κ ^ 2 ∧
      Real.sinh (ordin i κ Q x / i) = √(κ ^ 2 / Q x - 1) ∧ (Continuous Q → Tendsto (ordin i κ Q) (𝓝 x) (𝓝 (ordin i κ Q x))) := by
  have r0 := Real.sqrt_pos.2 h0
  have r1 := Real.sq_sqrt h0.le
  have w1 : 1 < κ / √(Q x) := by
    rw [one_lt_div r0]
    exact lt_of_pow_lt_pow_left₀ 2 hκ.le (by rw [r1]; exact h1)
  obtain ⟨a, b, c⟩ := arch_val w1
  have e : ordin i κ Q x / i = arch (κ / √(Q x)) := mul_div_cancel_left₀ _ hi.ne'
  refine ⟨mul_pos hi a, ?_, ?_, fun cQ => ?_⟩
  · rw [e, b, div_pow, r1, div_mul_cancel₀ _ h0.ne']
  · rw [e, c, div_pow, r1]
  · have k : ContinuousAt (fun x => κ / √(Q x)) x := continuousAt_const.div (Real.continuous_sqrt.comp cQ).continuousAt r0.ne'
    exact (ContinuousAt.comp (f := fun x => κ / √(Q x)) (g := arch) (arch_cont w1) k).tendsto.const_mul i

/-- The integration can be carried out. -/
theorem quad_primitive {i κ a b : ℝ} {Q : ℝ → ℝ} (cQ : Continuous Q) (hab : a ≤ b) (h0 : ∀ x, a ≤ x → x ≤ b → 0 < Q x) :
    ∃ V : ℝ → ℝ, ∀ x, a ≤ x → x ≤ b → Slope V x (i * √(κ ^ 2 / Q x - 1)) := by
  let c : ℝ → ℝ := fun x => max a (min x b)
  have cc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have c1 : ∀ x, 0 < Q (c x) := fun x => h0 _ (le_max_left _ _) (max_le hab (min_le_right _ _))
  have g : Continuous (fun x => i * √(κ ^ 2 / Q (c x) - 1)) :=
    continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.div (cQ.comp cc) (fun x => (c1 x).ne')).sub continuous_const))
  obtain ⟨V, -, hV⟩ := primitive g hab
  refine ⟨V, fun x h1 h2 => ?_⟩
  have e : c x = x := by simp only [c, min_eq_left h2, max_eq_right h1]
  have := slope_of_deriv (hV x h1 h2)
  rwa [e] at this

theorem deriv_arcsin {u : ℝ} (h1 : -1 < u) (h2 : u < 1) : HasDerivAt Real.arcsin (√(1 - u ^ 2))⁻¹ u := by
  have := Real.hasDerivAt_arcsin h1.ne' h2.ne
  rwa [one_div] at this

theorem deriv_arcsin' {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) (h1 : -1 < f x) (h2 : f x < 1) :
    HasDerivAt (fun x => Real.arcsin (f x)) ((√(1 - f x ^ 2))⁻¹ * f') x := (deriv_arcsin h1 h2).comp x h

/-- **The integral for the circle** (i = 1). -/
theorem circle_int {R x : ℝ} (h1 : -R < x) (h2 : x < R) :
    HasDerivAt (fun x => Real.cosh R * Real.arcsin (Real.sinh x * Real.cosh R / (Real.cosh x * Real.sinh R)) -
      Real.arcsin (Real.sinh x / Real.sinh R)) √(Real.cosh R ^ 2 / Real.cosh x ^ 2 - 1) x := by
  have R0 : 0 < R := by linarith
  have S0 := LFrame.sinh_pos_of_pos R0
  have c0 := Real.cosh_pos x
  have a1 := Real.cosh_sq R
  have a2 := Real.cosh_sq x
  have lt : Real.cosh x < Real.cosh R := Real.cosh_lt_cosh.2 (by rw [abs_of_pos R0]; exact abs_lt.2 ⟨h1, h2⟩)
  have d0 : 0 < Real.cosh R ^ 2 - Real.cosh x ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(Real.cosh R ^ 2 - Real.cosh x ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 d0
  have r2 : r ^ 2 = Real.cosh R ^ 2 - Real.cosh x ^ 2 := by rw [hr]; exact Real.sq_sqrt d0.le
  have ds := Real.hasDerivAt_sinh x
  have dc := Real.hasDerivAt_cosh x
  have rt : ∀ {u v : ℝ}, 0 < v → 1 - u ^ 2 = v ^ 2 → √(1 - u ^ 2) = v ∧ -1 < u ∧ u < 1 := fun {u v} hv e => by
    refine ⟨by rw [e, Real.sqrt_sq hv.le], abs_lt.1 ((sq_lt_one_iff_abs_lt_one u).1 ?_)⟩
    linarith [pow_pos hv 2]
  obtain ⟨q1, q2, q3⟩ := rt (u := Real.sinh x * Real.cosh R / (Real.cosh x * Real.sinh R))
    (v := r / (Real.cosh x * Real.sinh R)) (by positivity) (by
      rw [div_pow, div_pow, r2, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      linear_combination -(Real.cosh x ^ 2) * a1 + Real.cosh R ^ 2 * a2)
  obtain ⟨q4, q5, q6⟩ := rt (u := Real.sinh x / Real.sinh R) (v := r / Real.sinh R) (by positivity) (by
      rw [div_pow, div_pow, r2, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      linear_combination a2 - a1)
  have e0 : HasDerivAt (fun x => Real.sinh x * Real.cosh R / (Real.cosh x * Real.sinh R))
      (Real.cosh R / (Real.sinh R * Real.cosh x ^ 2)) x := by
    convert (ds.mul_const (Real.cosh R)).div (dc.mul_const (Real.sinh R)) (mul_pos c0 S0).ne' using 1
    field_simp
    linear_combination -a2
  have e1 := (deriv_arcsin' e0 q2 q3).const_mul (Real.cosh R)
  have e2 := deriv_arcsin' (ds.div_const (Real.sinh R)) q5 q6
  rw [q1] at e1
  rw [q4] at e2
  have goal : √(Real.cosh R ^ 2 / Real.cosh x ^ 2 - 1) = r / Real.cosh x := by
    rw [← Real.sqrt_sq (div_pos r0 c0).le, div_pow, r2]
    congr 1; field_simp
  rw [goal]
  convert e1.sub e2 using 1
  field_simp
  linear_combination r2

/-- **The integral for the straight line** (i = 1), a the sine of its angle. -/
theorem line_int {a x : ℝ} (a0 : 0 < a) (x0 : 0 ≤ x) (h : a * Real.cosh x < 1) :
    HasDerivAt (fun x => Real.arcsin (a * Real.cosh x)) √((1 - a ^ 2) / (1 - a ^ 2 * Real.cosh x ^ 2) - 1) x := by
  have c0 := Real.cosh_pos x
  have p := mul_pos a0 c0
  have q0 : 0 < 1 - (a * Real.cosh x) ^ 2 := by nlinarith
  have e := deriv_arcsin' ((Real.hasDerivAt_cosh x).const_mul a) (by linarith) h
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - (a * Real.cosh x) ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 q0
  have r2 : r ^ 2 = 1 - a ^ 2 * Real.cosh x ^ 2 := by rw [hr, Real.sq_sqrt q0.le]; ring
  rw [← hr] at e
  have goal : √((1 - a ^ 2) / (1 - a ^ 2 * Real.cosh x ^ 2) - 1) = a * Real.sinh x / r := by
    rw [← Real.sqrt_sq (show 0 ≤ a * Real.sinh x / r by positivity), div_pow, ← r2]
    congr 1
    field_simp
    linear_combination -r2 + a ^ 2 * Real.cosh_sq x
  rw [goal]
  convert e using 1
  field_simp

theorem slope_in_units {W : ℝ → ℝ} {i x D : ℝ} (hi : 0 < i) (h : HasDerivAt W D (x / i)) :
    Slope (fun x => i ^ 2 * W (x / i)) x (i * D) := by
  refine slope_of_deriv ?_
  have : HasDerivAt (fun x => i ^ 2 * W (x / i)) (i ^ 2 * (D * (1 / i))) x := (h.comp x ((hasDerivAt_id x).div_const i)).const_mul (i ^ 2)
  convert this using 1
  field_simp

end Quad

section QuadArea

open Filter Topology

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar) {μ : P → P → P → ℝ}
  (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))
include ax h9 hi t hS hμ

/-- **The area under such a curve.** -/
theorem quad_area {κ s u : ℝ} (hκ : 0 < κ) {Q V : ℝ → ℝ} (cQ : Continuous Q)
    (h : ∀ x, s ≤ x → x ≤ u → 0 < Q x ∧ Q x < κ ^ 2) (hV : ∀ x, s ≤ x → x ≤ u → Slope V x (i * √(κ ^ 2 / Q x - 1))) :
    AreaUnder (EquiArea G μ l) (ordin i κ Q) s u (fun s t => V t - V s) ∧
      ∀ {U}, AreaUnder (EquiArea G μ l) (ordin i κ Q) s u U → ∀ {s' u'}, s ≤ s' → s' ≤ u' → u' ≤ u → U s' u' = V u' - V s' := by
  refine area_of_slope (m := fun q => i * Real.sinh (q / i)) (fun hp hq s => ?_) (fun y => ?_) (fun {p q} pq => ?_)
    (fun x h1 h2 => (ordin_val hi hκ (h x h1 h2).1 (h x h1 h2).2).1)
    (fun x h1 h2 => (ordin_val hi hκ (h x h1 h2).1 (h x h1 h2).2).2.2.2 cQ) (fun x h1 h2 => ?_)
  · rw [equi_area ax h9 Φ t hμ hi hS hp hq s, mul_assoc]
  · have : Continuous (fun q => i * Real.sinh (q / i)) := by fun_prop
    exact this.tendsto y
  · exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right pq hi.le)) hi.le
  · rw [(ordin_val hi hκ (h x h1 h2).1 (h x h1 h2).2).2.2.1]
    exact hV x h1 h2

omit hi in
/-- **The area of a right triangle by the angle at a and the leg on ab.** -/
theorem right_area {A K X : P} (n : ¬ G.Col A K X) (p : G.Per A K X) :
    μ A K X = i ^ 2 * (Real.arcsin (Real.sin (Real.pi / 2 * ang ax Φ K A X) * Real.cosh (l A K / i)) -
      Real.pi / 2 * ang ax Φ K A X) := by
  have pi0 := half_pos Real.pi_pos
  have n' : ¬ G.Col X K A := fun k => n (by cp ax k)
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have r := right_range ax h9 Φ hS n p
  have r' := right_range ax h9 Φ hS n' p'
  have s1 := trig_sin ax h9 Φ t hS n p
  have s2 := trig_cos ax h9 Φ t hS n' p'
  have cm := dcomm ax Φ t
  have c1 := ang_comm ax Φ (X := X) (Y := A) (Z := K) (fun k => n (by cp ax k))
  have c2 := ang_comm ax Φ (X := A) (Y := X) (Z := K) (fun k => n (by cp ax k))
  have s0 := t.pos (ncne ax n).2.1 |> LFrame.sinh_pos_of_pos
  have e : Real.cos (Real.pi / 2 * ang ax Φ A X K) = Real.sin (Real.pi / 2 * ang ax Φ K A X) * Real.cosh (l A K / i) := by
    rw [cm X A, cm X K] at s2
    rw [c1, cm X K] at s1
    refine mul_right_cancel₀ s0.ne' ?_
    rw [s2, s1]; ring
  have rt : ang ax Φ A K X = 1 := ang_right ax h9 Φ p (ncne ax n).1 (ncne ax n).2.2.symm
  rw [← e, hμ, defect_nc ax Φ n, rt, ← Real.sin_pi_div_two_sub, Real.arcsin_sin]
  · ring
  · rw [c2] ; nlinarith [r'.1, r'.2.1, r'.2.2]
  · rw [c2] ; nlinarith [r'.1, r'.2.1, r'.2.2]

end QuadArea

/-! ### The equations -/

section Equations

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)

omit h9 in
include ax t in
/-- The points of the axis. -/
theorem coord_axis {A B N : P} (hAB : A ≠ B) (hi : 0 < i) :
    HasCoord G l A B N A 0 0 ∧ HasCoord G l A B N B (l A B) 0 := by
  have z := dself ax Φ t A
  have z' : l A A = 0 := (div_eq_zero_iff.1 z).resolve_right hi.ne'
  have p := t.pos hAB
  have p' : 0 < l A B := by have := mul_pos p hi; rwa [div_mul_cancel₀ _ hi.ne'] at this
  exact ⟨⟨A, cll ax _ _, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W A, Or.inl ⟨le_rfl, Or.inl rfl, z'⟩, Or.inl ⟨rfl, rfl⟩⟩,
    ⟨B, crr ax _ _, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W B, Or.inl ⟨p'.le, Or.inr (orefl ax hAB.symm), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩

include ax h9 hi t hS

/-- The distance by coordinates, as a product. -/
theorem coord_prod {A B N X Y : P} (n : ¬ G.Col A B N) {x y x' y' : ℝ} (hX : HasCoord G l A B N X x y)
    (hY : HasCoord G l A B N Y x' y') : Real.cosh (l X Y / i) = Real.cosh (y' / i) * Real.cosh (y / i) * Real.cosh ((x - x') / i) -
      Real.sinh (y' / i) * Real.sinh (y / i) := by
  have := coord_dist ax h9 Φ t hS n (coord_scale hi hX) (coord_scale hi hY)
  rw [sub_div]
  linarith

/-- **The equation of the circle** about m = (p, q) with the radius r. -/
theorem circle_eq {A B N X M : P} (n : ¬ G.Col A B N) {x y p q r : ℝ} (hX : HasCoord G l A B N X x y)
    (hM : HasCoord G l A B N M p q) (hr : 0 ≤ r) : l M X = r ↔ Real.cosh (q / i) * Real.cosh (y / i) * Real.cosh ((x - p) / i) -
      Real.sinh (q / i) * Real.sinh (y / i) = Real.cosh (r / i) := by
  have k := coord_prod ax h9 Φ hi t hS n hX hM
  have cm : l X M / i = l M X / i := dcomm ax Φ t X M
  rw [cm] at k
  rw [← k]
  constructor
  · intro e; rw [e]
  · intro e
    have a : 0 ≤ l M X / i := dnn ax Φ t M X
    have b := div_nonneg hr hi.le
    have : l M X / i = r / i := by
      rcases lt_trichotomy (l M X / i) (r / i) with h' | h' | h'
      · exact absurd e (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne
      · exact h'
      · exact absurd e (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne'
    exact (div_left_inj₀ hi.ne').1 this

/-- **The equation of a straight line**: it is linear in cosh y cosh x, cosh y sinh x, sinh y. -/
theorem line_any {A B N U V : P} (n : ¬ G.Col A B N) (hUV : U ≠ V) : ∃ p q r : ℝ, ¬ (p = 0 ∧ q = 0 ∧ r = 0) ∧
    ∀ {X x y}, HasCoord G l A B N X x y → (G.Col U V X ↔ p * (Real.cosh (y / i) * Real.cosh (x / i)) +
      q * (Real.cosh (y / i) * Real.sinh (x / i)) + r * Real.sinh (y / i) = 0) := by
  -- the line is the locus of the points equally far from s and s'
  obtain ⟨S, nS⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV
  obtain ⟨H, cH, pH⟩ := foot_ex ax S U V
  obtain ⟨S', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H S
  have hSH : S ≠ H := fun e => nS (by rw [e]; exact cH)
  have hSS : S ≠ S' := fun e => hSH (by have := m.1; rw [← e] at this; exact ax.h6 _ _ this)
  have locus : ∀ X, G.Col U V X ↔ G.Cong X S X S' := fun X => by
    constructor
    · intro c
      obtain ⟨S2, m2, e⟩ := pH X c
      rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 m] at e
    · intro e
      have on : ∀ {W}, G.Col U V W → G.Cong W S W S' := fun {W} c => by
        obtain ⟨S2, m2, e⟩ := pH W c
        rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 m] at e
      exact h9 U V X S S' hSS (on (cll ax _ _)) (on (crr ax _ _)) e
  have ex := fun X => coord_exists ax h9 Φ t n X
  have up : ∀ {X x y}, HasCoord G (fun X Y => l X Y / i) A B N X x y → HasCoord G l A B N X (i * x) (i * y) := fun {X x y} h => by
    have := coord_scale (inv_pos.2 hi) h
    simp only [div_inv_eq_mul, div_mul_cancel₀ _ hi.ne'] at this
    rwa [mul_comm x, mul_comm y] at this
  obtain ⟨a, b, hs⟩ := ex S
  obtain ⟨a', b', hs'⟩ := ex S'
  have hs := up hs
  have hs' := up hs'
  have key : ∀ {X x y}, HasCoord G l A B N X x y → (G.Cong X S X S' ↔
      (Real.cosh b * Real.cosh a - Real.cosh b' * Real.cosh a') * (Real.cosh (y / i) * Real.cosh (x / i)) +
        (Real.cosh b' * Real.sinh a' - Real.cosh b * Real.sinh a) * (Real.cosh (y / i) * Real.sinh (x / i)) +
          (Real.sinh b' - Real.sinh b) * Real.sinh (y / i) = 0) := fun {X x y} h => by
    have k := coord_prod ax h9 Φ hi t hS n h hs
    have k' := coord_prod ax h9 Φ hi t hS n h hs'
    rw [sub_div, mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne', Real.cosh_sub] at k k'
    constructor
    · intro e
      have e : l X S / i = l X S' / i := t.cong e
      rw [e] at k
      linear_combination k' - k
    · intro e
      exact t.eq (d_eq_of_cosh ax Φ t (show Real.cosh (l X S / i) = Real.cosh (l X S' / i) by rw [k, k']; linear_combination e))
  refine ⟨_, _, _, fun ⟨e1, e2, e3⟩ => ?_, fun {X x y} h => (locus X).trans (key h)⟩
  have c : G.Cong S S S S' := (key hs).2 (by rw [e1, e2, e3]; ring)
  exact hSS (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 c))

/-- **The line through a at the angle α**: sinh y cos α = sin α cosh y sinh x, that is, tanh y = tang α sinh x. -/
theorem line_angle {A B N C : P} (nC : ¬ G.Col A B C) (os : G.OS A B N C) {X : P} {x y : ℝ} (h : HasCoord G l A B N X x y) :
    G.Col A C X ↔ Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (y / i) =
      Real.sin (Real.pi / 2 * ang ax Φ B A C) * (Real.cosh (y / i) * Real.sinh (x / i)) := by
  have n : ¬ G.Col A B N := by obtain ⟨_, a, -⟩ := os; exact a.1
  obtain ⟨hAB, hAC, -⟩ := ncne ax nC
  obtain ⟨cA, cB⟩ := coord_axis (N := N) ax Φ t hAB hi
  obtain ⟨c, d, hC⟩ := coord_exists ax h9 Φ t n C
  -- c is above the axis
  have d0 : 0 < d := by
    obtain ⟨H, cH, -, -, hd⟩ := hC
    rcases hd with ⟨-, e⟩ | ⟨h, -, -⟩ | ⟨-, ts, -⟩
    · exact absurd (by rw [e]; exact cH) nC
    · exact h
    · exact absurd ts (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 · os)
  have hC' : HasCoord G l A B N C (i * c) (i * d) := by
    have := coord_scale (inv_pos.2 hi) hC
    simp only [div_inv_eq_mul, div_mul_cancel₀ _ hi.ne'] at this
    rwa [mul_comm c, mul_comm d] at this
  -- the angle by the coordinates of c
  have k1 := coord_prod ax h9 Φ hi t hS n cA hC'
  have k2 := coord_prod ax h9 Φ hi t hS n cB hC'
  have lc := law_cos ax h9 Φ t hS nC
  have s1 := LFrame.sinh_pos_of_pos (t.pos hAB)
  have s2 := LFrame.sinh_pos_of_pos (t.pos hAC)
  simp only [zero_sub, zero_div, sub_div, mul_div_cancel_left₀ _ hi.ne', neg_div, Real.cosh_neg, Real.cosh_zero, Real.sinh_zero,
    mul_one, mul_zero, sub_zero] at k1 k2
  have co : Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (l A C / i) = Real.cosh d * Real.sinh c := by
    refine mul_left_cancel₀ s1.ne' ?_
    rw [k1, k2, Real.cosh_sub] at lc
    linear_combination lc
  have si : Real.sin (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (l A C / i) = Real.sinh d := by
    have a0 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) nC
    have a2 := Φ.ameas_lt_two ax h9 (A := B) (B := A) (C := C) nC
    have pi0 := half_pos Real.pi_pos
    have p : 0 < Real.sin (Real.pi / 2 * ang ax Φ B A C) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 a0) (by linarith [mul_lt_mul_of_pos_left a2 pi0])
    refine (sq_eq_sq₀ (mul_pos p s2).le (LFrame.sinh_pos_of_pos d0).le).1 ?_
    have a := Real.cosh_sq (l A C / i)
    rw [k1] at a
    rw [mul_pow, Real.sin_sq]
    linear_combination -a + Real.cosh_sq d + Real.cosh d ^ 2 * Real.cosh_sq c -
      (Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (l A C / i) + Real.cosh d * Real.sinh c) * co
  obtain ⟨p, q, r, ne, eq⟩ := line_any ax h9 Φ hi t hS n hAC
  have e1 := (eq cA).1 (cll ax _ _)
  have e2 := (eq hC').1 (crr ax _ _)
  simp only [zero_div, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero] at e1
  rw [e1, zero_mul, zero_add, mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne', ← co, ← si] at e2
  have e3 : q * Real.cos (Real.pi / 2 * ang ax Φ B A C) + r * Real.sin (Real.pi / 2 * ang ax Φ B A C) = 0 := by
    refine mul_right_cancel₀ s2.ne' ?_
    linear_combination e2
  rw [eq h, e1]
  have cs := Real.sin_sq_add_cos_sq (Real.pi / 2 * ang ax Φ B A C)
  generalize Real.cos (Real.pi / 2 * ang ax Φ B A C) = α at *
  generalize Real.sin (Real.pi / 2 * ang ax Φ B A C) = β at *
  obtain ⟨k, hk⟩ : ∃ k, k = r * α - q * β := ⟨_, rfl⟩
  have eq' : q = -(k * β) := by rw [hk]; linear_combination -q * cs + α * e3
  have er : r = k * α := by rw [hk]; linear_combination -r * cs + β * e3
  have k0 : k ≠ 0 := fun h => ne ⟨e1, by rw [eq', h]; ring, by rw [er, h]; ring⟩
  rw [eq', er]
  constructor
  · intro h
    refine mul_left_cancel₀ k0 ?_
    linear_combination h
  · intro h
    linear_combination k * h

end Equations

/-! ### The section of a cone -/

section Cone

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) {i : ℝ} (hi : 0 < i)
  (T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar)
include ax T3

/-- The law of cosines in space, for a point r′ on the ray or. -/
theorem space_law {O Q R R' : P} (n : ¬ G.Col O Q R) {φ : ℝ} (h : IsAng (G := G) Q O R φ) (o : G.Out O R' R) :
    Real.cosh (F.len ax Q R' / i) = Real.cosh (F.len ax O Q / i) * Real.cosh (F.len ax O R' / i) -
      Real.sinh (F.len ax O Q / i) * Real.sinh (F.len ax O R' / i) * Real.cos (Real.pi / 2 * φ) := by
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, q, o', r, eq, eo, er, e⟩ := h
  subst eq eo er
  have nT : ¬ (G.planeG P0 Q0).Col o' q r := n
  have c := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  have hR : G.Cong R' P0 R' Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax c) o.2.1.symm o'.2 r.2
  obtain ⟨t, hS⟩ := T3 hPQ axT h9 Φ
  have oT : (G.planeG P0 Q0).Out o' ⟨R', hR⟩ r := out_T.2 o
  have nT' : ¬ (G.planeG P0 Q0).Col o' q ⟨R', hR⟩ := fun k => n (c3 ax o.1.symm (cll ax _ _) (by have k : G.Col o'.1 q.1 R' := k; cp ax k) c)
  have a := ang_out axT Φ (X := q) (Y := o') (Z := r) (fun k => nT k) (orefl axT (ncne axT nT).1.symm) oT
  have k := law_cos axT h9 Φ t hS nT'
  rw [e, a]
  exact k

include hup hn hi

/-- **The equation of a conic section.**  The vertex o stands at the height h over a, the axis oq lies over the line ab and
makes the angle ψ with the perpendicular oa, on the side of b, and φ is the angle of the generating line or with the axis. -/
theorem cone_eq {P0 Q0 N' : P} (hPQ : P0 ≠ Q0) {A B N : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B N) (nN : ¬ G.Cong N' P0 N' Q0) {O Q R : P} {h ξ ζ ψ φ : ℝ} (h0 : 0 < h)
    (cO : HasCoord3 G P0 Q0 N' (F.len ax) A B N O 0 0 h) (cQ : HasCoord3 G P0 Q0 N' (F.len ax) A B N Q ξ 0 ζ) (hξ : 0 ≤ ξ)
    (hψ : (ψ = 0 ∧ G.Out O Q A.1) ∨ (¬ G.Col O Q A.1 ∧ IsAng (G := G) Q O A.1 ψ ∧ 0 < ψ ∧ ψ < 2))
    (nR : ¬ G.Col O Q R) (hφ : IsAng (G := G) Q O R φ) (φ0 : 0 < φ) (φ1 : φ < 1) {X : P} {x y : ℝ}
    (cX : HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y 0) :
    G.CongA Q O X Q O R ↔ 0 < Real.sin (Real.pi / 2 * ψ) * Real.sinh (x / i) +
        Real.cos (Real.pi / 2 * ψ) * Real.sinh (h / i) * Real.cosh (x / i) ∧
      Real.cosh (y / i) ^ 2 * (Real.cos (Real.pi / 2 * φ) ^ 2 * Real.cosh (h / i) ^ 2 * Real.cosh (x / i) ^ 2 -
        (Real.sin (Real.pi / 2 * ψ) * Real.sinh (x / i) + Real.cos (Real.pi / 2 * ψ) * Real.sinh (h / i) * Real.cosh (x / i)) ^ 2) =
          Real.cos (Real.pi / 2 * φ) ^ 2 := by
  have pi0 := half_pos Real.pi_pos
  have dist := fun {X Y : P} {x y z x' y' z' : ℝ} (hX : HasCoord3 G P0 Q0 N' (F.len ax) A B N X x y z)
    (hY : HasCoord3 G P0 Q0 N' (F.len ax) A B N Y x' y' z') => coord3_dist ax hup hn F hi T3 hPQ n nN hX hY
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ n
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, -⟩ := T3 hPQ axT h9 Φ
  have pr : ∀ {X x y}, HasCoord (G.planeG P0 Q0) (fun X Y => F.len ax X.1 Y.1) A B N X x y →
      HasCoord3 G P0 Q0 N' (F.len ax) A B N X.1 x y 0 := fun {X x y} h =>
    ⟨X, h, X.2, fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X.1), Or.inl ⟨rfl, rfl⟩⟩
  have cA := pr (coord_axis (N := N) axT Φ t (ncne axT n).1 hi).1
  have hOQ := (ncne ax nR).1
  have s0 : 0 < h / i := div_pos h0 hi
  have ss := LFrame.sinh_pos_of_pos s0
  have sρ := LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hOQ) hi)
  -- the distances
  have dOA := dist cO cA
  have dOQ := dist cO cQ
  have dQA := dist cQ cA
  have dOX := dist cO cX
  have dQX := dist cQ cX
  simp only [zero_div, Real.cosh_zero, Real.sinh_zero, mul_one, one_mul, mul_zero, zero_mul, sub_zero, sub_self, zero_sub,
    Real.cosh_neg] at dOA dOQ dQA dOX dQX
  have eOA : F.len ax O A.1 / i = h / i := by
    have a := div_nonneg (F.len_nonneg ax O A.1) hi.le
    rcases lt_trichotomy (F.len ax O A.1 / i) (h / i) with k | k | k
    · exact absurd dOA (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg s0.le])).ne
    · exact k
    · exact absurd dOA (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg s0.le])).ne'
  -- the direction of the axis
  have w1 : Real.sinh (F.len ax O Q / i) * Real.cos (Real.pi / 2 * ψ) * Real.sinh (h / i) =
      Real.cosh (h / i) * Real.cosh (F.len ax O Q / i) - Real.cosh (ζ / i) * Real.cosh (ξ / i) := by
    rcases hψ with ⟨e, o⟩ | ⟨nA, hA, -, -⟩
    · rw [e, mul_zero, Real.cos_zero, mul_one, ← dQA]
      have : Real.cosh (F.len ax Q A.1 / i) = Real.cosh (h / i - F.len ax O Q / i) := by
        rw [← eOA]
        rcases o.2.2 with b | b
        · rw [F.len_add ax b]; congr 1; ring
        · rw [F.len_add ax b, ← Real.cosh_neg, F.len_comm ax Q A.1]; congr 1; ring
      rw [this, Real.cosh_sub]; ring
    · have := space_law ax F T3 nA hA (orefl ax (ncne ax nA).2.1.symm)
      rw [eOA, dQA] at this
      linear_combination this
  have w2 : Real.sinh (F.len ax O Q / i) * Real.sin (Real.pi / 2 * ψ) = Real.cosh (ζ / i) * Real.sinh (ξ / i) := by
    have sp : 0 ≤ Real.sin (Real.pi / 2 * ψ) := by
      rcases hψ with ⟨e, -⟩ | ⟨-, -, a, b⟩
      · rw [e, mul_zero, Real.sin_zero]
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos pi0 a).le (by linarith [mul_lt_mul_of_pos_left b pi0])
    refine (sq_eq_sq₀ (mul_nonneg sρ.le sp) (mul_nonneg (Real.cosh_pos _).le (sinh_nn (div_nonneg hξ hi.le)))).1 ?_
    refine mul_left_cancel₀ (pow_pos ss 2).ne' ?_
    have a1 := Real.cosh_sq (F.len ax O Q / i)
    have a2 := Real.cosh_sq (h / i)
    have a3 := Real.cosh_sq (ζ / i)
    have a4 := Real.cosh_sq (ξ / i)
    have a5 := Real.sin_sq (Real.pi / 2 * ψ)
    rw [dOQ] at a1 w1
    generalize Real.cosh (h / i) = c at *
    generalize Real.sinh (h / i) = s at *
    generalize Real.cosh (ζ / i) = c' at *
    generalize Real.sinh (ζ / i) = s' at *
    generalize Real.cosh (ξ / i) = k at *
    generalize Real.sinh (ξ / i) = m at *
    generalize Real.sinh (F.len ax O Q / i) = ρ at *
    generalize Real.cos (Real.pi / 2 * ψ) = α at *
    generalize Real.sin (Real.pi / 2 * ψ) = β at *
    linear_combination s ^ 2 * ρ ^ 2 * a5 - (ρ * α * s + (c * (c * c' * k - s * s') - c' * k)) * w1 - s ^ 2 * a1 +
      (c' ^ 2 * k ^ 2 - (c * c' * k - s * s') ^ 2) * a2 + s ^ 2 * c' ^ 2 * a4 + s ^ 2 * a3
  obtain ⟨K, hK⟩ : ∃ K, K = Real.sin (Real.pi / 2 * ψ) * Real.sinh (x / i) +
      Real.cos (Real.pi / 2 * ψ) * Real.sinh (h / i) * Real.cosh (x / i) := ⟨_, rfl⟩
  rw [← hK]
  -- the product of x with the direction of the axis
  have wX : Real.sinh (F.len ax O Q / i) * (Real.cosh (y / i) * K) =
      Real.cosh (F.len ax O Q / i) * Real.cosh (F.len ax O X / i) - Real.cosh (F.len ax Q X / i) := by
    rw [dOX, dQX, Real.cosh_sub, hK]
    linear_combination Real.cosh (y / i) * Real.sinh (x / i) * w2 + Real.cosh (y / i) * Real.cosh (x / i) * w1
  have cφ : 0 < Real.cos (Real.pi / 2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos pi0 φ0], by linarith [mul_lt_mul_of_pos_left φ1 pi0]⟩
  have cy := Real.cosh_pos (y / i)
  have hOX : O ≠ X := fun e => by
    rw [e, F.len_self ax, zero_div, Real.cosh_zero] at dOX
    have a1 := one_lt_cosh s0
    have a2 := one_le_mul_of_one_le_of_one_le (cosh_ge (y / i)) (cosh_ge (x / i))
    nlinarith
  have sη := LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax hOX) hi)
  have sη2 := Real.cosh_sq (F.len ax O X / i)
  rw [dOX] at sη2
  obtain ⟨R', oR, eR⟩ := LFrame.ray_pt ax (ncne ax nR).2.1.symm hOX
  have law := space_law ax F T3 nR hφ oR
  rw [F.len_cong ax eR] at law
  have eqv : Real.cosh (y / i) * K = Real.sinh (F.len ax O X / i) * Real.cos (Real.pi / 2 * φ) ↔
      0 < K ∧ Real.cosh (y / i) ^ 2 * (Real.cos (Real.pi / 2 * φ) ^ 2 * Real.cosh (h / i) ^ 2 * Real.cosh (x / i) ^ 2 - K ^ 2) =
        Real.cos (Real.pi / 2 * φ) ^ 2 := by
    constructor
    · intro e
      refine ⟨pos_of_mul_pos_right (by rw [e]; exact mul_pos sη cφ) cy.le, ?_⟩
      linear_combination -(Real.cosh (y / i) * K + Real.sinh (F.len ax O X / i) * Real.cos (Real.pi / 2 * φ)) * e +
        Real.cos (Real.pi / 2 * φ) ^ 2 * sη2
    · rintro ⟨K0, e⟩
      refine (sq_eq_sq₀ (mul_pos cy K0).le (mul_pos sη cφ).le).1 ?_
      linear_combination -e + Real.cos (Real.pi / 2 * φ) ^ 2 * sη2
  rw [← eqv]
  have oQ := orefl ax hOQ.symm
  have oX := orefl ax hOX.symm
  constructor
  · intro g
    have e := F.len_cong ax (g.2.2.2.2 Q X Q R' oQ oX oQ oR (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 eR))
    rw [← e] at law
    refine mul_left_cancel₀ sρ.ne' ?_
    rw [wX, law]; ring
  · intro e
    have e1 : Real.cosh (F.len ax Q X / i) = Real.cosh (F.len ax Q R' / i) := by
      rw [law]
      linear_combination wX - Real.sinh (F.len ax O Q / i) * e
    have a := div_nonneg (F.len_nonneg ax Q X) hi.le
    have b := div_nonneg (F.len_nonneg ax Q R') hi.le
    have e2 : F.len ax Q X / i = F.len ax Q R' / i := by
      rcases lt_trichotomy (F.len ax Q X / i) (F.len ax Q R' / i) with k | k | k
      · exact absurd e1 (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne
      · exact k
      · exact absurd e1 (Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg a, abs_of_nonneg b])).ne'
    exact l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ oX oQ oR (cong_refl ax.h1 ax.h2 _ _)
      (cong_symm ax.h1 ax.h2 eR) ((F.cong_iff_len_eq ax).2 ((div_left_inj₀ hi.ne').1 e2))

end Cone

/-- The line of the angle α as a curve of the second degree. -/
theorem line_quad {α X Y : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.cos α * Real.sinh Y = Real.sin α * (Real.cosh Y * Real.sinh X) ↔
      Real.cosh Y ^ 2 * (1 - Real.sin α ^ 2 * Real.cosh X ^ 2) = Real.cos α ^ 2 := by
  have s0 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have a1 := Real.cosh_sq X
  have a2 := Real.cosh_sq Y
  have a3 := Real.sin_sq_add_cos_sq α
  rw [← sq_eq_sq₀ (mul_nonneg c0.le (sinh_nn hY)) (mul_nonneg s0.le (mul_nonneg (Real.cosh_pos Y).le (sinh_nn hX)))]
  constructor
  · intro e
    linear_combination e - Real.sin α ^ 2 * Real.cosh Y ^ 2 * a1 + Real.cos α ^ 2 * a2 - Real.cosh Y ^ 2 * a3
  · intro e
    linear_combination e + Real.sin α ^ 2 * Real.cosh Y ^ 2 * a1 - Real.cos α ^ 2 * a2 + Real.cosh Y ^ 2 * a3

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §32, III: the circle, the straight line and the conic section** ("Aequatione e. g. circuli (ex
§31, III), rectae (ex §31, II), sectionis coni (per praec) expressis; poterunt areae quoque his lineis clausae exprimi").
Let i be the length of §30; in a plane of S let x and y be the abscissa and the ordinate on the line ab, y on the side
of n; d is the length, and lengths are taken in units of i in the formulas.
1. **The circle** about m = (p, q) with the radius r: cosh q cosh y cosh(x − p) − sinh q sinh y = cosh r; about a:
   cosh²y cosh²x = cosh²r.
2. **The straight line**: P cosh y cosh x + Q cosh y sinh x + R sinh y = 0, for every line; the line ac through a, at the
   angle α with ab: cos α sinh y = sin α cosh y sinh x, or, for α < R and above the ray ab,
   cosh²y (1 − sin²α cosh²x) = cos²α.
3. **The conic section**: the vertex o stands at the height h over a; the axis oq of the cone lies in the plane
   perpendicular over ab and makes the angle ψ with oa, on the side of b; or is a generating line, and φ < R its angle
   with the axis.  Let k = sin ψ sinh x + cos ψ sinh h cosh x.  A point of the plane is on the cone that or describes
   about oq if and only if k > 0 and cosh²y (cos²φ cosh²h cosh²x − k²) = cos²φ.
4. **The areas**: all these curves have the form cosh²y · Q(x) = κ².  With y = `ordin` i κ Q (x), positive where
   0 < Q < κ², the area between the curve and ab is the increment of any V with the slope i √(κ²/Q − 1); there is such
   a V wherever Q > 0, and no other area under the curve.  The curve lies in the same way below ab.
5. **For the circle** V = i² (cosh r arcsin(tanh x : tanh r) − arcsin(sinh x : sinh r)), and twice its increment from
   −r to r is ⊙r, the area of the circle in §32, IV.
6. **For the straight line** V = i² arcsin(sin α cosh x), and its increment from 0 to ak is the area of the triangle akx,
   right at k. -/
theorem bolyai_32_conic (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 N' : P} (_ : P0 ≠ Q0) (_ : ¬ G.Cong N' P0 N' Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {A B N : {X : P // G.Cong X P0 X Q0}} (_ : ¬ (G.planeG P0 Q0).Col A B N) {l : P → P → ℝ}
      (_ : l = (L.amFrame ax).len ax) {d : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : d = fun X Y => l X.1 Y.1),
      -- 1. the circle
      (∀ {X x y}, HasCoord (G.planeG P0 Q0) d A B N X x y → ∀ {r : ℝ}, 0 ≤ r →
        (∀ {M p q}, HasCoord (G.planeG P0 Q0) d A B N M p q → (d M X = r ↔
          Real.cosh (q / i) * Real.cosh (y / i) * Real.cosh ((x - p) / i) - Real.sinh (q / i) * Real.sinh (y / i) =
            Real.cosh (r / i))) ∧
        (d A X = r ↔ Real.cosh (y / i) ^ 2 * Real.cosh (x / i) ^ 2 = Real.cosh (r / i) ^ 2)) ∧
      -- 2. the straight line
      (∀ {U V}, U ≠ V → ∃ p q r : ℝ, ¬ (p = 0 ∧ q = 0 ∧ r = 0) ∧
        ∀ {X x y}, HasCoord (G.planeG P0 Q0) d A B N X x y → ((G.planeG P0 Q0).Col U V X ↔
          p * (Real.cosh (y / i) * Real.cosh (x / i)) + q * (Real.cosh (y / i) * Real.sinh (x / i)) +
            r * Real.sinh (y / i) = 0)) ∧
      (∀ {C} {α : ℝ}, (G.planeG P0 Q0).OS A B N C → α = Real.pi / 2 * ang axT Φ B A C →
        ∀ {X x y}, HasCoord (G.planeG P0 Q0) d A B N X x y →
          ((G.planeG P0 Q0).Col A C X ↔ Real.cos α * Real.sinh (y / i) = Real.sin α * (Real.cosh (y / i) * Real.sinh (x / i))) ∧
          (α < Real.pi / 2 → 0 ≤ x → 0 ≤ y → ((G.planeG P0 Q0).Col A C X ↔
            Real.cosh (y / i) ^ 2 * (1 - Real.sin α ^ 2 * Real.cosh (x / i) ^ 2) = Real.cos α ^ 2))) ∧
      -- 3. the conic section
      (∀ {O Q R : P} {h ξ ζ ψ φ : ℝ}, 0 < h → HasCoord3 G P0 Q0 N' l A B N O 0 0 h → HasCoord3 G P0 Q0 N' l A B N Q ξ 0 ζ →
        0 ≤ ξ → ((ψ = 0 ∧ G.Out O Q A.1) ∨ (¬ G.Col O Q A.1 ∧ IsAng (G := G) Q O A.1 ψ ∧ 0 < ψ ∧ ψ < 2)) →
        ¬ G.Col O Q R → IsAng (G := G) Q O R φ → 0 < φ → φ < 1 → ∀ {k W : ℝ → ℝ},
        k = (fun x => Real.sin (Real.pi / 2 * ψ) * Real.sinh (x / i) +
          Real.cos (Real.pi / 2 * ψ) * Real.sinh (h / i) * Real.cosh (x / i)) →
        W = (fun x => Real.cos (Real.pi / 2 * φ) ^ 2 * Real.cosh (h / i) ^ 2 * Real.cosh (x / i) ^ 2 - k x ^ 2) →
        Continuous W ∧ ∀ {X x y}, HasCoord (G.planeG P0 Q0) d A B N X x y →
          (G.CongA Q O X.1 Q O R ↔ 0 < k x ∧ Real.cosh (y / i) ^ 2 * W x = Real.cos (Real.pi / 2 * φ) ^ 2)) ∧
      ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ},
        IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ d →
        -- 4. the areas
        (∀ {κ : ℝ} {Q : ℝ → ℝ}, 0 < κ → Continuous Q →
          (∀ x, 0 < Q x → Q x < κ ^ 2 → 0 < ordin i κ Q x ∧ Real.cosh (ordin i κ Q x / i) ^ 2 * Q x = κ ^ 2) ∧
          (∀ {a b}, a ≤ b → (∀ x, a ≤ x → x ≤ b → 0 < Q x) →
            ∃ V : ℝ → ℝ, ∀ x, a ≤ x → x ≤ b → Slope V x (i * √(κ ^ 2 / Q x - 1))) ∧
          ∀ {s u} {V : ℝ → ℝ}, (∀ x, s ≤ x → x ≤ u → 0 < Q x ∧ Q x < κ ^ 2) →
            (∀ x, s ≤ x → x ≤ u → Slope V x (i * √(κ ^ 2 / Q x - 1))) →
            AreaUnder (EquiArea (G.planeG P0 Q0) μ d) (ordin i κ Q) s u (fun s t => V t - V s) ∧
              ∀ {U}, AreaUnder (EquiArea (G.planeG P0 Q0) μ d) (ordin i κ Q) s u U →
                ∀ {s' u'}, s ≤ s' → s' ≤ u' → u' ≤ u → U s' u' = V u' - V s') ∧
        -- 5. the circle
        (∀ {r : ℝ}, 0 < r → ∀ {V : ℝ → ℝ}, V = (fun x => i ^ 2 * (Real.cosh (r / i) *
            Real.arcsin (Real.sinh (x / i) * Real.cosh (r / i) / (Real.cosh (x / i) * Real.sinh (r / i))) -
              Real.arcsin (Real.sinh (x / i) / Real.sinh (r / i)))) →
          Continuous V ∧ (∀ x, -r < x → x < r → Slope V x (i * √(Real.cosh (r / i) ^ 2 / Real.cosh (x / i) ^ 2 - 1))) ∧
            ∀ c, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ d r c ↔ c = 2 * (V r - V (-r))) ∧
        -- 6. the straight line
        ∀ {α : ℝ}, 0 < α → α < Real.pi / 2 → ∀ {V : ℝ → ℝ},
          V = (fun x => i ^ 2 * Real.arcsin (Real.sin α * Real.cosh (x / i))) →
          (∀ x, 0 ≤ x → Real.sin α * Real.cosh (x / i) < 1 →
            Slope V x (i * √(Real.cos α ^ 2 / (1 - Real.sin α ^ 2 * Real.cosh (x / i) ^ 2) - 1))) ∧
          ∀ {A K X}, ¬ (G.planeG P0 Q0).Col A K X → (G.planeG P0 Q0).Per A K X → α = Real.pi / 2 * ang axT Φ K A X →
            μ A K X = V (d A K) - V 0 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0 N'} hPQ nN axT Φ {A B N} n {l} hl {d} hd => ?_⟩
  subst hl hd
  have T3 : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame), Trig (G.planeG P0 Q0) (ang axT Φ)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar := fun h axT h9 Φ =>
    ⟨(H h axT h9 Φ).1, (H h axT h9 Φ).2.1⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ n
  obtain ⟨t, hT⟩ := T3 hPQ axT h9 Φ
  have pi0 := half_pos Real.pi_pos
  refine ⟨fun {X x y} hX {r} hr => ⟨fun {M p q} hM => circle_eq axT h9 Φ hi t hT n hX hM hr, ?_⟩,
    fun hUV => line_any axT h9 Φ hi t hT n hUV, fun {C α} os hα {X x y} hX => ?_,
    fun {O Q R h ξ ζ ψ φ} h0 cO cQ hξ hψ nR hφ φ0 φ1 {k W} hk hW => ⟨?_, fun {X x y} hX => ?_⟩,
    fun {μ} m hf => ?_⟩
  · have k := circle_eq axT h9 Φ hi t hT n hX (coord_axis (N := N) axT Φ t (ncne axT n).1 hi).1 hr
    simp only [zero_div, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, sub_zero] at k
    rw [k, ← mul_pow]
    exact (sq_eq_sq₀ (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le (Real.cosh_pos _).le).symm
  · have nC : ¬ (G.planeG P0 Q0).Col A B C := by obtain ⟨_, -, a⟩ := os; exact a.1
    have k := line_angle axT h9 Φ hi t hT nC os hX
    rw [← hα] at k
    have a0 : 0 < α := by rw [hα]; exact mul_pos pi0 (Φ.ameas_pos axT h9 nC)
    exact ⟨k, fun h1 h2 h3 => k.trans (line_quad a0 h1 (div_nonneg h2 hi.le) (div_nonneg h3 hi.le))⟩
  · rw [hW, hk]; fun_prop
  · have c : HasCoord3 G P0 Q0 N' ((L.amFrame ax).len ax) A B N X.1 x y 0 :=
      ⟨X, hX, X.2, fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X.1), Or.inl ⟨rfl, rfl⟩⟩
    have e := cone_eq ax hup hn (L.amFrame ax) hi T3 hPQ n nN h0 cO cQ hξ hψ nR hφ φ0 φ1 c
    rw [hW, hk]
    exact e
  have hμ := area_unit axT h9 Φ hi t hT m hf
  refine ⟨fun {κ Q} hκ cQ => ⟨fun x a b => ⟨(ordin_val hi hκ a b).1, (ordin_val hi hκ a b).2.1⟩,
    fun {a b} hab h => quad_primitive cQ hab h, fun {s u V} h hV => quad_area axT h9 Φ hi t hT hμ hκ cQ h hV⟩,
    fun {r} hr {V} hV => ⟨?_, fun x h1 h2 => ?_, fun c => ?_⟩, fun {α} a0 a1 {V} hV => ⟨fun x h1 h2 => ?_, fun {A K X} n p hα => ?_⟩⟩
  · have S0 := (sinh_pos_of_pos (div_pos hr hi)).ne'
    have c1 : Continuous (fun x => Real.sinh (x / i) * Real.cosh (r / i) / (Real.cosh (x / i) * Real.sinh (r / i))) :=
      ((Real.continuous_sinh.comp (continuous_id.div_const i)).mul continuous_const).div
        ((Real.continuous_cosh.comp (continuous_id.div_const i)).mul continuous_const) (fun x => mul_ne_zero (Real.cosh_pos _).ne' S0)
    have c2 : Continuous (fun x => Real.sinh (x / i) / Real.sinh (r / i)) := by fun_prop
    rw [hV]
    exact continuous_const.mul ((continuous_const.mul (Real.continuous_arcsin.comp c1)).sub (Real.continuous_arcsin.comp c2))
  · rw [hV]
    exact slope_in_units (W := fun x => Real.cosh (r / i) * Real.arcsin (Real.sinh x * Real.cosh (r / i) / (Real.cosh x * Real.sinh (r / i))) -
      Real.arcsin (Real.sinh x / Real.sinh (r / i))) hi
        (circle_int (by rw [← neg_div]; exact div_lt_div_of_pos_right h1 hi) (div_lt_div_of_pos_right h2 hi))
  · have S0 := (sinh_pos_of_pos (div_pos hr hi)).ne'
    have e1 : Real.sinh (r / i) * Real.cosh (r / i) / (Real.cosh (r / i) * Real.sinh (r / i)) = 1 := by field_simp
    have e2 : V r - V (-r) = i ^ 2 * (Real.pi * Real.cosh (r / i) - Real.pi) := by
      rw [hV]; beta_reduce
      rw [neg_div, Real.sinh_neg, Real.cosh_neg, neg_mul, neg_div, neg_div, e1, div_self S0, Real.arcsin_neg, Real.arcsin_one]
      ring
    rw [disc_area axT h9 Φ hi t hμ hT hr c, e2, show Real.exp (r / i) - 2 + Real.exp (-(r / i)) = 2 * Real.cosh (r / i) - 2 by
      rw [Real.cosh_eq]; ring]
    constructor <;> intro e <;> rw [e] <;> ring
  · rw [hV]
    have k := slope_in_units (W := fun x => Real.arcsin (Real.sin α * Real.cosh x)) hi
      (line_int (Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)) (div_nonneg h1 hi.le) h2)
    rwa [← Real.cos_sq'] at k
  · have k := right_area axT h9 Φ t hT hμ n p
    rw [← hα] at k
    rw [k, hV]; beta_reduce
    rw [zero_div, Real.cosh_zero, mul_one, Real.arcsin_sin (by linarith) a1.le]
    ring

end LFrame

end Tarski
end Bolyai.Absolute
