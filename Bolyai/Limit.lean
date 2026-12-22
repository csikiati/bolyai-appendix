import Bolyai.Excess

/-!
# The limit i → ∞ (§32, the end)

"Demonstrari potest, omnis expressionis literam i continentis limitem, crescente i in infinitum,
exprimere quantitatem plane pro Σ."

* `bolyai_32_limits`: the limits of the expressions of §30–§32;
* `sigma_unit`: in Σ the rule for small plots fixes the unit of area;
* `sigma_equi`, `sigma_band`, `sigma_ring`, `flat_surf`, `flat_vol`: the figures of §32 in Σ;
* `LFrame.bolyai_32_sigma_values`: their values in Σ;
* `LFrame.HocSensu`: the value of an expression in i, as Bolyai prescribes to read it;
* `LFrame.bolyai_32_absolute`: in this sense the formulas of S hold, whether Σ or S is real.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The limits i → ∞ -/

section Limits

open Filter Topology

theorem lim_div (x : ℝ) : Tendsto (fun i : ℝ => x / i) atTop (𝓝 0) := tendsto_id.const_div_atTop x

/-- cosh (x/i) → 1. -/
theorem lim_cosh (x : ℝ) : Tendsto (fun i : ℝ => Real.cosh (x / i)) atTop (𝓝 1) := by
  have h := (Real.continuous_cosh.tendsto 0).comp (lim_div x)
  rwa [Real.cosh_zero] at h

/-- i sinh (x/i) → x. -/
theorem lim_sinh {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun i : ℝ => i * Real.sinh (x / i)) atTop (𝓝 x) := by
  have h : Tendsto (fun i : ℝ => x * Real.cosh (x / i)) atTop (𝓝 x) := by
    have := (lim_cosh x).const_mul x
    rwa [mul_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with i hi
  · have := mul_le_mul_of_nonneg_left (self_le_sinh (div_nonneg hx hi.le)) hi.le
    rwa [mul_div_cancel₀ _ hi.ne'] at this
  · have := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh (div_nonneg hx hi.le)) hi.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hi.ne'] at this

theorem exp_sub (y : ℝ) : Real.exp y - Real.exp (-y) = 2 * Real.sinh y := by rw [Real.sinh_eq]; ring

theorem exp_add' (y : ℝ) : Real.exp y + Real.exp (-y) = 2 * Real.cosh y := by rw [Real.cosh_eq]; ring

/-- i(e^{x/i} − e^{−x/i}) → 2x. -/
theorem lim_exp_sub {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i : ℝ => i * (Real.exp (x / i) - Real.exp (-(x / i)))) atTop (𝓝 (2 * x)) := by
  refine ((lim_sinh hx).const_mul 2).congr fun i => ?_
  rw [exp_sub]; ring

/-- e^{x/i} + e^{−x/i} → 2. -/
theorem lim_exp_add (x : ℝ) :
    Tendsto (fun i : ℝ => Real.exp (x / i) + Real.exp (-(x / i))) atTop (𝓝 2) := by
  have h := (lim_cosh x).const_mul 2
  rw [mul_one] at h
  exact h.congr fun i => (exp_add' _).symm

/-- sinh y = y + y³/6, up to the fourth order. -/
theorem sinh_cubic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : |Real.sinh y - y - y ^ 3 / 6| ≤ y ^ 4 := by
  have a := Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  have b := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  rw [abs_neg] at b
  rw [abs_of_nonneg h0] at a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a b
  norm_num at a b
  rw [Real.sinh_eq]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The ball**: ½πi³(e^{2x/i} − e^{−2x/i}) − 2πi²x → 4/3 πx³. -/
theorem lim_ball {x : ℝ} (hx : 0 < x) : Tendsto (fun i : ℝ => 1 / 2 * Real.pi * i ^ 3 *
    (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) - 2 * Real.pi * i ^ 2 * x) atTop
      (𝓝 (4 / 3 * Real.pi * x ^ 3)) := by
  have z := (lim_div (Real.pi * (2 * x) ^ 4)).const_add (4 / 3 * Real.pi * x ^ 3)
  have w := (lim_div (Real.pi * (2 * x) ^ 4)).const_sub (4 / 3 * Real.pi * x ^ 3)
  rw [add_zero] at z
  rw [sub_zero] at w
  have key : ∀ᶠ i : ℝ in atTop, |1 / 2 * Real.pi * i ^ 3 *
      (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) - 2 * Real.pi * i ^ 2 * x -
        4 / 3 * Real.pi * x ^ 3| ≤ Real.pi * (2 * x) ^ 4 / i := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * x)] with i hi h
    have y0 : 0 ≤ 2 * x / i := by positivity
    have s := sinh_cubic y0 ((div_le_one hi).2 h)
    have k : 0 ≤ Real.pi * i ^ 3 := by positivity
    have e : 1 / 2 * Real.pi * i ^ 3 * (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) -
        2 * Real.pi * i ^ 2 * x - 4 / 3 * Real.pi * x ^ 3 =
        Real.pi * i ^ 3 * (Real.sinh (2 * x / i) - 2 * x / i - (2 * x / i) ^ 3 / 6) := by
      rw [exp_sub]; field_simp; ring
    have e2 : Real.pi * (2 * x) ^ 4 / i = Real.pi * i ^ 3 * (2 * x / i) ^ 4 := by field_simp
    rw [e, e2, abs_mul, abs_of_nonneg k]
    exact mul_le_mul_of_nonneg_left s k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' w z ?_ ?_ <;>
    filter_upwards [key] with i hi <;> rw [abs_le] at hi <;> linarith [hi.1, hi.2]

/-- **"Limitem, crescente i in infinitum, exprimere quantitatem plane pro Σ"**: the expressions of §30–§32
and their limits.
1. ○x = πi(e^{x/i} − e^{−x/i}) → 2πx;
2. I of §31: (e^{a/i} − e^{−a/i}) : (e^{c/i} − e^{−c/i}) → a : c;
3. II of §31: ½(e^{a/i} + e^{−a/i}) → 1;
4. the first equation of III, e^{c/i} + e^{−c/i} = ½(e^{a/i} + e^{−a/i})(e^{b/i} + e^{−b/i}), "fit
   identica": both sides tend to 2, whatever a, b, c are;
5. the second equation, times i²: the difference of its sides tends to 4(c² − a² − b²);
6. §32 III: ½pi(e^{q/i} − e^{−q/i}) → pq, and the solid ⅛pi(e^{2q/i} − e^{−2q/i}) + ½pq → pq;
   with the coefficient ½ printed in 1832 the limit is 5/2 pq;
7. IV: ⊙x = πi²(e^{x/i} − 2 + e^{−x/i}) → πx²;
8. V: ri(1 − e^{−x/i}) → rx;
9. VII: the ball → 4/3 πx³, the surface of the tube → 2πpq, the tube → πpq². -/
theorem bolyai_32_limits {a b c p q r x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hq : 0 ≤ q)
    (hx : 0 < x) :
    Tendsto (fun i => Real.pi * i * (Real.exp (x / i) - Real.exp (-(x / i)))) atTop
      (𝓝 (2 * Real.pi * x)) ∧
    Tendsto (fun i => (Real.exp (a / i) - Real.exp (-(a / i))) / (Real.exp (c / i) - Real.exp (-(c / i))))
      atTop (𝓝 (a / c)) ∧
    Tendsto (fun i => 1 / 2 * (Real.exp (a / i) + Real.exp (-(a / i)))) atTop (𝓝 1) ∧
    (Tendsto (fun i => Real.exp (c / i) + Real.exp (-(c / i))) atTop (𝓝 2) ∧
      Tendsto (fun i => 1 / 2 * (Real.exp (a / i) + Real.exp (-(a / i))) *
        (Real.exp (b / i) + Real.exp (-(b / i)))) atTop (𝓝 2)) ∧
    Tendsto (fun i => i ^ 2 * ((Real.exp (c / i) - Real.exp (-(c / i))) ^ 2 -
      (1 / 4 * (Real.exp (a / i) + Real.exp (-(a / i))) ^ 2 * (Real.exp (b / i) - Real.exp (-(b / i))) ^ 2 +
        (Real.exp (a / i) - Real.exp (-(a / i))) ^ 2))) atTop (𝓝 (4 * (c ^ 2 - a ^ 2 - b ^ 2))) ∧
    (Tendsto (fun i => 1 / 2 * p * i * (Real.exp (q / i) - Real.exp (-(q / i)))) atTop (𝓝 (p * q)) ∧
      Tendsto (fun i => 1 / 8 * p * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) + 1 / 2 * p * q)
        atTop (𝓝 (p * q)) ∧
      Tendsto (fun i => 1 / 2 * p * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) + 1 / 2 * p * q)
        atTop (𝓝 (5 / 2 * (p * q)))) ∧
    Tendsto (fun i => Real.pi * i ^ 2 * (Real.exp (x / i) - 2 + Real.exp (-(x / i)))) atTop
      (𝓝 (Real.pi * x ^ 2)) ∧
    Tendsto (fun i => r * i * (1 - Real.exp (-(x / i)))) atTop (𝓝 (r * x)) ∧
    Tendsto (fun i => 1 / 2 * Real.pi * i ^ 3 * (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) -
      2 * Real.pi * i ^ 2 * x) atTop (𝓝 (4 / 3 * Real.pi * x ^ 3)) ∧
    Tendsto (fun i => 1 / 2 * Real.pi * i * p * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i)))) atTop
      (𝓝 (2 * Real.pi * p * q)) ∧
    Tendsto (fun i => 1 / 4 * Real.pi * i ^ 2 * p * (Real.exp (q / i) - Real.exp (-(q / i))) ^ 2) atTop
      (𝓝 (Real.pi * p * q ^ 2)) := by
  have go : ∀ {f g : ℝ → ℝ} {u v : ℝ}, Tendsto f atTop (𝓝 u) → (∀ᶠ i in atTop, f i = g i) → u = v →
      Tendsto g atTop (𝓝 v) := fun h e k => k ▸ h.congr' e
  have E : ∀ {y : ℝ}, 0 ≤ y → _ := fun {y} h => lim_exp_sub h
  have A := lim_exp_add
  have q2 : 0 ≤ 2 * q := by linarith
  refine ⟨?_, ?_, ?_, ⟨A c, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, lim_ball hx, ?_, ?_⟩
  · exact go ((E hx.le).const_mul Real.pi) (.of_forall fun i => by ring) (by ring)
  · refine go ((E ha).div (E hc.le) (by positivity)) ?_ (by field_simp)
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact mul_div_mul_left _ _ hi.ne'
  · exact go ((A a).const_mul (1 / 2)) (.of_forall fun i => rfl) (by norm_num)
  · exact go (((A a).const_mul (1 / 2)).mul (A b)) (.of_forall fun i => rfl) (by norm_num)
  · exact go (((E hc.le).pow 2).sub ((((A a).pow 2).mul ((E hb).pow 2)).const_mul (1 / 4) |>.add
      ((E ha).pow 2))) (.of_forall fun i => by ring) (by ring)
  · exact go ((E hq).const_mul (1 / 2 * p)) (.of_forall fun i => by ring) (by ring)
  · exact go (((E q2).const_mul (1 / 8 * p)).add_const (1 / 2 * p * q)) (.of_forall fun i => by ring) (by ring)
  · exact go (((E q2).const_mul (1 / 2 * p)).add_const (1 / 2 * p * q)) (.of_forall fun i => by ring) (by ring)
  · refine go (((E (y := x / 2) (by positivity)).pow 2).const_mul Real.pi) (.of_forall fun i => ?_) (by ring)
    have e1 : Real.exp (x / i) = Real.exp (x / 2 / i) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(x / i)) = Real.exp (-(x / 2 / i)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (x / 2 / i) * Real.exp (-(x / 2 / i)) = 1 := by rw [← Real.exp_add]; simp
    rw [e1, e2]; linear_combination (-2 * Real.pi * i ^ 2) * e3
  · have ex : Tendsto (fun i : ℝ => Real.exp (-(x / 2 / i))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp (lim_div (-(x / 2)))
      rw [Real.exp_zero] at h
      exact h.congr fun i => by simp only [Function.comp]; congr 1; ring
    refine go (((E (y := x / 2) (by positivity)).mul ex).const_mul r) (.of_forall fun i => ?_) (by ring)
    have e2 : Real.exp (-(x / i)) = Real.exp (-(x / 2 / i)) * Real.exp (-(x / 2 / i)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (x / 2 / i) * Real.exp (-(x / 2 / i)) = 1 := by rw [← Real.exp_add]; simp
    rw [e2]; linear_combination (r * i) * e3
  · exact go ((E q2).const_mul (1 / 2 * Real.pi * p)) (.of_forall fun i => by ring) (by ring)
  · exact go (((E hq).pow 2).const_mul (1 / 4 * Real.pi * p)) (.of_forall fun i => by ring) (by ring)

end Limits

/-! ### Positions, chords and quadrilaterals in Σ -/

section SigmaPos

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} (m : IsLen G l) (hS : ¬ G.SPar)
include ax h9 m

omit ax h9 in
theorem slen0 (A : P) : l A A = 0 := m.self A

omit h9 in
/-- A segment of any length can be laid off. -/
theorem slay {A B : P} (hAB : A ≠ B) {x : ℝ} (hx : 0 < x) : ∃ X, G.Out A X B ∧ l A X = x := by
  obtain ⟨F, k, hk, e⟩ := len_frame ax m
  obtain ⟨X, o, eX⟩ := ray_len ax F hAB (div_pos hx hk)
  exact ⟨X, o, by rw [e, eX]; field_simp⟩

omit h9 in
theorem scong {A B C D : P} : G.Cong A B C D ↔ l A B = l C D := by
  obtain ⟨F, k, hk, e⟩ := len_frame ax m
  rw [e, e, mul_right_inj' hk.ne', F.cong_iff_len_eq ax]

omit ax h9 in
theorem seq0 {A B : P} (h : l A B = 0) : A = B := by
  by_contra k
  linarith [m.pos k]


include hS in
/-- The chord between two positions at one distance r in Σ: 2r sin ½(ψ − φ). -/
theorem spol_chord {A U N X Y : P} {r φ ψ : ℝ} (hr : 0 ≤ r)
    (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ Real.pi) (pX : AtPol G (ang ax Φ) l A U N r φ X)
    (pY : AtPol G (ang ax Φ) l A U N r ψ Y) :
    l X Y = 2 * r * Real.sin ((ψ - φ) / 2) := by
  have pi0 := Real.pi_pos
  obtain ⟨eX, dX⟩ := pX
  obtain ⟨eY, dY⟩ := pY
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at eX eY
    rw [← seq0 m eX, ← seq0 m eY, slen0 m A, ← e]; simp
  have hX : X ≠ A := fun e => by rw [e, slen0 m A] at eX; linarith
  have hY : Y ≠ A := fun e => by rw [e, slen0 m A] at eY; linarith
  have reg : ∀ {Z : P} {χ : ℝ}, G.OS A U N Z → Real.pi / 2 * ang ax Φ U A Z = χ →
      ¬ G.Col A U Z ∧ 0 < χ ∧ χ < Real.pi := fun {Z χ} o e => by
    obtain ⟨_, -, k⟩ := o
    have a := Φ.ameas_pos ax h9 k.1
    have b := Φ.ameas_lt_two ax h9 k.1
    refine ⟨k.1, by rw [← e]; exact mul_pos (half_pos pi0) a, ?_⟩
    have := mul_lt_mul_of_pos_left b (half_pos pi0)
    rw [← e]; simp only [ang]; linarith
  have key : ∀ {θ : ℝ}, ¬ G.Col X A Y → Real.pi / 2 * ang ax Φ X A Y = θ →
      l X Y = 2 * r * Real.sin (θ / 2) := fun n e => by
    rw [chord_len ax h9 Φ m hS n eX eY, e]
  rcases dX.resolve_left hX with ⟨eφ, oX⟩ | ⟨eφ, -, -⟩ | ⟨oX, aX⟩
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    rcases dY.resolve_left hY with ⟨eψ, -⟩ | ⟨eψ, -, bY⟩ | ⟨oY, aY⟩
    · linarith
    · have b := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oX) (bs ax bY)
      rw [m.add b, m.comm ax X A, eX, eY, eφ, eψ, sub_zero, Real.sin_pi_div_two, mul_one]
      ring
    · obtain ⟨nY, -, -⟩ := reg oY aY
      have a := ang_out ax Φ (X := U) (Y := A) (Z := Y) (X' := X) (Z' := Y) nY oX (orefl ax hY)
      exact key (fun k => nY (c3 ax hX.symm (cll ax _ _) (by cp ax cX) (by cp ax k)))
        (by rw [← a, aY, eφ, sub_zero])
  · linarith
  · obtain ⟨nX, p1, p2⟩ := reg oX aX
    rcases dY.resolve_left hY with ⟨eψ, -⟩ | ⟨eψ, -, bY⟩ | ⟨oY, aY⟩
    · linarith
    · have s := Φ.ameas_supp ax h9 (A := U) (B := A) (C := X) (D := Y) nX (bs ax bY) hY
      refine key (fun k => nX (c3 ax hY.symm (cll ax _ _) (by cb ax bY) (by cp ax k))) ?_
      rw [eψ, ← aX]; simp only [ang] at *
      rw [show AFrame.ameas ax Φ X A Y = 2 - AFrame.ameas ax Φ U A X by linarith]; ring
    · obtain ⟨nY, -, -⟩ := reg oY aY
      obtain ⟨a, n, -⟩ := ang_between ax h9 Φ (O := A) (H := U) (N := X) (R := Y) nX nY
        (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oX) oY) (by
          have := mul_pos (half_pos pi0) (half_pos pi0)
          refine lt_of_mul_lt_mul_left (a := Real.pi / 2) ?_ (half_pos pi0).le
          rw [aX, aY]; exact h1)
      exact key (fun k => n (by cp ax k)) (by rw [← aX, ← aY, a]; ring)

include hS in
/-- The distance of a position from the axis in Σ: r sin φ. -/
theorem spol_dist {A U N X H : P} (hAU : A ≠ U) {r φ : ℝ}
    (pX : AtPol G (ang ax Φ) l A U N r φ X) (f : IsFoot G A U H X) :
    l H X = r * Real.sin φ := by
  obtain ⟨eX, dX⟩ := pX
  have on : G.Col A U X → l H X = 0 := fun k => by
    have e : H = X := foot_one ax f.1 k f.2 (fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X)
    rw [e, slen0 m]
  rcases dX with e | ⟨eφ, oX⟩ | ⟨eφ, -, bX⟩ | ⟨oX, aX⟩
  · rw [on (by rw [e]; exact cll ax _ _), ← eX, e, slen0 m]; simp
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    rw [on (by cp ax cX), eφ]; simp
  · rw [on (by cb ax bX), eφ]; simp
  · have nX : ¬ G.Col A U X := by obtain ⟨_, -, k⟩ := oX; exact k.1
    have hAX := (ncne ax nX).2.1
    by_cases h : H = A
    · have r1 := ang_right ax h9 Φ (X := U) (Y := A) (Z := X) (by rw [← h]; exact f.2 U (crr ax _ _))
        hAU.symm hAX.symm
      rw [h, eX, ← aX, r1, mul_one, Real.sin_pi_div_two, mul_one]
    · have n : ¬ G.Col A H X := fun k => nX (c3 ax (Ne.symm h) (cll ax _ _) (by have := f.1; cp ax this) k)
      have s := sin_len ax h9 Φ m hS n (f.2 A (cll ax _ _))
      have c1 := ang_comm ax Φ (X := X) (Y := A) (Z := H) (fun k => n (by cp ax k))
      rw [m.comm ax H X, s, eX, c1, ← aX]
      suffices e : Real.sin (Real.pi / 2 * ang ax Φ H A X) = Real.sin (Real.pi / 2 * ang ax Φ U A X) by
        rw [e]; ring
      rcases bet_or_out ax.h3 ax.h4 ax.h6 ax.h7 h hAU.symm (show G.Col H A U by have := f.1; cp ax this) with b | o
      · have s := Φ.ameas_supp ax h9 (A := U) (B := A) (C := X) (D := H) nX (bs ax b) h
        have c2 := ang_comm ax Φ (X := X) (Y := A) (Z := H) (fun k => n (by cp ax k))
        simp only [ang] at *
        rw [← c2, show AFrame.ameas ax Φ X A H = 2 - AFrame.ameas ax Φ U A X by linarith,
          show Real.pi / 2 * (2 - AFrame.ameas ax Φ U A X) =
            Real.pi - Real.pi / 2 * AFrame.ameas ax Φ U A X by ring, Real.sin_pi_sub]
      · rw [ang_out ax Φ (X := U) (Y := A) (Z := X) (X' := H) (Z' := X) nX o (orefl ax hAX.symm)]

/-- Two positions at one angle are on one ray. -/
theorem spol_ray {A U N X X' : P} (hAU : A ≠ U) {r r' φ : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (pX : AtPol G (ang ax Φ) l A U N r φ X) (pX' : AtPol G (ang ax Φ) l A U N r' φ X') :
    l X X' = r' - r := by
  have pi0 := Real.pi_pos
  obtain ⟨eX, dX⟩ := pX
  obtain ⟨eY, dY⟩ := pX'
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at eX
    rw [← seq0 m eX, eY, ← e, sub_zero]
  have hX : X ≠ A := fun e => by rw [e, slen0 m A] at eX; linarith
  have hY : X' ≠ A := fun e => by rw [e, slen0 m A] at eY; linarith
  have reg : ∀ {Z : P} {χ : ℝ}, G.OS A U N Z → Real.pi / 2 * ang ax Φ U A Z = χ →
      ¬ G.Col A U Z ∧ 0 < χ ∧ χ < Real.pi := fun {Z χ} o e => by
    obtain ⟨_, -, k⟩ := o
    have a := Φ.ameas_pos ax h9 k.1
    have b := Φ.ameas_lt_two ax h9 k.1
    refine ⟨k.1, by rw [← e]; exact mul_pos (half_pos pi0) a, ?_⟩
    have := mul_lt_mul_of_pos_left b (half_pos pi0)
    rw [← e]; simp only [ang]; linarith
  have o : G.Out A X X' := by
    rcases dX.resolve_left hX with ⟨eφ, oX⟩ | ⟨eφ, -, bX⟩ | ⟨oX, aX⟩
    · rcases dY.resolve_left hY with ⟨-, oY⟩ | ⟨e, -, -⟩ | ⟨oY, aY⟩
      · exact out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX (out_symm oY)
      · linarith
      · linarith [(reg oY aY).2.1]
    · rcases dY.resolve_left hY with ⟨e, -⟩ | ⟨-, -, bY⟩ | ⟨oY, aY⟩
      · linarith
      · exact out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hX hY hAU.symm bX bY
      · linarith [(reg oY aY).2.2]
    · obtain ⟨nX, p1, p2⟩ := reg oX aX
      rcases dY.resolve_left hY with ⟨e, -⟩ | ⟨e, -, -⟩ | ⟨oY, aY⟩
      · linarith
      · linarith
      · obtain ⟨nY, -, -⟩ := reg oY aY
        have k : G.CongA U A X U A X' := (Φ.conga_iff_ameas_eq ax h9 nX nY).2
          (mul_left_cancel₀ (half_pos pi0).ne' (aX.trans aY.symm))
        exact conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oX) oY)
  rcases o.2.2 with b | b
  · have := m.add b; linarith
  · have := m.add b
    linarith [m.nonneg X' X]

/-- There is a point at every position. -/
theorem spol_exists {A U N : P} (n : ¬ G.Col A U N) {r φ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ φ)
    (h1 : φ ≤ Real.pi) : ∃ X, AtPol G (ang ax Φ) l A U N r φ X := by
  have pi0 := Real.pi_pos
  have hAU := (ncne ax n).1
  rcases eq_or_lt_of_le hr with e | hr
  · exact ⟨A, by rw [slen0 m, e], Or.inl rfl⟩
  have lay : ∀ {Z : P}, A ≠ Z → ∃ X, G.Out A X Z ∧ l A X = r := fun h => by
    exact slay ax m h hr
  rcases eq_or_lt_of_le h0 with e | h0
  · obtain ⟨X, o, l⟩ := lay hAU
    exact ⟨X, l, Or.inr (Or.inl ⟨e.symm, o⟩)⟩
  rcases eq_or_lt_of_le h1 with e | h1
  · obtain ⟨U', b, hU'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 U A
    obtain ⟨X, o, l⟩ := lay hU'
    exact ⟨X, l, Or.inr (Or.inr (Or.inl ⟨e, o.1, bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) (bs ax b)⟩))⟩
  · obtain ⟨Z, nZ, eZ⟩ := Φ.ameas_surj ax h9 (x := φ / (Real.pi / 2)) (by positivity)
      (by rw [div_lt_iff₀ (half_pos pi0)]; linarith)
    obtain ⟨Y, k, oY⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ hAU.symm (Pp := N) n
    have nY : ¬ G.Col A U Y := by obtain ⟨_, k, -⟩ := oY; exact k.1
    obtain ⟨X, o, lX⟩ := lay (ncne ax nY).2.1
    have e1 := Φ.ameas_conga ax nZ k
    have e2 := ang_out ax Φ (X := U) (Y := A) (Z := Y) (X' := U) (Z' := X) nY (orefl ax hAU.symm) o
    refine ⟨X, lX, Or.inr (Or.inr (Or.inr ⟨os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oY) (cll ax _ _) (out_symm o), ?_⟩))⟩
    rw [← e2]; simp only [ang]
    rw [← e1, eZ]; field_simp

/-- Two positions over one point are on one perpendicular. -/
theorem stube_up {A B N X X' : P} (hAB : A ≠ B) {r r' s : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (pX : AtTube G l A B N r s X) (pX' : AtTube G l A B N r' s X') : l X X' = r' - r := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨H', cH', p'⟩ := foot_ex ax X' A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH, p⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pX' ⟨cH', p'⟩
  have eH : H = H' := by
    rcases o with k | k
    · rw [k, slen0 m] at e1
      rw [← e1] at e1'
      rw [k]; exact seq0 m e1'
    · rcases o' with k' | k'
      · rw [k', slen0 m] at e1'
        rw [← e1'] at e1
        rw [k']; exact (seq0 m e1).symm
      · exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm k')) ((scong ax m).2 (e1.trans e1'.symm))
  rw [← eH] at e2' d' p'
  have hX' : X' ≠ H := fun k => by rw [k, slen0 m] at e2'; linarith
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at e2
    rw [← seq0 m e2, e2', ← e, sub_zero]
  have hX : X ≠ H := fun k => by rw [k, slen0 m] at e2; linarith
  have os := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d.resolve_left hX)) (d'.resolve_left hX')
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ W ≠ H := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k.symm)⟩
    · exact ⟨A, cll ax _ _, h⟩
  -- the point at r on hx' is x
  obtain ⟨Y, oY, eY⟩ := slay ax m (A := H) (B := X') hX'.symm hr
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have pY : G.Per W H Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p' W cW)) hX' (by cp ax cY))
  have e : X = Y := perp_unique ax h9 (p W cW) pY ((scong ax m).2 (e2.trans eY.symm))
    (os_sameline ax hAB hW cW cH (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os cH (out_symm oY)))
  rw [← e] at oY
  rcases oY.2.2 with b | b
  · have := m.add b; linarith
  · have := m.add b
    linarith [m.nonneg X' X]

omit h9 in
/-- There is a point at every position on the tube. -/
theorem stube_exists {A B N : P} (n : ¬ G.Col A B N) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ X, AtTube G l A B N r s X := by
  have hAB := (ncne ax n).1
  obtain ⟨H, oH, lH⟩ : ∃ H, G.OnRay A B H ∧ l A H = s := by
    rcases eq_or_lt_of_le hs with e | hs
    · exact ⟨A, Or.inl rfl, by rw [slen0 m, e]⟩
    · obtain ⟨H, o, e⟩ := slay ax m hAB hs
      exact ⟨H, Or.inr o, e⟩
  have cH : G.Col A B H := by
    rcases oH with k | k
    · rw [k]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k; cp ax this
  rcases eq_or_lt_of_le hr with e | hr
  · exact ⟨H, H, oH, lH, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W H,
      by rw [slen0 m, e], Or.inl rfl⟩
  obtain ⟨W, cW, hW⟩ : ∃ W, G.Col A B W ∧ H ≠ W := by
    by_cases h : A = H
    · exact ⟨B, crr ax _ _, fun k => hAB (h.trans k)⟩
    · exact ⟨A, cll ax _ _, Ne.symm h⟩
  have n' : ¬ G.Col H W N := fun k => n (c3 ax hW (c3 ax hAB cH cW (cll ax _ _))
    (c3 ax hAB cH cW (crr ax _ _)) k)
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n'
  have hQ : Q ≠ H := fun e => by
    obtain ⟨_, -, t⟩ := oQ; exact t.1 (by rw [e]; exact cll ax _ _)
  obtain ⟨X, oX, eX⟩ := slay ax m (A := H) (B := Q) hQ.symm hr
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have pX : G.Per W H X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ) hQ (by cp ax cX))
  exact ⟨X, H, oH, lH, foot_all ax hAB cH cW hW.symm pX, eX,
    Or.inr (os_sameline ax hW hAB (c3 ax hAB cH cW (cll ax _ _)) (c3 ax hAB cH cW (crr ax _ _))
      (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ (cll ax _ _) (out_symm oX)))⟩

/-- The figure exists for every base and every height. -/
theorem slamb_exists {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ A O W B, Lamb G A O W B ∧ l O W = b ∧ l O A = q := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have hOE : Φ.O ≠ Φ.E0 := fun e => Φ.nE (by rw [e]; exact cll ax _ _)
  obtain ⟨W, oW, eW⟩ := slay ax m hOE hb
  set O := Φ.O
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oW.1.symm
  obtain ⟨A0, pA0, oA0⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have nA0 : ¬ G.Col O W A0 := by obtain ⟨_, -, u⟩ := oA0; exact u.1
  have hOA0 := (ncne ax nA0).2.1
  obtain ⟨A, oA, eA⟩ := slay ax m hOA0 hq
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have pA : G.Per A O W := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA0) hOA0.symm (by cp ax cA)
  have hAO := oA.1
  have nA : ¬ G.Col O W A := fun k => nA0 (c3 ax hAO.symm (cll ax _ _) (by cp ax k) cA)
  -- the perpendicular at w and the foot of a on it
  obtain ⟨W1, pW1, oW1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nA (by cp ax k) : ¬ G.Col W O A)
  have nW1 : ¬ G.Col W O W1 := by obtain ⟨_, -, u⟩ := oW1; exact u.1
  have hWW1 := (ncne ax nW1).2.1
  have hOW := oW.1.symm
  have pOW : ∀ U, G.Col O W U → G.Per U O A := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) oW.1 k
  have pWO : ∀ U, G.Col O W U → G.Per U W W1 := fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW1 hOW (by cp ax k)
  have dis := perps_disjoint ax (cll ax O W) (crr ax O W) hOW hAO hWW1.symm pOW pWO
  have nAW : ¬ G.Col W W1 A := fun k => dis A (cll ax _ _) (by cp ax k)
  obtain ⟨B, cB, pB⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nAW
  have hBW : B ≠ W := fun e => by
    have q2 : G.Per O W A := by
      have q3 := pB W1 (crr ax _ _)
      rw [e] at q3
      have := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q3) (pWO O (cll ax _ _)) hWW1
      exact absurd this (fun k => nA (by cp ax k))
    exact hOW (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2))
  have hBA : B ≠ A := fun e => nAW (by rw [← e]; exact cB)
  have pOWB : G.Per O W B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pWO O (cll ax _ _)))
    hWW1.symm cB)
  -- ab and ow are perpendicular to the same line
  have d2 := perps_disjoint ax (U := W) (V := W1) (f := B) (g := W) (p := A) (q := O) cB (cll ax _ _)
    hBW hBA.symm hOW pB (fun U k => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by
      by_cases e : U = W
      · rw [e]; exact per_trivial ax.h1 ax.h2 ax.h3 ax.h4 _ _
      · exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pWO O (cll ax _ _))) hWW1.symm k)))
  have os : G.OS O W A B := os_of_disjoint ax h9 (fun U k1 k2 => d2 U k2 k1) nA
    (fun k => d2 B (crr ax _ _) k)
  exact ⟨A, O, W, B, ⟨pA, pOWB, pB W (cll ax _ _), os⟩, eW, eA⟩

include hS in
/-- In Σ a figure with three right angles is a rectangle. -/
theorem slamb {A O W B : P} (h : Lamb G A O W B) : l W B = l O A ∧ l A B = l O W := by
  obtain ⟨n1, n2, hBA⟩ := h.ne ax
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨-, n3, -, sW, -⟩ := right_quad ax h9 Φ h.pO h.pW h.os
  have n4 : ¬ G.Col W O A := fun k => n1 (by cp ax k)
  have n5 : ¬ G.Col W B A := fun k => n3 (by cp ax k)
  have pO := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pO
  have c1 := ang_comm ax Φ (X := A) (Y := W) (Z := O) (fun k => n4 (by cp ax k))
  have a1 := sin_len ax h9 Φ m hS n4 pO
  have a2 := cos_len ax h9 Φ m hS n4 pO
  have b1 := sin_len ax h9 Φ m hS n5 h.pB
  have b2 := cos_len ax h9 Φ m hS n5 h.pB
  have e : Real.pi / 2 * ang ax Φ A W B = Real.pi / 2 - Real.pi / 2 * ang ax Φ A W O := by
    rw [c1, show ang ax Φ A W B = 1 - ang ax Φ O W A by linarith [sW]]; ring
  rw [e, Real.sin_pi_div_two_sub] at b1
  rw [e, Real.cos_pi_div_two_sub] at b2
  exact ⟨by rw [b2, m.comm ax O A, a1], by rw [b1, m.comm ax O W, a2]⟩

include hS in
/-- The chord along the tube in Σ is the step itself. -/
theorem stube_along {A B N X Y : P} (hAB : A ≠ B) {r s s' : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s)
    (hs : s < s') (pX : AtTube G l A B N r s X) (pY : AtTube G l A B N r s' Y) : l X Y = s' - s := by
  obtain ⟨H, cH, p⟩ := foot_ex ax X A B
  obtain ⟨K, cK, q⟩ := foot_ex ax Y A B
  obtain ⟨o, e1, e2, d⟩ := tube_foot ax pX ⟨cH, p⟩
  obtain ⟨o', e1', e2', d'⟩ := tube_foot ax pY ⟨cK, q⟩
  have hK : K ≠ A := fun k => by rw [k, slen0 m] at e1'; linarith
  have b : G.Bet A H K := by
    rcases o with k | k
    · rw [k]; exact betl ax _ _
    · have ok := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (out_symm (o'.resolve_left hK))
      rcases ok.2.2 with b | b
      · exact b
      · have := m.add b
        linarith [m.nonneg K H]
  have lHK : l H K = s' - s := by have := m.add b; linarith
  have hHK : H ≠ K := fun k => by rw [k, slen0 m] at lHK; linarith
  rcases eq_or_lt_of_le hr with e | hr
  · rw [← e] at e2 e2'
    rw [← seq0 m e2, ← seq0 m e2', lHK]
  have hX : X ≠ H := fun k => by rw [k, slen0 m] at e2; linarith
  have hY : Y ≠ K := fun k => by rw [k, slen0 m] at e2'; linarith
  have os := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (d'.resolve_left hY)) (d.resolve_left hX)
  have q : Quad G X H K Y := ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p K cK), q H cH, (scong ax m).2 (e2.trans e2'.symm),
    os_symm (os_sameline ax hAB hHK cH cK os)⟩
  rw [← lHK]; exact (scong ax m).1 (rect ax h9 hS q).1

end SigmaPos

/-! ### The quantities of §32 in Σ -/

section SigmaValues

theorem abs_sin_le {d : ℝ} (hd : 0 ≤ d) : |Real.sin d| ≤ d := by
  have h1 := sin_le_self hd
  rw [abs_le]; refine ⟨?_, h1⟩
  have := neg_le_sin_half (d := 2 * d) (by linarith)
  rw [show 2 * d / 2 = d by ring] at this; linarith

theorem sin_mul_le {φ d : ℝ} (hd : 0 ≤ d) : |Real.sin φ * Real.sin d| ≤ d := by
  have h := abs_sin_le hd
  rw [abs_mul]
  have := mul_le_mul (Real.abs_sin_le_one φ) h (abs_nonneg _) zero_le_one
  linarith

/-- A step of the sine: |sin(φ + d) sin d − sin d sin φ| ≤ d². -/
theorem sin_step {φ d : ℝ} (hd : 0 ≤ d) :
    |Real.sin (φ + d) * Real.sin d - Real.sin d * Real.sin φ| ≤ d * d := by
  have h := abs_sin_le hd
  have h2 := abs_sin_le (show 0 ≤ d / 2 by linarith)
  have e : Real.sin (φ + d) - Real.sin φ = 2 * (Real.cos (φ + d / 2) * Real.sin (d / 2)) := by
    have a := Real.sin_add (φ + d / 2) (d / 2)
    have b := Real.sin_sub (φ + d / 2) (d / 2)
    rw [show φ + d / 2 + d / 2 = φ + d by ring] at a
    rw [show φ + d / 2 - d / 2 = φ by ring] at b
    rw [a, b]; ring
  have g : |Real.sin (φ + d) - Real.sin φ| ≤ d := by
    rw [e, abs_mul, abs_two, abs_mul]
    have := mul_le_mul (Real.abs_cos_le_one (φ + d / 2)) h2 (abs_nonneg _) zero_le_one
    linarith
  rw [show Real.sin (φ + d) * Real.sin d - Real.sin d * Real.sin φ =
    (Real.sin (φ + d) - Real.sin φ) * Real.sin d by ring, abs_mul]
  exact mul_le_mul g h (abs_nonneg _) hd

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} (m : IsLen G l) (hS : ¬ G.SPar)
include ax h9 m

/-- In Σ a length lays down two legs of a right triangle. -/
theorem legs_ex {s : ℝ} (hs : 0 < s) : ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ l A C = s ∧ l B C = s := by
  have _ := h9
  obtain ⟨F, k, hk, e⟩ := len_frame ax m
  obtain ⟨A, C, B, n, p, e1, e2⟩ := right_ab ax F (div_pos hs hk) (div_pos hs hk)
  exact ⟨A, B, C, n, p, by rw [e, e2]; field_simp, by rw [m.comm ax, e, e1]; field_simp⟩

include hS

/-- **The surveyor's rule fixes the unit of area in Σ**: if small right triangles have nearly the area
½ab, every right triangle has the area ½ab. -/
theorem sigma_unit {μ : P → P → P → ℝ} (hμ : IsArea G μ) (hf : FlatSmall G μ l) {A C B : P}
    (n : ¬ G.Col A C B) (p : G.Per A C B) : μ A C B = l B C * l A C / 2 := by
  obtain ⟨ν, hν, r⟩ := sigma_area ax h9 hS m
  obtain ⟨k, hk, e⟩ := sigma_factor ax h9 hS hν hμ
  suffices h : k = 1 by rw [e, h, one_mul, r n p]
  refine eq_of_near one_pos fun ε hε _ => ?_
  obtain ⟨δ, d0, H⟩ := hf ε hε
  obtain ⟨A, B, C, n, p, e1, e2⟩ := legs_ex ax h9 m (half_pos d0)
  have h := H n p (by rw [e2]; linarith) (by rw [e1]; linarith)
  have q : 0 < l B C * l A C / 2 := by rw [e1, e2]; positivity
  rw [e, r n p, show k * (l B C * l A C / 2) - l B C * l A C / 2 = (k - 1) * (l B C * l A C / 2) by ring,
    abs_mul, abs_of_pos q] at h
  have := le_of_mul_le_mul_right h q
  linarith

/-- **"Area in III = pq"**: under the line at the distance q over the base p, in Σ. -/
theorem sigma_equi {μ : P → P → P → ℝ} (hμ : IsArea G μ) (hf : FlatSmall G μ l) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (s : ℝ) : EquiArea G μ l p q s ↔ s = p * q := by
  have piece : ∀ {A O W B : P}, Lamb G A O W B → μ A O W + μ A W B = l O W * l O A := fun {A O W B} h => by
    obtain ⟨n1, n2, hBA⟩ := h.ne ax
    obtain ⟨-, n3, -, -, -⟩ := right_quad ax h9 (aframe_exists ax).some h.pO h.pW h.os
    obtain ⟨e1, e2⟩ := slamb ax h9 m hS h
    rw [sigma_unit ax h9 m hS hμ hf n1 h.pO, mflip ax hμ,
      sigma_unit ax h9 m hS hμ hf (fun k => n3 (by cp ax k)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pB), e1, e2,
      m.comm ax W O, m.comm ax A O]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨A, O, W, B, L, e1, e2⟩ := slamb_exists ax h9 m hp hq
    have one : ∀ x : ℝ, ∑ _k ∈ Finset.range 1, x = x := fun x => by simp
    have k1 := h1 _ ⟨1, fun _ => A, fun _ => O, fun _ => W, fun _ => B, fun _ _ => ⟨L, e2⟩,
      by rw [one, e1], rfl⟩
    have k2 := h2 _ ⟨1, fun _ => A, fun _ => O, fun _ => W, fun _ => B,
      fun _ _ => ⟨L, by rw [(slamb ax h9 m hS L).1, e2]⟩, by rw [one, e1], rfl⟩
    rw [one, piece L, e1, e2] at k1 k2
    exact _root_.le_antisymm k2 k1
  · intro e
    rw [e]
    constructor
    · rintro a ⟨n, A, O, W, B, h, sp, rfl⟩
      rw [Finset.sum_congr rfl fun k hk => by rw [piece (h k hk).1, (h k hk).2], ← Finset.sum_mul, sp]
    · rintro a ⟨n, A, O, W, B, h, sp, rfl⟩
      rw [Finset.sum_congr rfl fun k hk => by
        rw [piece (h k hk).1, ← (slamb ax h9 m hS (h k hk).1).1, (h k hk).2], ← Finset.sum_mul, sp]

/-- The bands of the sphere of radius x in Σ. -/
theorem sigma_band {o : P → P → ℝ} (ho : ∀ X Y, o X Y = 2 * Real.pi * l X Y) {A U N : P} (hAU : A ≠ U)
    {x : ℝ} (hx : 0 ≤ x) : IsBand G A U l o (fun φ X => AtPol G (ang ax Φ) l A U N x φ X) Real.pi
      (fun s t => 2 * Real.pi * x ^ 2 * (Real.cos s - Real.cos t)) := by
  refine ⟨fun _ _ _ _ => by ring, fun ε hε => ?_⟩
  refine ⟨ε / (2 * Real.pi * x ^ 2 + 1), by positivity, fun {s u} h0 h1 h2 h3 {X Y H} pX pY f => ?_⟩
  rw [spol_chord ax h9 Φ m hS hx h0 h1 h2 pX pY, ho, spol_dist ax h9 Φ m hS hAU pX f]
  obtain ⟨d, hd⟩ : ∃ d, d = (u - s) / 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have eu : u = s + 2 * d := by rw [hd]; ring
  rw [← hd, eu, cos_diff]
  have b := sin_step (φ := s) d0
  rw [show 2 * Real.pi * x ^ 2 * (2 * (Real.sin (s + d) * Real.sin d)) -
      2 * x * Real.sin d * (2 * Real.pi * (x * Real.sin s)) =
      4 * Real.pi * x ^ 2 * (Real.sin (s + d) * Real.sin d - Real.sin d * Real.sin s) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ 4 * Real.pi * x ^ 2 by positivity)
  rw [lt_div_iff₀ (by positivity)] at h3
  have h4 : 2 * d * (2 * Real.pi * x ^ 2 + 1) ≤ ε := by rw [eu] at h3; linarith
  have k2 := mul_le_mul_of_nonneg_right h4 d0
  rw [show s + 2 * d - s = 2 * d by ring]
  linarith [mul_nonneg d0 d0, mul_nonneg hε.le d0]

/-- The rings of the ball of radius x in Σ. -/
theorem sigma_ring {o : P → P → ℝ} (ho : ∀ X Y, o X Y = 2 * Real.pi * l X Y) {A U N : P} (hAU : A ≠ U)
    {x : ℝ} (hx : 0 ≤ x) : IsRing G A U l o (fun r φ X => AtPol G (ang ax Φ) l A U N r φ X) x Real.pi
      (fun r r' s t => 2 * Real.pi / 3 * (Real.cos s - Real.cos t) * (r' ^ 3 - r ^ 3)) := by
  have pi0 := Real.pi_pos
  refine ⟨fun _ _ _ _ _ _ _ => by ring, fun _ _ _ _ _ _ _ => by ring, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.pi * (x + x ^ 2 + 1) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity,
    fun {r r' s u} g0 g1 g2 g3 h0 h1 h2 h3 {X X' Y H} pX pX' pY f => ?_⟩
  have g4 := lt_min_iff.1 g3
  have h4 := lt_min_iff.1 h3
  rw [spol_chord ax h9 Φ m hS g0 h0 h1 h2 pX pY, ho, spol_dist ax h9 Φ m hS hAU pX f,
    spol_ray ax h9 Φ m hAU g0 g1 pX pX']
  obtain ⟨d, hd⟩ : ∃ d, d = (u - s) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = r' - r := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have hp : 0 < h := by rw [hh]; linarith
  have eu : u = s + 2 * d := by rw [hd]; ring
  have er : r' = r + h := by rw [hh]; ring
  have a1 : h * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).1 (by rw [hh]; exact g4.2.le)
  have a2 : 2 * d * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).1 (by rw [hd]; linarith [h4.2])
  have h1' : h ≤ 1 := by rw [hh]; exact g4.1.le
  have rx : r ≤ x := by linarith
  rw [← hd, eu, er, cos_diff]
  have b := sin_step (φ := s) d0
  have c := sin_mul_le (φ := s + d) d0
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sin (s + d) * Real.sin d := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sin d * Real.sin s := ⟨_, rfl⟩
  rw [← hv] at c
  rw [← hv, ← hw] at b
  rw [← hv]
  have e : 2 * Real.pi / 3 * (2 * v) * ((r + h) ^ 3 - r ^ 3) -
      (r + h - r) * (2 * r * Real.sin d) * (2 * Real.pi * (r * Real.sin s)) =
      4 * Real.pi * r ^ 2 * h * (v - w) + 4 * Real.pi * (r * h ^ 2 + h ^ 3 / 3) * v := by rw [hw]; ring
  rw [e]
  have r2 : r ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ g0 rx 2
  have t1 : |4 * Real.pi * r ^ 2 * h * (v - w)| ≤ 4 * Real.pi * r ^ 2 * h * (d * d) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  have t2 : |4 * Real.pi * (r * h ^ 2 + h ^ 3 / 3) * v| ≤ 4 * Real.pi * (r * h ^ 2 + h ^ 3 / 3) * d := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have t3 : 4 * Real.pi * r ^ 2 * h * (d * d) ≤ 2 * M * d * (h * d) := by
    have : 4 * Real.pi * r ^ 2 ≤ 2 * M := by
      rw [hM]; linarith [mul_le_mul_of_nonneg_left r2 pi0.le, mul_nonneg pi0.le hx]
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ h * (d * d) by positivity)
    linarith
  have t4 : 4 * Real.pi * (r * h ^ 2 + h ^ 3 / 3) * d ≤ 2 * M * h * (h * d) := by
    have q : 4 * Real.pi * (r + h / 3) ≤ 2 * M := by
      rw [hM]; linarith [mul_le_mul_of_nonneg_left rx pi0.le, mul_le_mul_of_nonneg_left h1' pi0.le,
        mul_nonneg pi0.le (sq_nonneg x)]
    have := mul_le_mul_of_nonneg_right q (show 0 ≤ h * (h * d) by positivity)
    linarith
  have t5 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ h * d by positivity)
  have t6 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ h * d by positivity)
  refine _root_.le_trans (abs_add_le _ _) ?_
  rw [show ε * ((r + h - r) * (s + 2 * d - s)) = 2 * (ε * (h * d)) by ring]
  have : 0 ≤ ε * (h * d) := by positivity
  linarith

/-- The bands of the tube in Σ. -/
theorem sigma_tube_band {o : P → P → ℝ} (ho : ∀ X Y, o X Y = 2 * Real.pi * l X Y) {A B N : P} (hAB : A ≠ B)
    {q p : ℝ} (hq : 0 ≤ q) : IsBand G A B l o (fun s X => AtTube G l A B N q s X) p
      (fun s t => 2 * Real.pi * q * (t - s)) := by
  refine ⟨fun _ _ _ _ => by ring, fun ε hε => ⟨1, one_pos, fun {s u} h0 h1 _ _ {X Y H} pX pY f => ?_⟩⟩
  obtain ⟨-, -, eH, -⟩ := tube_foot ax pX f
  rw [stube_along ax h9 m hS hAB hq h0 h1 pX pY, ho, eH,
    show 2 * Real.pi * q * (u - s) - (u - s) * (2 * Real.pi * q) = 0 by ring, abs_zero]
  exact mul_nonneg hε.le (by linarith)

/-- The rings of the tube in Σ. -/
theorem sigma_tube_ring {o : P → P → ℝ} (ho : ∀ X Y, o X Y = 2 * Real.pi * l X Y) {A B N : P} (hAB : A ≠ B)
    {q p : ℝ} : IsRing G A B l o (fun r s X => AtTube G l A B N r s X) q p
      (fun r r' s t => Real.pi * (t - s) * (r' ^ 2 - r ^ 2)) := by
  have pi0 := Real.pi_pos
  refine ⟨fun _ _ _ _ _ _ _ => by ring, fun _ _ _ _ _ _ _ => by ring, fun ε hε => ?_⟩
  refine ⟨ε / Real.pi, by positivity, fun {r r' s u} g0 g1 _ g3 h0 h1 _ _ {X X' Y H} pX pX' pY f => ?_⟩
  obtain ⟨-, -, eH, -⟩ := tube_foot ax pX f
  rw [stube_along ax h9 m hS hAB g0 h0 h1 pX pY, stube_up ax h9 m hAB g0 g1 pX pX', ho, eH,
    show Real.pi * (u - s) * (r' ^ 2 - r ^ 2) - (r' - r) * (u - s) * (2 * Real.pi * r) =
      Real.pi * (r' - r) * ((r' - r) * (u - s)) by ring]
  have a : 0 < r' - r := by linarith
  rw [abs_of_nonneg (by positivity)]
  rw [lt_div_iff₀ pi0] at g3
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SigmaValues

/-! ### Over a plane in Σ, and both hypotheses at once -/

section SigmaSpace

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (F : G.Frame) (hS : ¬ G.SPar)
include ax hup hn hS

/-- In Σ the points at one height over a and c are as far apart as a and c. -/
theorem stands_flat {P0 Q0 Z A C W0 A' C' : P} {x : ℝ} (hPQ : P0 ≠ Q0)
    (hA : G.Cong A P0 A Q0) (hC : G.Cong C P0 C Q0) (hW : G.Cong W0 P0 W0 Q0) (nW : ¬ G.Col A C W0)
    (hx : 0 ≤ x) (oA : Stands G P0 Q0 Z (F.len ax) x A A') (oC : Stands G P0 Q0 Z (F.len ax) x C C') :
    F.len ax A' C' = F.len ax A C := by
  rcases eq_or_lt_of_le hx with e | hx
  · rw [← (F.len_eq_zero_iff ax).1 (oA.len.trans e.symm), ← (F.len_eq_zero_iff ax).1 (oC.len.trans e.symm)]
  · obtain ⟨p1, p2, e, os⟩ := over_sacc ax hup hn hPQ hA hC hW nW hx oA oC
    have hAC := (ncne ax nW).1
    obtain ⟨_, -, t2⟩ := id os
    obtain ⟨R, S, hRS, a1, c1, a2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A C A'
    have c2 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hAC a1 c1 a2 os
    obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS
      (show ¬ (G.planeG R S).Col ⟨A, a1⟩ ⟨C, c1⟩ ⟨A', a2⟩ from t2.1)
    have q : Quad (G.planeG R S) ⟨A', a2⟩ ⟨A, a1⟩ ⟨C, c1⟩ ⟨C', c2⟩ :=
      ⟨per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A', a2⟩) (b := ⟨A, a1⟩) (c := ⟨C, c1⟩) p1,
        per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := ⟨A, a1⟩) (b := ⟨C, c1⟩) (c := ⟨C', c2⟩) p2, e,
        os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (u := ⟨A, a1⟩) (v := ⟨C, c1⟩) (x := ⟨A', a2⟩) (y := ⟨C', c2⟩) hAC (os_symm os)⟩
    exact F.len_cong ax (rect axT h9 (fun h => hS (LFrame.S_of_plane ax hup hRS h)) q).1

variable {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
  {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
  (m : IsArea (G.planeG P0 Q0) μ) (hf : FlatSmall (G.planeG P0 Q0) μ (fun X Y => F.len ax X.1 Y.1))
include hPQ axT h9 m hf

/-- Over a small right triangle: from nearly ½ · b′c′ · a′c′ · w to the factor w. -/
theorem flat_factor {k u w ε : ℝ} (hu : 0 ≤ u)
    (H : ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : {X : P // G.Cong X P0 X Q0}} {Z A' B' C' : P},
      ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B →
      F.len ax B.1 C.1 < δ → F.len ax A.1 C.1 < δ →
      Stands G P0 Q0 Z (F.len ax) u A.1 A' → Stands G P0 Q0 Z (F.len ax) u B.1 B' →
      Stands G P0 Q0 Z (F.len ax) u C.1 C' →
        |k * μ A C B - F.len ax B' C' * F.len ax A' C' / 2 * w| ≤
          ε * (F.len ax B' C' * F.len ax A' C' / 2 * w)) : |k - w| ≤ ε * w := by
  obtain ⟨δ, d0, H⟩ := H
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (LFrame.S_of_plane ax hup hPQ h)
  obtain ⟨A, B, C, n, p, e1, e2⟩ := legs_ex axT h9 (LFrame.plane_isLen ax F) (half_pos d0)
  have e1' : F.len ax A.1 C.1 = δ / 2 := e1
  have e2' : F.len ax B.1 C.1 = δ / 2 := e2
  have n' : ¬ G.Col A.1 C.1 B.1 := n
  obtain ⟨Z, A', B', C', oA, oB, oC⟩ := over_exists ax hup hn F hPQ A.2 B.2 C.2 n' hu
  have h := H n p (by rw [e2']; linarith) (by rw [e1']; linarith) oA oB oC
  have um : μ A C B = F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2 :=
    sigma_unit axT h9 (LFrame.plane_isLen ax F) hT m hf n p
  rw [stands_flat ax hup hn F hS hPQ A.2 C.2 B.2 n' hu oA oC,
    stands_flat ax hup hn F hS hPQ B.2 C.2 A.2 (fun k => n' (by cp ax k)) hu oB oC, um, e1', e2'] at h
  have q : 0 < δ / 2 * (δ / 2) / 2 := by positivity
  rw [show k * (δ / 2 * (δ / 2) / 2) - δ / 2 * (δ / 2) / 2 * w = (k - w) * (δ / 2 * (δ / 2) / 2) by ring,
    abs_mul, abs_of_pos q] at h
  exact le_of_mul_le_mul_right (by linarith) q

/-- The surface at the distance x from a plane in Σ: t = p. -/
theorem flat_surf {x : ℝ} (hx : 0 ≤ x) : IsSurf G P0 Q0 (F.len ax) x μ ∧
    ∀ {τ}, IsSurf G P0 Q0 (F.len ax) x τ → ∀ A B C, τ A B C = μ A B C := by
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (LFrame.S_of_plane ax hup hPQ h)
  constructor
  · refine ⟨m, fun ε hε => ⟨1, one_pos, fun {A B C Z A' B' C'} n p _ _ oA oB oC => ?_⟩⟩
    have n' : ¬ G.Col A.1 C.1 B.1 := n
    rw [stands_flat ax hup hn F hS hPQ A.2 C.2 B.2 n' hx oA oC,
      stands_flat ax hup hn F hS hPQ B.2 C.2 A.2 (fun k => n' (by cp ax k)) hx oB oC,
      show μ A C B = F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2 from
        sigma_unit axT h9 (LFrame.plane_isLen ax F) hT m hf n p, sub_self, abs_zero]
    have := F.len_nonneg ax B.1 C.1
    have := F.len_nonneg ax A.1 C.1
    positivity
  · intro τ s A B C
    obtain ⟨k, -, e⟩ := sigma_factor axT h9 hT m s.area
    suffices h : k = 1 by rw [e, h, one_mul]
    refine eq_of_near one_pos fun ε hε _ => ?_
    have := flat_factor ax hup hn F hS hPQ axT h9 m hf hx (k := k) (w := 1) (ε := ε) (by
      obtain ⟨δ, d0, H⟩ := s.flat ε hε
      refine ⟨δ, d0, fun n p h1 h2 oA oB oC => ?_⟩
      have := H n p h1 h2 oA oB oC
      rw [e] at this
      simpa only [mul_one] using this)
    linarith

/-- **"Corpus in III = pq"**: the solid over a figure of area p, up to the height q, in Σ. -/
theorem flat_vol : IsVol G P0 Q0 (F.len ax) (fun A B C u v => μ A B C * (v - u)) ∧
    ∀ {V}, IsVol G P0 Q0 (F.len ax) V → ∀ A B C {q : ℝ}, 0 < q → V A B C 0 q = μ A B C * q := by
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (LFrame.S_of_plane ax hup hPQ h)
  constructor
  · refine ⟨fun _ h => isArea_mul m (by linarith), fun A B C u v w _ _ _ => by ring,
      fun q _ ε hε => ⟨1, one_pos, fun {u v} hu huv _ _ {A B C Z A' B' C'} n p _ _ oA oB oC => ?_⟩⟩
    have n' : ¬ G.Col A.1 C.1 B.1 := n
    rw [stands_flat ax hup hn F hS hPQ A.2 C.2 B.2 n' hu oA oC,
      stands_flat ax hup hn F hS hPQ B.2 C.2 A.2 (fun k => n' (by cp ax k)) hu oB oC,
      show μ A C B = F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2 from
        sigma_unit axT h9 (LFrame.plane_isLen ax F) hT m hf n p, sub_self, abs_zero]
    have := F.len_nonneg ax B.1 C.1
    have := F.len_nonneg ax A.1 C.1
    have : 0 < v - u := by linarith
    positivity
  · intro V s A B C q hq
    obtain ⟨A0, B0, C0, n0, -, -, -⟩ := legs_ex axT h9 (LFrame.plane_isLen ax F) one_pos
    have m0 := m.pos n0
    have K : ∀ {u v : ℝ}, 0 ≤ u → u < v →
        ∀ X Y Z, V X Y Z u v = V A0 C0 B0 u v / μ A0 C0 B0 * μ X Y Z := fun {u v} hu huv => by
      obtain ⟨k, -, e⟩ := sigma_factor axT h9 hT m (s.area hu huv)
      have ek : V A0 C0 B0 u v / μ A0 C0 B0 = k := by rw [e, mul_div_assoc, div_self m0.ne', mul_one]
      rw [ek]; exact e
    have L := layers (c := fun u v => V A0 C0 B0 u v / μ A0 C0 B0) (F := fun x => x) hq
      (fun hu h1 h2 => by simp only [s.add _ _ _ hu h1 h2, add_div]) (fun ε hε => by
        obtain ⟨δ, d0, H⟩ := s.flat q hq ε hε
        refine ⟨δ, d0, fun {u v} hu huv hv hd => ?_⟩
        refine flat_factor ax hup hn F hS hPQ axT h9 m hf hu ⟨δ, d0, fun n p h1 h2 oA oB oC => ?_⟩
        have := H hu huv hv hd n p h1 h2 oA oB oC
        rw [K hu huv] at this; exact this)
    rw [K le_rfl hq A B C]
    simp only [sub_zero] at L
    rw [L]; ring

end SigmaSpace

namespace LFrame

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

include hup hn in
/-- **The values in Σ** (§32, the end): "Porro inveniuntur (ex §32.) pro Σ area et corpus in III,
utrumque = pq; ex IV. ⊙x = πx²; (ex VII) sphaera radii x = 4/3 πx³ &."  In a space that is not an S, in
every plane, for every area that is flat in the small, and for areas and volumes of revolution by their
properties, as in S:
1. ⊙x = πx²; the area cabdc of III is pq;
2. the surface at the distance x from a plane is equal to its base, and the solid over it is pq;
3. the zone of the sphere is 2πx²(1 − cos u), the ball 4/3 πx³;
4. the surface of the tube is 2πpq, the tube πpq². -/
theorem bolyai_32_sigma_values (hS : ¬ G.SPar) (F : G.Frame) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9) (Φ : (G.planeG P0 Q0).AFrame)
    {l o : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
    (hl : l = fun X Y => F.len ax X.1 Y.1) (ho : o = fun X Y => girth ax F X.1 Y.1) :
    (∃ μ, IsArea (G.planeG P0 Q0) μ ∧ FlatSmall (G.planeG P0 Q0) μ l) ∧
    (∀ {μ}, IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ l →
      (∀ {x : ℝ}, 0 < x → ∀ c, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ l x c ↔ c = Real.pi * x ^ 2) ∧
      (∀ {p q : ℝ}, 0 < p → 0 < q → ∀ s, EquiArea (G.planeG P0 Q0) μ l p q s ↔ s = p * q) ∧
      (∀ {x : ℝ}, 0 ≤ x → (∃ τ, IsSurf G P0 Q0 (F.len ax) x τ) ∧
        ∀ {τ}, IsSurf G P0 Q0 (F.len ax) x τ → ∀ A B C, τ A B C = μ A B C) ∧
      (∃ V, IsVol G P0 Q0 (F.len ax) V) ∧
        ∀ {V}, IsVol G P0 Q0 (F.len ax) V → ∀ A B C {q : ℝ}, 0 < q → V A B C 0 q = μ A B C * q) ∧
    ∀ {A U N : {X : P // G.Cong X P0 X Q0}} (_ : ¬ (G.planeG P0 Q0).Col A U N),
      (∀ {x : ℝ}, 0 ≤ x → (∃ B, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B) ∧
        ∀ {B}, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B → ∀ {u : ℝ}, 0 < u → u ≤ Real.pi →
          B 0 u = 2 * Real.pi * x ^ 2 * (1 - Real.cos u)) ∧
      (∀ {x : ℝ}, 0 < x → (∃ R, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R) ∧
        ∀ {R}, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R →
          R 0 x 0 Real.pi = 4 / 3 * Real.pi * x ^ 3) ∧
      ∀ {p q : ℝ}, 0 < p → 0 < q →
        ((∃ B, TubeArea (G.planeG P0 Q0) l o A U N p q B) ∧
          ∀ {B}, TubeArea (G.planeG P0 Q0) l o A U N p q B → B 0 p = 2 * Real.pi * p * q) ∧
        (∃ R, TubeVol (G.planeG P0 Q0) l o A U N p q R) ∧
          ∀ {R}, TubeVol (G.planeG P0 Q0) l o A U N p q R → R 0 q 0 p = Real.pi * p * q ^ 2 := by
  subst hl
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (S_of_plane ax hup hPQ h)
  have m := plane_isLen ax F (P0 := P0) (Q0 := Q0)
  have pi0 := Real.pi_pos
  have ho' : ∀ X Y : {X : P // G.Cong X P0 X Q0}, o X Y = 2 * Real.pi * F.len ax X.1 Y.1 := fun X Y => by
    rw [ho]; exact (bolyai_32_sigma ax hup hn hS F).1 X.1 Y.1
  refine ⟨?_, fun {μ} hμ hf => ⟨fun hx c => ?_, fun hp hq s => sigma_equi axT h9 m hT hμ hf hp hq s,
      fun hx => ?_, ?_⟩,
    fun {A U N} n => ⟨fun {x} hx => ⟨⟨_, sigma_band axT h9 Φ m hT ho' (N := N) (ncne axT n).1 hx⟩,
      fun {B} b u h0 h1 => ?_⟩, fun {x} hx => ⟨⟨_, sigma_ring axT h9 Φ m hT ho' (N := N) (ncne axT n).1 hx.le⟩,
      fun {R} b => ?_⟩, fun {p q} hp hq => ⟨⟨⟨_, sigma_tube_band axT h9 m hT ho' (N := N) (ncne axT n).1 hq.le⟩,
      fun {B} b => ?_⟩, ⟨_, sigma_tube_ring axT h9 m hT ho' (N := N) (ncne axT n).1⟩, fun {R} b => ?_⟩⟩⟩
  · obtain ⟨μ, hμ, r⟩ := sigma_area axT h9 hT m
    refine ⟨μ, hμ, fun ε hε => ⟨1, one_pos, fun {A B C} n p _ _ => ?_⟩⟩
    rw [r n p, sub_self, abs_zero]
    have := F.len_nonneg ax B.1 C.1
    have := F.len_nonneg ax A.1 C.1
    positivity
  · exact disc_sigma axT h9 Φ m hT hμ (fun n p => sigma_unit axT h9 m hT hμ hf n p) hx c
  · obtain ⟨a, b⟩ := flat_surf ax hup hn F hS hPQ axT h9 hμ hf hx
    exact ⟨⟨μ, a⟩, b⟩
  · obtain ⟨a, b⟩ := flat_vol ax hup hn F hS hPQ axT h9 hμ hf
    exact ⟨⟨_, a⟩, b⟩
  · rw [band_unique axT (fun h0 h1 => spol_exists axT h9 Φ m n hx h0 h1) b
      (sigma_band axT h9 Φ m hT ho' (N := N) (ncne axT n).1 hx) h0 h1, Real.cos_zero]
  · rw [ring_unique axT (fun h0 _ h2 h3 => spol_exists axT h9 Φ m n h0 h2 h3) b
      (sigma_ring axT h9 Φ m hT ho' (N := N) (ncne axT n).1 hx.le) hx le_rfl pi0 le_rfl, Real.cos_zero,
      Real.cos_pi]
    ring
  · rw [band_unique axT (fun h0 _ => stube_exists axT m n hq.le h0) b
      (sigma_tube_band axT h9 m hT ho' (N := N) (ncne axT n).1 hq.le) hp le_rfl]
    ring
  · rw [ring_unique axT (fun h0 _ h2 _ => stube_exists axT m n h0 h2) b
      (sigma_tube_ring axT h9 m hT ho' (N := N) (ncne axT n).1) hq le_rfl hp le_rfl]
    ring

/-- The unit i of §30 is one length. -/
theorem unit_one {i j : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hX : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i))
    (hY : ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / j)) : i = j := by
  obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
  have h1 : C ≠ L.A := fun e => L.hAM (by
    rw [e] at mC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC.2))
  have h2 : C ≠ L.M := fun e => L.hAM (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
  have e := Real.exp_injective ((hX L mC.1 h1 h2).symm.trans (hY L mC.1 h1 h2))
  have p := (L.amFrame ax).len_pos ax (Ne.symm h1)
  rw [div_eq_div_iff hi.ne' hj.ne'] at e
  exact (mul_left_cancel₀ p.ne' e).symm

omit ax in
/-- **"Hoc sensu absolute valent"**: v is the value of the expression E(i), read as Bolyai prescribes.  If S
is real, i is the length for which I = e, and v = E(i); if Σ is real, v is the limit of E(i) as i grows
without bound ("limes dictus loco expressionis accipi cogitetur"). -/
def HocSensu (S : Prop) (i : ℝ) (E : ℝ → ℝ) (v : ℝ) : Prop :=
  (S → v = E i) ∧ (¬ S → Tendsto E atTop (𝓝 v))

include hup hn in
/-- **Bolyai, Appendix §32, the end: the formulas of S hold absolutely.**  "Demonstrari potest, omnis
expressionis literam i continentis limitem, crescente i in infinitum, exprimere quantitatem plane pro Σ …
manifesto omnes expressiones ex hypothesi realitatis ipsius S oriundae (hoc sensu) absolute valent, etsi
prorsus ignotum sit, num Σ sit, aut non sit."

It is not assumed whether the space is Σ or S.  There is a length i, in S the one with I = e, such that in
the sense of `HocSensu`:
0. ○x = πi(e^{x/i} − e^{−x/i});
1. in a triangle right at c: sin α = (e^{a/i} − e^{−a/i}) : (e^{c/i} − e^{−c/i}) (I);
   cos α : sin β = ½(e^{a/i} + e^{−a/i}) (II); the second equation of III, times i²; and
   cot α · cot β = ½(e^{c/i} + e^{−c/i});
2. for every area that is flat in the small: ⊙x = πi²(e^{x/i} − 2 + e^{−x/i}) (IV); the area cabdc is
   ½pi(e^{q/i} − e^{−q/i}), the surface t at the distance x is ¼(e^{x/i} + e^{−x/i})² p, the solid
   between them is ⅛pi(e^{2q/i} − e^{−2q/i}) + ½pq (III, with ⅛ for the printed ½);
3. the segment of a sphere is (1 − cos u) p² : 2π and the sphere p² : π, p its great circle, without any i:
   "theoremata ad finem (VI) enuntiata manifesto inconditionate vera";
4. the ball is ½πi³(e^{2x/i} − e^{−2x/i}) − 2πi²x; the surface that cd describes about ab is
   ½πip(e^{2q/i} − e^{−2q/i}), the solid ¼πi²p(e^{q/i} − e^{−q/i})² (VII).
All these areas and volumes exist, in Σ as in S. -/
theorem bolyai_32_absolute : ∃ i : ℝ, 0 < i ∧
    (G.SPar → ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    (∀ (H X : P) {x : ℝ}, x = (L.amFrame ax).len ax H X →
      HocSensu G.SPar i (fun i => Real.pi * i * (Real.exp (x / i) - Real.exp (-(x / i))))
        (girth ax (L.amFrame ax) H X)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame)
      {l o : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1)
      (_ : o = fun X Y => girth ax (L.amFrame ax) X.1 Y.1),
      -- 1. the right triangle
      (∀ {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B →
        (G.planeG P0 Q0).Per A C B → ∀ {a b c α β : ℝ}, a = l B C → b = l A C → c = l A B →
        α = Real.pi / 2 * ang axT Φ B A C → β = Real.pi / 2 * ang axT Φ A B C →
        HocSensu G.SPar i (fun i => (Real.exp (a / i) - Real.exp (-(a / i))) /
          (Real.exp (c / i) - Real.exp (-(c / i)))) (Real.sin α) ∧
        HocSensu G.SPar i (fun i => 1 / 2 * (Real.exp (a / i) + Real.exp (-(a / i))))
          (Real.cos α / Real.sin β) ∧
        HocSensu G.SPar i (fun i => i ^ 2 * ((Real.exp (c / i) - Real.exp (-(c / i))) ^ 2 -
          (1 / 4 * (Real.exp (a / i) + Real.exp (-(a / i))) ^ 2 *
            (Real.exp (b / i) - Real.exp (-(b / i))) ^ 2 +
              (Real.exp (a / i) - Real.exp (-(a / i))) ^ 2))) 0 ∧
        HocSensu G.SPar i (fun i => 1 / 2 * (Real.exp (c / i) + Real.exp (-(c / i))))
          (Real.cos α / Real.sin α * (Real.cos β / Real.sin β))) ∧
      -- 2. the circle, and the figures of III
      (∃ μ, IsArea (G.planeG P0 Q0) μ ∧ FlatSmall (G.planeG P0 Q0) μ l) ∧
      (∀ {μ}, IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ l →
        (∀ {x : ℝ}, 0 < x → ∃ c, (∀ d, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ l x d ↔ d = c) ∧
          HocSensu G.SPar i (fun i => Real.pi * i ^ 2 * (Real.exp (x / i) - 2 + Real.exp (-(x / i)))) c) ∧
        (∀ {p q : ℝ}, 0 < p → 0 < q → ∃ s, (∀ d, EquiArea (G.planeG P0 Q0) μ l p q d ↔ d = s) ∧
          HocSensu G.SPar i (fun i => 1 / 2 * p * i * (Real.exp (q / i) - Real.exp (-(q / i)))) s) ∧
        (∀ {x : ℝ}, 0 ≤ x → (∃ τ, IsSurf G P0 Q0 ((L.amFrame ax).len ax) x τ) ∧
          ∀ {τ}, IsSurf G P0 Q0 ((L.amFrame ax).len ax) x τ → ∀ A B C, HocSensu G.SPar i
            (fun i => 1 / 4 * (Real.exp (x / i) + Real.exp (-(x / i))) ^ 2 * μ A B C) (τ A B C)) ∧
        (∃ V, IsVol G P0 Q0 ((L.amFrame ax).len ax) V) ∧
          ∀ {V}, IsVol G P0 Q0 ((L.amFrame ax).len ax) V → ∀ A B C {q : ℝ}, 0 < q → HocSensu G.SPar i
            (fun i => 1 / 8 * μ A B C * i * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i))) +
              1 / 2 * μ A B C * q) (V A B C 0 q)) ∧
      ∀ {A U N : {X : P // G.Cong X P0 X Q0}} (_ : ¬ (G.planeG P0 Q0).Col A U N),
        -- 3. the sphere, unconditionally
        (∀ {x : ℝ}, 0 ≤ x → (∃ B, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B) ∧
          ∀ {B}, SphereArea (G.planeG P0 Q0) (ang axT Φ) l o A U N x B →
            ∀ {f : {X : P // G.Cong X P0 X Q0}}, l A f = x →
              (∀ {u : ℝ}, 0 < u → u ≤ Real.pi → B 0 u = (1 - Real.cos u) / (2 * Real.pi) * o A f ^ 2) ∧
              B 0 Real.pi = o A f ^ 2 / Real.pi) ∧
        -- 4. the ball and the tube
        (∀ {x : ℝ}, 0 < x → (∃ R, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R) ∧
          ∀ {R}, BallVol (G.planeG P0 Q0) (ang axT Φ) l o A U N x R → HocSensu G.SPar i
            (fun i => 1 / 2 * Real.pi * i ^ 3 * (Real.exp (2 * x / i) - Real.exp (-(2 * x / i))) -
              2 * Real.pi * i ^ 2 * x) (R 0 x 0 Real.pi)) ∧
        ∀ {p q : ℝ}, 0 < p → 0 < q →
          ((∃ B, TubeArea (G.planeG P0 Q0) l o A U N p q B) ∧
            ∀ {B}, TubeArea (G.planeG P0 Q0) l o A U N p q B → HocSensu G.SPar i
              (fun i => 1 / 2 * Real.pi * i * p * (Real.exp (2 * q / i) - Real.exp (-(2 * q / i)))) (B 0 p)) ∧
          (∃ R, TubeVol (G.planeG P0 Q0) l o A U N p q R) ∧
            ∀ {R}, TubeVol (G.planeG P0 Q0) l o A U N p q R → HocSensu G.SPar i
              (fun i => 1 / 4 * Real.pi * i ^ 2 * p * (Real.exp (q / i) - Real.exp (-(q / i))) ^ 2)
                (R 0 q 0 p) := by
  have pi0 := Real.pi_pos
  by_cases hS : G.SPar
  · have rd : ∀ {i : ℝ} {E : ℝ → ℝ} {v : ℝ}, v = E i → HocSensu G.SPar i E v := fun e =>
      ⟨fun _ => e, fun h => absurd hS h⟩
    obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
    obtain ⟨i1, h1, X1, R0, R1⟩ := L.bolyai_32_round ax hup hn hS
    obtain ⟨i2, h2, X2, C1⟩ := L.bolyai_43_circle_S ax hup hn hS
    obtain ⟨i3, h3, X3, E1⟩ := L.bolyai_32_areas ax hup hn hS
    obtain ⟨i4, h4, X4, V1⟩ := L.bolyai_32_solid ax hup hn hS
    obtain ⟨i5, h5, X5, T1⟩ := L.bolyai_32_line ax hup hn hS
    have e1 := L.unit_one ax hup hn hi h1 hX X1
    have e2 := L.unit_one ax hup hn hi h2 hX X2
    have e3 := L.unit_one ax hup hn hi h3 hX X3
    have e4 := L.unit_one ax hup hn hi h4 hX X4
    have e5 := L.unit_one ax hup hn hi h5 hX X5
    subst e1 e2 e3 e4 e5
    refine ⟨i, hi, fun _ => hX, fun H X {x} hx => rd (by rw [hx]; exact R0 H X),
      fun {P0 Q0} hPQ axT h9 Φ {l o} hl ho => ?_⟩
    obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
    refine ⟨fun {A B C} n p {a b c α β} ha hb hc hα hβ => ?_, ?_, fun {μ} hμ hf => ?_, fun {A U N} n => ?_⟩
    · have q := (T1 hPQ axT h9 Φ hl).2.2 n p ha hb hc hα hβ
      have r1 := right_range axT h9 Φ hT n p
      have s1 := trig_sin axT h9 Φ t hT n p
      have k1 := trig_cos axT h9 Φ t hT n p
      have n' : ¬ (G.planeG P0 Q0).Col B C A := fun k => n (by cp axT k)
      have s2 := trig_sin axT h9 Φ t hT n' (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p)
      have c0 := trig_sinh_pos axT Φ t (ncne axT n).2.1
      have a0 := trig_sinh_pos axT Φ t (ncne axT n).2.2.symm
      have b0 := trig_sinh_pos axT Φ t (ncne axT n).1
      subst hl
      simp only at ha hb hc
      rw [(L.amFrame ax).len_comm ax B.1 A.1] at s2
      rw [← ha, ← hc, ← hα] at s1
      rw [← ha, ← hb, ← hc, ← hα] at k1
      rw [← hb, ← hc, ← hβ] at s2
      rw [← hc] at c0
      rw [← ha] at a0
      rw [← hb] at b0
      have sα : 0 < Real.sin α := by
        by_contra k; push Not at k
        have := mul_nonpos_of_nonpos_of_nonneg k c0.le; linarith
      have sβ : 0 < Real.sin β := by
        by_contra k; push Not at k
        have := mul_nonpos_of_nonpos_of_nonneg k c0.le; linarith
      refine ⟨rd ?_, rd ?_, rd ?_, rd ?_⟩
      · simp only [exp_sub]
        rw [s1]; field_simp
      · simp only [exp_add']
        rw [s2] at k1
        have : Real.cos α = Real.cosh (a / i) * Real.sin β := mul_right_cancel₀ c0.ne' (by linarith)
        rw [this]; field_simp
      · rw [q.1]; ring
      · rw [div_mul_div_comm, div_eq_iff (mul_pos sα sβ).ne']; exact q.2
    · subst hl
      exact ⟨_, area_flat axT h9 Φ hi t hT⟩
    · subst hl
      have c := C1 hPQ axT Φ hμ hf
      have e := E1 hPQ axT Φ hμ hf
      have v := V1 hPQ axT h9 hμ hf
      refine ⟨fun hx => ⟨_, c.1 hx, rd rfl⟩, fun hp hq => ⟨_, e.1 hp hq, rd (by ring)⟩,
        fun hx => ⟨(v.1 hx).1, fun s A B C => rd ((v.1 hx).2 s A B C)⟩, v.2.1,
        fun {_} s A B C {q} hq => rd (v.2.2 s A B C hq).1⟩
    · obtain ⟨r1, r2, r3⟩ := R1 hPQ axT h9 Φ hl ho n
      refine ⟨fun {x} hx => ⟨(r1 hx).1, fun {B} b {f} lf => ⟨fun {u} h0 h1 => ?_, ((r1 hx).2 b).2 lf⟩⟩,
        fun hx => ⟨(r2 hx).1, fun b => rd ((r2 hx).2 b)⟩, fun hp hq => ⟨⟨(r3 hp hq).1.1, fun b =>
          rd ((r3 hp hq).1.2 b)⟩, (r3 hp hq).2.1, fun b => rd ((r3 hp hq).2.2 b)⟩⟩
      obtain ⟨f', hf'⟩ := pol_exists axT h9 Φ hi t n hx le_rfl pi0.le
      obtain ⟨k, hk⟩ := pol_exists axT h9 Φ hi t n hx h0.le h1
      subst hl
      have ef : o A f = o A f' := by
        rw [ho]
        exact girth_congr ax _ (((L.amFrame ax).cong_iff_len_eq ax).2 (lf.trans hf'.1.symm))
      rw [ef]
      exact (((r1 hx).2 b).1 h0 h1 hf' hk).1
  · have rd : ∀ {i : ℝ} {E : ℝ → ℝ} {v : ℝ}, Tendsto E atTop (𝓝 v) → HocSensu G.SPar i E v := fun e =>
      ⟨fun h => absurd h hS, fun _ => e⟩
    obtain ⟨g0, T1⟩ := bolyai_32_sigma ax hup hn hS (L.amFrame ax)
    refine ⟨1, one_pos, fun h => absurd h hS, fun H X {x} hx => rd ?_,
      fun {P0 Q0} hPQ axT h9 Φ {l o} hl ho => ?_⟩
    · have x0 : 0 ≤ x := by rw [hx]; exact (L.amFrame ax).len_nonneg ax H X
      rw [g0, ← hx]
      have := (lim_exp_sub x0).const_mul Real.pi
      rw [show 2 * Real.pi * x = Real.pi * (2 * x) by ring]
      exact this.congr fun i => by ring
    have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (S_of_plane ax hup hPQ h)
    have m := plane_isLen ax (L.amFrame ax) (P0 := P0) (Q0 := Q0)
    obtain ⟨w1, w2, w3⟩ := bolyai_32_sigma_values ax hup hn hS (L.amFrame ax) hPQ axT h9 Φ hl ho
    refine ⟨fun {A B C} n p {a b c α β} ha hb hc hα hβ => ?_, w1, fun {μ} hμ hf => ?_, fun {A U N} n => ?_⟩
    · obtain ⟨s1, ab, py⟩ := (T1 hPQ axT h9 Φ).1 n p
      have r1 := sigma_range axT h9 Φ hT n p
      subst hl
      simp only at ha hb hc
      rw [← ha, ← hc, ← hα] at s1
      rw [← ha, ← hb, ← hc] at py
      have a0 : 0 < a := by rw [ha]; exact m.pos (ncne axT n).2.2.symm
      have b0 : 0 < b := by rw [hb]; exact m.pos (ncne axT n).1
      have c0 : 0 < c := by rw [hc]; exact m.pos (ncne axT n).2.1
      have eβ : β = Real.pi / 2 - α := by
        rw [hα, hβ, show ang axT Φ A B C = 1 - ang axT Φ B A C by linarith]; ring
      have sα : 0 < Real.sin α := by rw [s1]; positivity
      have cα : 0 < Real.cos α := by
        have h1 := mul_pos (half_pos pi0) r1.1
        have h2 := mul_pos (half_pos pi0) r1.2.1
        rw [← hα] at h1; rw [← hβ, eβ] at h2
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      obtain ⟨-, l2, l3, -, l5, -⟩ := bolyai_32_limits (p := 0) (r := 0) a0.le b0.le c0 le_rfl one_pos
      obtain ⟨-, -, l3', -⟩ := bolyai_32_limits (p := 0) (r := 0) c0.le b0.le c0 le_rfl one_pos
      refine ⟨rd (by rw [s1]; exact l2), rd ?_, rd ?_, rd ?_⟩
      · rw [eβ, Real.sin_pi_div_two_sub, div_self cα.ne']; exact l3
      · rw [show (0:ℝ) = 4 * (c ^ 2 - a ^ 2 - b ^ 2) by rw [py]; ring]; exact l5
      · rw [eβ, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, div_mul_div_comm,
          mul_comm (Real.sin α), div_self (mul_pos cα sα).ne']
        exact l3'
    · obtain ⟨v1, v2, v3, v4, v5⟩ := w2 hμ hf
      refine ⟨fun hx => ⟨_, v1 hx, rd ?_⟩, fun hp hq => ⟨_, v2 hp hq, rd ?_⟩,
        fun {x} hx => ⟨(v3 hx).1, fun {τ} s A B C => rd ?_⟩, v4, fun {V} s A B C {q} hq => rd ?_⟩
      · obtain ⟨-, -, -, -, -, -, l7, -⟩ := bolyai_32_limits (a := 0) (b := 0) (p := 0) (q := 0) (r := 0) le_rfl le_rfl
          one_pos le_rfl hx
        exact l7
      · obtain ⟨-, -, -, -, -, l6, -⟩ := bolyai_32_limits (a := 0) (b := 0) (r := 0) le_rfl le_rfl
          one_pos hq.le one_pos
        exact l6.1
      · rw [(v3 hx).2 s A B C]
        have := (((lim_exp_add x).pow 2).const_mul (1 / 4)).mul_const (μ A B C)
        rwa [show 1 / 4 * (2:ℝ) ^ 2 * μ A B C = μ A B C by ring] at this
      · rw [v5 s A B C hq]
        obtain ⟨-, -, -, -, -, l6, -⟩ := bolyai_32_limits (a := 0) (b := 0) (p := μ A B C) (r := 0) le_rfl
          le_rfl one_pos hq.le one_pos
        exact l6.2.1
    · obtain ⟨r1, r2, r3⟩ := w3 n
      have od : ∀ {f : {X : P // G.Cong X P0 X Q0}} {x : ℝ}, l A f = x → o A f = 2 * Real.pi * x :=
        fun {f x} e => by rw [ho, ← e, hl]; exact g0 _ _
      refine ⟨fun {x} hx => ⟨(r1 hx).1, fun {B} b {f} lf => ⟨fun {u} h0 h1 => ?_, ?_⟩⟩,
        fun {x} hx => ⟨(r2 hx).1, fun {R} b => rd (by rw [(r2 hx).2 b]; exact lim_ball hx)⟩,
        fun {p q} hp hq => ⟨⟨(r3 hp hq).1.1, fun {B} b => rd ?_⟩, (r3 hp hq).2.1, fun {R} b => rd ?_⟩⟩
      · rw [(r1 hx).2 b h0 h1, od lf]; field_simp
      · rw [(r1 hx).2 b pi0 le_rfl, od lf, Real.cos_pi]; field_simp; ring
      · obtain ⟨-, -, -, -, -, -, -, -, -, l10, -⟩ := bolyai_32_limits (a := 0) (b := 0) (p := p) (r := 0)
          le_rfl le_rfl one_pos hq.le one_pos
        rw [(r3 hp hq).1.2 b]; exact l10
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, l11⟩ := bolyai_32_limits (a := 0) (b := 0) (p := p) (r := 0)
          le_rfl le_rfl one_pos hq.le one_pos
        rw [(r3 hp hq).2.2 b]; exact l11

end LFrame

end Tarski
end Bolyai.Absolute
