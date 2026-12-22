import Bolyai.Figures
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# What the numbers do not tell (§33, III)

"e lateribus x, y et ∠lo rectilineo ab iis intercepto … impossibile esset Δlum absolute resolvere …
nisi X, Y determinentur".

* `third_side`: if two sides grow in the ratio λ, the third one grows more;
* `Given`: a triangle given by a unit, two numbers and an angle;
* `ratio_grows`, `angles_fall`, `angles_vanish`, `no_answer`: in S the unit matters;
* `sigma_law`, `sigma_solved`: in Σ it does not;
* `LFrame.bolyai_33_sigma`, `LFrame.bolyai_33`: the theorems.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The third side grows faster than the two others -/

section Growth

/-- sinh λs : sinh s grows with s, for λ > 1. -/
theorem sinh_quot_lt {k s v : ℝ} (hk : 1 < k) (hs : 0 < s) (hv : s < v) :
    Real.sinh (k * s) * Real.sinh v < Real.sinh (k * v) * Real.sinh s := by
  have dl : ∀ x : ℝ, HasDerivAt (fun x => k * x) k x := fun x => by simpa using (hasDerivAt_id x).const_mul k
  -- the numerator of the derivative
  have num : ∀ {x : ℝ}, 0 < x → 0 < k * Real.cosh (k * x) * Real.sinh x - Real.sinh (k * x) * Real.cosh x := by
    let w : ℝ → ℝ := fun x => k * Real.cosh (k * x) * Real.sinh x - Real.sinh (k * x) * Real.cosh x
    have dw : ∀ x, HasDerivAt w ((k ^ 2 - 1) * (Real.sinh (k * x) * Real.sinh x)) x := fun x => by
      have a := ((dl x).cosh.const_mul k).mul (Real.hasDerivAt_sinh x)
      have b := (dl x).sinh.mul (Real.hasDerivAt_cosh x)
      convert a.sub b using 1
      ring
    have mono : StrictMonoOn w (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (dw x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have x0 : 0 < x := hx
      rw [(dw x).deriv]
      have a := LFrame.sinh_pos_of_pos x0
      have b := LFrame.sinh_pos_of_pos (mul_pos (by linarith : 0 < k) x0)
      exact mul_pos (by nlinarith) (mul_pos b a)
    intro x x0
    have := mono (Set.mem_Ici.2 (_root_.le_refl 0)) (Set.mem_Ici.2 x0.le) x0
    simpa [w] using this
  have dq : ∀ x, 0 < x → HasDerivAt (fun x => Real.sinh (k * x) / Real.sinh x)
      ((k * Real.cosh (k * x) * Real.sinh x - Real.sinh (k * x) * Real.cosh x) / Real.sinh x ^ 2) x := fun x x0 => by
    have a := (dl x).sinh.div (Real.hasDerivAt_sinh x) (LFrame.sinh_pos_of_pos x0).ne'
    convert a using 1
    ring
  have mono : StrictMonoOn (fun x => Real.sinh (k * x) / Real.sinh x) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (dq x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(dq x hx).deriv]
    exact div_pos (num hx) (pow_pos (LFrame.sinh_pos_of_pos hx) 2)
  have := mono (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 (hs.trans hv)) hv
  rwa [div_lt_div_iff₀ (LFrame.sinh_pos_of_pos hs) (LFrame.sinh_pos_of_pos (hs.trans hv))] at this

/-- cosh λs as a function of cosh s lies above its tangent. -/
theorem cosh_tangent {k z s : ℝ} (hk : 1 < k) (hz : 0 < z) (hs : 0 ≤ s) (ne : s ≠ z) :
    Real.cosh (k * z) + k * Real.sinh (k * z) / Real.sinh z * (Real.cosh s - Real.cosh z) < Real.cosh (k * s) := by
  obtain ⟨m, hm⟩ : ∃ m, m = k * Real.sinh (k * z) / Real.sinh z := ⟨_, rfl⟩
  have z0 := LFrame.sinh_pos_of_pos hz
  have em : m * Real.sinh z = k * Real.sinh (k * z) := by rw [hm, div_mul_cancel₀ _ z0.ne']
  rw [← hm]
  have dl : ∀ x : ℝ, HasDerivAt (fun x => k * x) k x := fun x => by simpa using (hasDerivAt_id x).const_mul k
  let f : ℝ → ℝ := fun x => Real.cosh (k * x) - m * Real.cosh x
  have df : ∀ x, HasDerivAt f (Real.sinh (k * x) * k - m * Real.sinh x) x := fun x =>
    (dl x).cosh.sub ((Real.hasDerivAt_cosh x).const_mul m)
  have key : f z < f s := by
    rcases lt_or_gt_of_ne ne with h | h
    · have anti : StrictAntiOn f (Set.Icc 0 z) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 z) (fun x _ => (df x).continuousAt.continuousWithinAt) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(df x).deriv]
        have a := sinh_quot_lt hk hx.1 hx.2
        have b := mul_lt_mul_of_pos_left a (by linarith : 0 < k)
        refine neg_of_mul_neg_left (b := Real.sinh z) ?_ z0.le
        linear_combination b - Real.sinh x * em
      exact anti ⟨hs, h.le⟩ ⟨hz.le, _root_.le_refl z⟩ h
    · have mono : StrictMonoOn f (Set.Ici z) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici z) (fun x _ => (df x).continuousAt.continuousWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        rw [(df x).deriv]
        have a := sinh_quot_lt hk hz hx
        have b := mul_lt_mul_of_pos_left a (by linarith : 0 < k)
        refine pos_of_mul_pos_left (b := Real.sinh z) ?_ z0.le
        linear_combination b + Real.sinh x * em
      exact mono (Set.mem_Ici.2 (_root_.le_refl z)) (Set.mem_Ici.2 h.le) h
  simp only [f] at key
  linarith

/-- **The third side grows faster than the two others**: if the sides b, c about the angle with the cosine g become
λb, λc, λ > 1, the third side becomes greater than λz. -/
theorem third_side {k b c z y g : ℝ} (hk : 1 < k) (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) (hy : 0 < y)
    (g1 : -1 < g) (g2 : g < 1) (e1 : Real.cosh z = Real.cosh c * Real.cosh b - Real.sinh c * Real.sinh b * g)
    (e2 : Real.cosh y = Real.cosh (k * c) * Real.cosh (k * b) - Real.sinh (k * c) * Real.sinh (k * b) * g) :
    k * z < y := by
  have k0 : 0 < k := by linarith
  have form : ∀ c b : ℝ, Real.cosh c * Real.cosh b - Real.sinh c * Real.sinh b * g =
      (1 - g) / 2 * Real.cosh (c + b) + (1 + g) / 2 * Real.cosh |c - b| := fun c b => by
    rw [Real.cosh_abs, Real.cosh_add, Real.cosh_sub]; ring
  rw [form] at e1 e2
  have eq : |k * c - k * b| = k * |c - b| := by rw [← mul_sub, abs_mul, abs_of_pos k0]
  rw [eq, ← mul_add] at e2
  have ss : Real.cosh |c - b| < Real.cosh (c + b) := by
    rw [Real.cosh_abs, Real.cosh_add, Real.cosh_sub]
    linarith [mul_pos (LFrame.sinh_pos_of_pos hc) (LFrame.sinh_pos_of_pos hb)]
  have ne : c + b ≠ z := fun h => by
    rw [h] at ss e1
    linarith [mul_lt_mul_of_pos_left ss (show 0 < (1 + g) / 2 by linarith)]
  have t1 := mul_lt_mul_of_pos_left (cosh_tangent hk hz (by linarith : 0 ≤ c + b) ne) (show 0 < (1 - g) / 2 by linarith)
  have t2 : Real.cosh (k * z) + k * Real.sinh (k * z) / Real.sinh z * (Real.cosh |c - b| - Real.cosh z) ≤
      Real.cosh (k * |c - b|) := by
    by_cases q : |c - b| = z
    · rw [q]; linarith
    · exact (cosh_tangent hk hz (abs_nonneg _) q).le
  have t3 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ (1 + g) / 2 by linarith)
  have lt : Real.cosh (k * z) < Real.cosh y := by
    rw [e2]
    linear_combination t1 + t3 + k * Real.sinh (k * z) / Real.sinh z * e1
  by_contra q
  push Not at q
  have := Real.cosh_le_cosh.2 (show |y| ≤ |k * z| by rwa [abs_of_pos hy, abs_of_pos (mul_pos k0 hz)])
  linarith

end Growth

/-! ### A triangle given by numbers -/

/-- **A triangle abc given by numbers**: uv is the unit of length, ab = x · uv, ac = y · uv, and θ is the angle at a. -/
def Given (T : Tarski P) (α : P → P → P → ℝ) (l : P → P → ℝ) (U V : P) (x y θ : ℝ) (A B C : P) : Prop :=
  U ≠ V ∧ ¬ T.Col A B C ∧ l A B = x * l U V ∧ l A C = y * l U V ∧ α B A C = θ

section Solve

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hi : 0 < i) (hS : G.SPar)
include ax h9 t hi

/-- The same triangle on the rays of a given angle. -/
theorem lay_given {U V A B C A0 X0 Y0 : P} {x y θ : ℝ} (n0 : ¬ G.Col A0 X0 Y0) (e0 : ang ax Φ X0 A0 Y0 = θ)
    (h : Given G (ang ax Φ) l U V x y θ A B C) : ∃ X Y, G.Out A0 X X0 ∧ G.Out A0 Y Y0 ∧ ¬ G.Col A0 X Y ∧
      l A0 X = l A B ∧ l A0 Y = l A C ∧ G.Cong B C X Y ∧
      ang ax Φ A0 X Y = ang ax Φ A B C ∧ ang ax Φ A0 Y X = ang ax Φ A C B := by
  obtain ⟨-, n, -, -, ea⟩ := h
  have hAX := (ncne ax n0).1
  have hAY := (ncne ax n0).2.1
  obtain ⟨X, oX, eX⟩ := t.lay hAX (t.pos (ncne ax n).1)
  obtain ⟨Y, oY, eY⟩ := t.lay hAY (t.pos (ncne ax n).2.1)
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nX : ¬ G.Col A0 X Y0 := fun k => n0 (c3 ax oX.1.symm (cll ax _ _) cX k)
  have n' : ¬ G.Col A0 X Y := fun k => nX (c3 ax oY.1.symm (cll ax _ _) (by cp ax k) cY)
  have a := ang_out ax Φ (fun k => n0 k) oX oY
  have eX' := t.eq eX
  have eY' := t.eq eY
  have s := sas ax h9 Φ n n' (by rw [ea, ← a, e0]) (by cg ax eX') (by cg ax eY')
  exact ⟨X, Y, oX, oY, n', (div_left_inj₀ hi.ne').1 eX, (div_left_inj₀ hi.ne').1 eY, s,
    (ang_cong ax Φ (fun k => n (by cp ax k)) (by cg ax eX') s (by cg ax eY')).symm,
    (ang_cong ax Φ (fun k => n (by cp ax k)) (by cg ax eY') (by cg ax s) (by cg ax eX')).symm⟩

/-- The angle θ, 0 < θ < 2R. -/
theorem angle_ex {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2) : ∃ A X Y, ¬ G.Col A X Y ∧ ang ax Φ X A Y = θ := by
  have _ := t
  have _ := hi
  obtain ⟨X, n, e⟩ := Φ.ameas_surj ax h9 h0 h2
  exact ⟨_, _, _, n, e⟩

/-- For every unit there is such a triangle. -/
theorem given_exists {U V : P} (hUV : U ≠ V) {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 < θ) (h2 : θ < 2) :
    ∃ A B C, Given G (ang ax Φ) l U V x y θ A B C := by
  obtain ⟨A, X0, Y0, n0, e0⟩ := angle_ex ax h9 Φ t hi h0 h2
  have u0 := t.pos hUV
  obtain ⟨X, oX, eX⟩ := t.lay (ncne ax n0).1 (mul_pos hx u0)
  obtain ⟨Y, oY, eY⟩ := t.lay (ncne ax n0).2.1 (mul_pos hy u0)
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nX : ¬ G.Col A X Y0 := fun k => n0 (c3 ax oX.1.symm (cll ax _ _) cX k)
  rw [← mul_div_assoc] at eX eY
  exact ⟨A, X, Y, hUV, fun k => nX (c3 ax oY.1.symm (cll ax _ _) (by cp ax k) cY), (div_left_inj₀ hi.ne').1 eX,
    (div_left_inj₀ hi.ne').1 eY, by rw [← ang_out ax Φ n0 oX oY, e0]⟩

/-- There are units of every length. -/
theorem unit_ex {w : ℝ} (hw : 0 < w) : ∃ U V : P, U ≠ V ∧ l U V = w := by
  obtain ⟨A, X, _, n, -⟩ := angle_ex ax h9 Φ t hi one_pos one_lt_two
  obtain ⟨V, oV, eV⟩ := t.lay (ncne ax n).1 (div_pos hw hi)
  exact ⟨A, V, oV.1.symm, (div_left_inj₀ hi.ne').1 eV⟩

include hS

/-- **The ratio of the third side grows with the unit.** -/
theorem ratio_grows {U V U' V' A B C A' B' C' : P} {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Given G (ang ax Φ) l U V x y θ A B C) (h' : Given G (ang ax Φ) l U' V' x y θ A' B' C')
    (lt : l U V < l U' V') : l B C / l U V < l B' C' / l U' V' := by
  obtain ⟨hUV, n, e1, e2, e3⟩ := h
  obtain ⟨-, n', f1, f2, f3⟩ := h'
  have u0 : 0 < l U V := by have := mul_pos (t.pos hUV) hi; rwa [div_mul_cancel₀ _ hi.ne'] at this
  have a := law_cos ax h9 Φ t hS n
  have a' := law_cos ax h9 Φ t hS n'
  have p0 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) n
  have p2 := Φ.ameas_lt_two ax h9 (A := B) (B := A) (C := C) n
  have e4 : Φ.ameas ax B A C = θ := e3
  rw [e4] at p0 p2
  have g1 : Real.cos (Real.pi / 2 * θ) ^ 2 < 1 := by
    have pi0 := half_pos Real.pi_pos
    have := pow_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 p0) (by linarith [mul_lt_mul_of_pos_left p2 pi0])) 2
    rw [Real.sin_sq] at this; linarith
  have g := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 g1)
  obtain ⟨k, hk⟩ : ∃ k, k = l U' V' / l U V := ⟨_, rfl⟩
  have k1 : 1 < k := by rw [hk, one_lt_div u0]; exact lt
  have ek : l U' V' = k * l U V := by rw [hk, div_mul_cancel₀ _ u0.ne']
  rw [e3] at a
  rw [f3, show l A' B' / i = k * (l A B / i) by rw [f1, e1, ek]; ring,
    show l A' C' / i = k * (l A C / i) by rw [f2, e2, ek]; ring] at a'
  have := third_side k1 (t.pos (ncne ax n).2.1) (t.pos (ncne ax n).1) (t.pos (ncne ax n).2.2) (t.pos (ncne ax n').2.2)
    g.1 g.2 a a'
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hi] at this
  have _ := hx
  have _ := hy
  rw [ek, div_lt_div_iff₀ u0 (mul_pos (by linarith) u0)]
  linarith [mul_lt_mul_of_pos_right this u0]

/-- **The two other angles have a smaller sum when the unit is greater.** -/
theorem angles_fall {U V U' V' A B C A' B' C' : P} {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Given G (ang ax Φ) l U V x y θ A B C) (h' : Given G (ang ax Φ) l U' V' x y θ A' B' C')
    (lt : l U V < l U' V') :
    ang ax Φ A' B' C' + ang ax Φ A' C' B' < ang ax Φ A B C + ang ax Φ A C B := by
  obtain ⟨-, n', f1, f2, f3⟩ := id h'
  obtain ⟨X, Y, oX, oY, nX, eX, eY, -, a1, a2⟩ := lay_given ax h9 Φ t hi n' f3 h
  obtain ⟨-, n, e1, e2, e3⟩ := h
  have m := defect_isArea ax h9 Φ hS
  -- x lies between a and b, y between a and c
  have btw : ∀ {A X B : P}, G.Out A X B → l A X < l A B → G.Bet A X B ∧ X ≠ B := fun {A X B} o q => by
    refine ⟨?_, fun e => by rw [e] at q; exact _root_.lt_irrefl _ q⟩
    rcases o.2.2 with b | b
    · exact b
    · have s := t.add b
      by_cases e : B = X
      · rw [e]; exact betr ax _ _
      · have p := t.pos e
        have := (div_lt_div_iff_of_pos_right hi).2 q
        linarith
  obtain ⟨b1, h1⟩ := btw oX (by rw [eX, e1, f1]; exact mul_lt_mul_of_pos_left lt hx)
  obtain ⟨b2, h2⟩ := btw oY (by rw [eY, e2, f2]; exact mul_lt_mul_of_pos_left lt hy)
  have nB : ¬ G.Col Y X B' := fun k => nX (c3 ax h1 (by cb ax b1) (cll ax _ _) (by cp ax k))
  have d1 := madd ax m Y b1
  have d2 := madd ax m B' b2
  have p1 := m.pos nB
  have p2 := mnonneg m B' Y C'
  have r1 := m6 ax m A' X Y
  have r2 := m6 ax m A' B' Y
  have r3 := m6 ax m A' B' C'
  have q1 := defect_nc ax Φ nX
  have q2 := defect_nc ax Φ n'
  have aA : ang ax Φ X A' Y = θ := by rw [← ang_out ax Φ n' oX oY, f3]
  rw [a1, a2, aA] at q1
  rw [f3] at q2
  linarith [r1.2.1, r1.2.2.1, r2.1, r2.2.1, r2.2.2.1, r3.1, r3.2.1, r3.2.2.1]

/-- **Each of them becomes as small as one wants.** -/
theorem angles_vanish {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 < θ) (h2 : θ < 2) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ U V A B C, K < l U V → Given G (ang ax Φ) l U V x y θ A B C →
      ang ax Φ A B C < η ∧ ang ax Φ A C B < η := by
  obtain ⟨A0, X0, Y0, n0, e0⟩ := angle_ex ax h9 Φ t hi h0 h2
  obtain ⟨K1, f1⟩ := far_small ax h9 Φ t hS n0 hη
  obtain ⟨K2, f2⟩ := far_small ax h9 Φ t hS (A := A0) (X0 := Y0) (Y0 := X0) (fun k => n0 (by cp ax k)) hη
  refine ⟨max (K1 * i / x) (K2 * i / y), fun U V A B C hK h => ?_⟩
  obtain ⟨X, Y, oX, oY, -, eX, eY, -, a1, a2⟩ := lay_given ax h9 Φ t hi n0 e0 h
  obtain ⟨-, -, e1, e2, -⟩ := h
  have k1 := (div_lt_iff₀ hx).1 (_root_.lt_of_le_of_lt (le_max_left _ _) hK)
  have k2 := (div_lt_iff₀ hy).1 (_root_.lt_of_le_of_lt (le_max_right _ _) hK)
  constructor
  · rw [← a1]; exact f1 X Y oX oY (by rw [eX, e1, lt_div_iff₀ hi]; linarith)
  · rw [← a2]; exact f2 Y X oY oX (by rw [eY, e2, lt_div_iff₀ hi]; linarith)

/-- **No numbers answer the question**: whatever ratio ρ, or angle β, γ, one names, there is a triangle with the
given x, y, θ for which it is wrong. -/
theorem no_answer {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 < θ) (h2 : θ < 2) (ρ β γ : ℝ) :
    (∃ U V A B C, Given G (ang ax Φ) l U V x y θ A B C ∧ l B C / l U V ≠ ρ) ∧
    ∃ U V A B C, Given G (ang ax Φ) l U V x y θ A B C ∧ ang ax Φ A B C ≠ β ∧ ang ax Φ A C B ≠ γ := by
  constructor
  · obtain ⟨U, V, hUV, e⟩ := unit_ex ax h9 Φ t hi one_pos
    obtain ⟨U', V', hUV', e'⟩ := unit_ex ax h9 Φ t hi two_pos
    obtain ⟨A, B, C, g⟩ := given_exists ax h9 Φ t hi hUV hx hy h0 h2
    obtain ⟨A', B', C', g'⟩ := given_exists ax h9 Φ t hi hUV' hx hy h0 h2
    have lt := ratio_grows ax h9 Φ t hi hS hx hy g g' (by rw [e, e']; exact one_lt_two)
    by_cases k : l B C / l U V = ρ
    · exact ⟨U', V', A', B', C', g', by rw [← k]; exact lt.ne'⟩
    · exact ⟨U, V, A, B, C, g, k⟩
  · have key : ∀ δ : ℝ, 0 < δ → ∃ U V A B C, Given G (ang ax Φ) l U V x y θ A B C ∧
        ang ax Φ A B C < δ ∧ ang ax Φ A C B < δ := fun δ hδ => by
      obtain ⟨K, hK⟩ := angles_vanish ax h9 Φ t hi hS hx hy h0 h2 hδ
      obtain ⟨U, V, hUV, e⟩ := unit_ex ax h9 Φ t hi (w := max K 0 + 1) (by linarith [le_max_right K 0])
      obtain ⟨A, B, C, g⟩ := given_exists ax h9 Φ t hi hUV hx hy h0 h2
      exact ⟨U, V, A, B, C, g, hK U V A B C (by rw [e]; linarith [le_max_left K 0]) g⟩
    obtain ⟨δ, hδ, l1, l2⟩ : ∃ δ : ℝ, 0 < δ ∧ (0 < β → δ ≤ β) ∧ (0 < γ → δ ≤ γ) := by
      have one : ∀ β : ℝ, ∃ δ : ℝ, 0 < δ ∧ (0 < β → δ ≤ β) := fun β => by
        by_cases h : 0 < β
        · exact ⟨β, h, fun _ => _root_.le_refl β⟩
        · exact ⟨1, one_pos, fun k => absurd k h⟩
      obtain ⟨d1, p1, q1⟩ := one β
      obtain ⟨d2, p2, q2⟩ := one γ
      exact ⟨min d1 d2, lt_min p1 p2, fun h => (min_le_left _ _).trans (q1 h), fun h => (min_le_right _ _).trans (q2 h)⟩
    obtain ⟨U, V, A, B, C, g, b1, b2⟩ := key δ hδ
    have p1 : 0 < ang ax Φ A B C := Φ.ameas_pos ax h9 (fun k => g.2.1 (by cp ax k))
    have p2 : 0 < ang ax Φ A C B := Φ.ameas_pos ax h9 (fun k => g.2.1 (by cp ax k))
    exact ⟨U, V, A, B, C, g, fun e => by linarith [l1 (by linarith)], fun e => by linarith [l2 (by linarith)]⟩

end Solve

/-! ### In Σ the numbers are enough -/

section SigmaSolve

theorem cos_ang_inj {a b : ℝ} (a0 : 0 < a) (a2 : a < 2) (b0 : 0 < b) (b2 : b < 2)
    (h : Real.cos (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * b)) : a = b := by
  have pi0 := half_pos Real.pi_pos
  have r : ∀ {x : ℝ}, 0 < x → x < 2 → Real.pi / 2 * x ∈ Set.Icc 0 Real.pi := fun h1 h2 =>
    ⟨(mul_pos pi0 h1).le, by linarith [mul_lt_mul_of_pos_left h2 pi0]⟩
  exact mul_left_cancel₀ pi0.ne' (Real.injOn_cos (r a0 a2) (r b0 b2) h)

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} (m : IsLen G l) (hS : ¬ G.SPar)
include ax h9 m hS

/-- **The law of cosines of Σ**, for the measured angle. -/
theorem sigma_law {A B C : P} (n : ¬ G.Col A B C) :
    l B C ^ 2 = l A B ^ 2 + l A C ^ 2 - 2 * l A B * l A C * Real.cos (Real.pi / 2 * ang ax Φ B A C) := by
  obtain ⟨hAB, hAC, -⟩ := ncne ax n
  have cm : ∀ X Y : P, l X Y = l Y X := fun X Y => m.cong (ax.h1 X Y)
  obtain ⟨H, cH, p⟩ := foot_ex ax C A B
  have hCH : H ≠ C := fun e => n (by rw [← e]; exact cH)
  have side : ∀ {W}, G.Col A B W → l W C ^ 2 = l C H ^ 2 + l W H ^ 2 := fun {W} cW => by
    by_cases hW : W = H
    · rw [hW, m.self, cm C H]; ring
    have k : ¬ G.Col W H C := fun k => hCH (((per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W cW) k).resolve_left hW).symm)
    rw [sin_len ax h9 Φ m hS k (p W cW), cos_len ax h9 Φ m hS k (p W cW)]
    linear_combination -(l W C ^ 2) * Real.sin_sq_add_cos_sq (Real.pi / 2 * ang ax Φ C W H)
  have sB := side (crr ax _ _)
  have sA := side (cll ax _ _)
  by_cases hHA : H = A
  · have a : ang ax Φ B A C = 1 := ang_right ax h9 Φ (by rw [← hHA]; exact p B (crr ax _ _)) hAB.symm hAC.symm
    rw [a, mul_one, Real.cos_pi_div_two, sB, hHA, cm C A, cm B A]; ring
  have nH : ¬ G.Col A H C := fun k => n (c3 ax (Ne.symm hHA) (cll ax _ _) (by cp ax cH) k)
  have co := cos_len ax h9 Φ m hS nH (p A (cll ax _ _))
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
    have k := m.add b
    rw [sB, e, sA, cm B H, k, cm H A]
    linear_combination 2 * l A B * co
  · have o : G.Out A H B := by
      rcases cH with k | k | k
      · exact ⟨hHA, hAB.symm, Or.inr k⟩
      · exact ⟨hHA, hAB.symm, Or.inl (bs ax k)⟩
      · exact absurd k b
    have e := ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := H) (Z' := C) (fun k => n (by cp ax k)) o
      (orefl ax hAC.symm)
    have k : l B H ^ 2 = (l A B - l A H) ^ 2 := by
      rcases o.2.2 with k | k
      · have := m.add k; rw [cm B H, show l H B = l A B - l A H by linarith]
      · have := m.add k; rw [show l A B - l A H = -l B H by linarith, neg_sq]
    rw [sB, e, sA, k]
    linear_combination -2 * l A B * co

/-- **In Σ the numbers x, y, θ determine the triangle**: the ratio of the third side and the angles, for every unit. -/
theorem sigma_solved {U V U' V' A B C A' B' C' : P} {x y θ : ℝ} (h : Given G (ang ax Φ) l U V x y θ A B C)
    (h' : Given G (ang ax Φ) l U' V' x y θ A' B' C') :
    (l B C / l U V) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * Real.cos (Real.pi / 2 * θ) ∧
      l B' C' / l U' V' = l B C / l U V ∧ ang ax Φ A' B' C' = ang ax Φ A B C ∧ ang ax Φ A' C' B' = ang ax Φ A C B := by
  have cm : ∀ X Y : P, l X Y = l Y X := fun X Y => m.cong (ax.h1 X Y)
  have R : ∀ {U V A B C : P}, Given G (ang ax Φ) l U V x y θ A B C →
      (l B C / l U V) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * Real.cos (Real.pi / 2 * θ) := fun {U V A B C} h => by
    obtain ⟨hUV, n, e1, e2, e3⟩ := h
    rw [div_pow, div_eq_iff (pow_pos (m.pos hUV) 2).ne', sigma_law ax h9 Φ m hS n, e1, e2, e3]; ring
  have r : l B' C' / l U' V' = l B C / l U V := by
    refine (sq_eq_sq₀ ?_ ?_).1 ((R h').trans (R h).symm)
    · exact (div_pos (m.pos (ncne ax h'.2.1).2.2) (m.pos h'.1)).le
    · exact (div_pos (m.pos (ncne ax h.2.1).2.2) (m.pos h.1)).le
  refine ⟨R h, r, ?_⟩
  obtain ⟨hUV, n, e1, e2, -⟩ := h
  obtain ⟨hUV', n', f1, f2, -⟩ := h'
  have u0 := m.pos hUV
  have u1 := m.pos hUV'
  obtain ⟨z, hz⟩ : ∃ z, z = l B C / l U V := ⟨_, rfl⟩
  have e3 : l B C = z * l U V := by rw [hz, div_mul_cancel₀ _ u0.ne']
  have f3 : l B' C' = z * l U' V' := by rw [hz, ← r, div_mul_cancel₀ _ u1.ne']
  have z0 : 0 < z := by rw [hz]; exact div_pos (m.pos (ncne ax n).2.2) u0
  have x0 : 0 < x := by have := m.pos (ncne ax n).1; rw [e1] at this; exact pos_of_mul_pos_left this u0.le
  have y0 : 0 < y := by have := m.pos (ncne ax n).2.1; rw [e2] at this; exact pos_of_mul_pos_left this u0.le
  -- the cosine of an angle from the three sides
  have co : ∀ {A B C : P} {u a b c : ℝ}, ¬ G.Col A B C → 0 < u → l A B = a * u → l A C = b * u → l B C = c * u →
      c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (Real.pi / 2 * ang ax Φ B A C) := fun {A B C u a b c} n u0 e1 e2 e3 => by
    have := sigma_law ax h9 Φ m hS n
    rw [e1, e2, e3] at this
    exact mul_right_cancel₀ (pow_pos u0 2).ne' (by linear_combination this)
  have same : ∀ {A B C A' B' C' : P} {a b c : ℝ}, 0 < a → 0 < b → ¬ G.Col A B C → ¬ G.Col A' B' C' →
      l A B = a * l U V → l A C = b * l U V → l B C = c * l U V → l A' B' = a * l U' V' → l A' C' = b * l U' V' →
      l B' C' = c * l U' V' → ang ax Φ B' A' C' = ang ax Φ B A C :=
    fun {A B C A' B' C' a b c} a0 b0 n n' e1 e2 e3 f1 f2 f3 => by
      refine cos_ang_inj (Φ.ameas_pos ax h9 n') (Φ.ameas_lt_two ax h9 n') (Φ.ameas_pos ax h9 n) (Φ.ameas_lt_two ax h9 n) ?_
      have k1 := co n u0 e1 e2 e3
      have k2 := co n' u1 f1 f2 f3
      exact mul_left_cancel₀ (show 2 * a * b ≠ 0 by positivity) (by linear_combination k2 - k1)
  exact ⟨same x0 z0 (fun k => n (by cp ax k)) (fun k => n' (by cp ax k)) (by rw [cm, e1]) e3 e2 (by rw [cm, f1]) f3 f2,
    same y0 z0 (fun k => n (by cp ax k)) (fun k => n' (by cp ax k)) (by rw [cm, e2]) (by rw [cm, e3]) e1
      (by rw [cm, f2]) (by rw [cm, f3]) f1⟩

end SigmaSolve

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup

/-- **Bolyai, Appendix §33, III, the first half**: "Si constaret, Σ esse, nihil hoc respectu amplius incognitum
esset".  In Σ let a triangle abc be given by numbers (`Given`): uv is the unit, ab = x · uv, ac = y · uv, and θ is the
angle at a.  Then the ratio bc : uv and the angles at b and c are the same for every unit uv. -/
theorem bolyai_33_sigma (hS : ¬ G.SPar) (F : G.Frame) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs)
    (Φ : (G.planeG P0 Q0).AFrame) {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
    (hl : l = fun X Y => F.len ax X.1 Y.1) {u v u' v' a b c a' b' c' : {X : P // G.Cong X P0 X Q0}} {x y θ : ℝ}
    (h : Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c)
    (h' : Given (G.planeG P0 Q0) (ang axT Φ) l u' v' x y θ a' b' c') :
    (l b c / l u v) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * Real.cos (Real.pi / 2 * θ) ∧
      l b' c' / l u' v' = l b c / l u v ∧ ang axT Φ a' b' c' = ang axT Φ a b c ∧
        ang axT Φ a' c' b' = ang axT Φ a c b := by
  subst hl
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  exact sigma_solved axT h9 Φ (plane_isLen ax F) (fun k => hS (S_of_plane ax hup hPQ k)) h h'

include hn

/-- **Bolyai, Appendix §33, III**: "si vero constaret non esse Σ, tunc e lateribus x, y et ∠lo rectilineo ab iis
intercepto, in concreto datis manifesto in se et per se impossibile esset Δlum absolute resolvere (i. e.) a priori
determinare ∠los ceteros et rationem lateris tertii ad duo data; nisi X, Y determinentur, ad quod in concreto haberi
aliquod a oporteret, cujus A notum esset".
In a plane of S let 0 < x, 0 < y, and let θ be an angle, 0 < θ < 2R.
1. For every unit uv there are triangles abc with ab = x · uv, ac = y · uv and the angle θ at a.
2. **The numbers are not enough**: whatever ratio ρ or angles β, γ one names, there is such a triangle with
   bc : uv ≠ ρ, and one with angles at b and c other than β, γ.
3. The ratio bc : uv grows with the unit, the sum of the angles at b and c falls, and both angles become as small as
   one wants.
4. **One known case fixes the whole system** ("per unicum vero casum notum … totum systema figeretur", II): if the
   ratio bc : uv is equal for two units, or the sum of the angles, the units are equal.
5. **If A is known for one a, the triangle is solved**: with S = A^(s/a) for every length s, and x, y, z the sides
   ab, ac, bc of any triangle, α and β its angles at a and b,
   2(Z + Z⁻¹) = (X + X⁻¹)(Y + Y⁻¹) − (X − X⁻¹)(Y − Y⁻¹) cos α and
   (X − X⁻¹)(Z − Z⁻¹) cos β = (X + X⁻¹)(Z + Z⁻¹) − 2(Y + Y⁻¹). -/
theorem bolyai_33 (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs)
    (Φ : (G.planeG P0 Q0).AFrame) {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
    (hl : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) :
    (∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 < θ → θ < 2 →
      (∀ {u v}, u ≠ v → ∃ a b c, Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c) ∧
      (∀ ρ β γ : ℝ, (∃ u v a b c, Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c ∧ l b c / l u v ≠ ρ) ∧
        ∃ u v a b c, Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c ∧ ang axT Φ a b c ≠ β ∧ ang axT Φ a c b ≠ γ) ∧
      (∀ {u v u' v' a b c a' b' c'}, Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c →
        Given (G.planeG P0 Q0) (ang axT Φ) l u' v' x y θ a' b' c' →
        (l u v < l u' v' → l b c / l u v < l b' c' / l u' v' ∧
          ang axT Φ a' b' c' + ang axT Φ a' c' b' < ang axT Φ a b c + ang axT Φ a c b) ∧
        (l b c / l u v = l b' c' / l u' v' → l u v = l u' v') ∧
        (ang axT Φ a b c + ang axT Φ a c b = ang axT Φ a' b' c' + ang axT Φ a' c' b' → l u v = l u' v')) ∧
      ∀ {η : ℝ}, 0 < η → ∃ K, ∀ u v a b c, K < l u v → Given (G.planeG P0 Q0) (ang axT Φ) l u v x y θ a b c →
        ang axT Φ a b c < η ∧ ang axT Φ a c b < η) ∧
    ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M) {S : ℝ → ℝ},
      S = (fun s => Lg.bigX ax hup hn C bC hCM ^ (s / (L.amFrame ax).len ax Lg.A C)) →
      ∀ {a b c}, ¬ (G.planeG P0 Q0).Col a b c →
        2 * (S (l b c) + (S (l b c))⁻¹) = (S (l a b) + (S (l a b))⁻¹) * (S (l a c) + (S (l a c))⁻¹) -
          (S (l a b) - (S (l a b))⁻¹) * (S (l a c) - (S (l a c))⁻¹) * Real.cos (Real.pi / 2 * ang axT Φ b a c) ∧
        (S (l a b) - (S (l a b))⁻¹) * (S (l b c) - (S (l b c))⁻¹) * Real.cos (Real.pi / 2 * ang axT Φ a b c) =
          (S (l a b) + (S (l a b))⁻¹) * (S (l b c) + (S (l b c))⁻¹) - 2 * (S (l a c) + (S (l a c))⁻¹) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  subst hl
  refine ⟨fun {x y θ} hx hy h0 h2 => ⟨fun {u v} huv => given_exists axT h9 Φ t hi huv hx hy h0 h2,
    fun ρ β γ => no_answer axT h9 Φ t hi hT hx hy h0 h2 ρ β γ,
    fun {u v u' v' a b c a' b' c'} g g' => ?_, fun {η} hη => angles_vanish axT h9 Φ t hi hT hx hy h0 h2 hη⟩,
    fun Lg C bC hCA hCM S hS' a b c n => ?_⟩
  · have r1 := ratio_grows axT h9 Φ t hi hT hx hy g g'
    have r2 := ratio_grows axT h9 Φ t hi hT hx hy g' g
    have s1 := angles_fall axT h9 Φ t hi hT hx hy g g'
    have s2 := angles_fall axT h9 Φ t hi hT hx hy g' g
    refine ⟨fun lt => ⟨r1 lt, s1 lt⟩, fun e => ?_, fun e => ?_⟩
    · rcases lt_trichotomy ((L.amFrame ax).len ax u.1 v.1) ((L.amFrame ax).len ax u'.1 v'.1) with k | k | k
      · exact absurd e (r1 k).ne
      · exact k
      · exact absurd e (r2 k).ne'
    · rcases lt_trichotomy ((L.amFrame ax).len ax u.1 v.1) ((L.amFrame ax).len ax u'.1 v'.1) with k | k | k
      · exact absurd e (s1 k).ne'
      · exact k
      · exact absurd e (s2 k).ne
  · have a0 := (L.amFrame ax).len_pos ax hCA.symm
    have eS : ∀ s, S s = Real.exp (s / i) := fun s => by
      rw [hS']; beta_reduce
      rw [hX Lg bC hCA hCM, ← Real.exp_mul]
      congr 1; field_simp
    have p : ∀ s, S s + (S s)⁻¹ = 2 * Real.cosh (s / i) := fun s => by
      rw [eS, ← Real.exp_neg, Real.cosh_eq]; ring
    have q : ∀ s, S s - (S s)⁻¹ = 2 * Real.sinh (s / i) := fun s => by
      rw [eS, ← Real.exp_neg, Real.sinh_eq]; ring
    have k1 := law_cos axT h9 Φ t hT n
    have k2 := law_cos axT h9 Φ t hT (A := b) (B := a) (C := c) (fun k => n (by cp axT k))
    have cm := dcomm axT Φ t b a
    simp only [p, q]
    rw [cm] at k2
    exact ⟨by linear_combination 4 * k1, by linear_combination 4 * k2⟩

end LFrame

end Tarski
end Bolyai.Absolute
