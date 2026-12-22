import Bolyai.Uniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The curvature of any curve (§32, III)

"Quod curvaturam attinet; ea in S aut ipsius L est, aut per radium circuli, aut distantiam curvae
ad rectam ||lae ab hac recta, determinatur."  Bolyai gives neither a definition nor a proof.
Here the curvature of a curve is that of the uniform line through three of its points that run
together.

* `bend`: the number k of a plane section in the three coordinates of `Uniform.lean`;
* `Curved`: the curvature k of a uniform line: coth(r/i) for a circle, 1 for L, tanh(q/i) for a
  line at the distance q from a straight line;
* `plane_kind`, `curved_plane`: the uniform lines are the plane sections;
* `three_points`: through three different points there is just one uniform line;
* `second_diff`, `bend_limit`: three points that run together, by Rolle's theorem;
* `frenet`, `curve_bend`: the formula for the curve y = f(x);
* `curv_line`: L has the curvature 1, by Bolyai's equation of it;
* `LFrame.bolyai_32_curvature`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Plane sections, in the three coordinates of `Uniform.lean` -/

section Planes

theorem crs_lin {p q : ℝ × ℝ × ℝ} (h : crs p q = 0) (f : ℝ × ℝ × ℝ) : fm f q • p = fm f p • q := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun z => z.2.1) h
  have e3 := congrArg (fun z => z.2.2) h
  simp only [crs, Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
  ext <;> simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -f.2.1 * e3 + f.2.2 * e2
  · linear_combination -f.1 * e3 - f.2.2 * e1
  · linear_combination f.1 * e2 + f.2.1 * e1

theorem fm_smul (c : ℝ) (x y : ℝ × ℝ × ℝ) : fm x (c • y) = c * fm x y := by
  simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Three different points are not on one straight line of the three coordinates. -/
theorem chords_ne {x y z : ℝ × ℝ × ℝ} (hx : fm x x = 1) (hy : fm y y = 1) (hz : fm z z = 1) (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) : crs (y - x) (z - x) ≠ 0 := fun h => by
  have a0 : fm x (y - x) ≠ 0 := fun k => xy (fm_eq hx hy (by
    simp only [fm, Prod.fst_sub, Prod.snd_sub] at k hx ⊢; linear_combination k + hx))
  have b0 : fm x (z - x) ≠ 0 := fun k => xz (fm_eq hx hz (by
    simp only [fm, Prod.fst_sub, Prod.snd_sub] at k hx ⊢; linear_combination k + hx))
  have l := crs_lin h x
  have pp : fm (y - x) (y - x) = -2 * fm x (y - x) := by
    simp only [fm, Prod.fst_sub, Prod.snd_sub] at hx hy ⊢; linear_combination hy - hx
  have qq : fm (z - x) (z - x) = -2 * fm x (z - x) := by
    simp only [fm, Prod.fst_sub, Prod.snd_sub] at hx hz ⊢; linear_combination hz - hx
  have l1 := congrArg (fm (y - x)) l
  have l2 := congrArg (fm (z - x)) l
  rw [fm_smul, fm_smul, pp] at l1
  rw [fm_smul, fm_smul, qq, fm_comm (z - x) (y - x)] at l2
  have e1 : fm (y - x) (z - x) = -2 * fm x (z - x) := mul_left_cancel₀ a0 (by linear_combination -l1)
  have e2 : fm (y - x) (z - x) = -2 * fm x (y - x) := mul_left_cancel₀ b0 (by linear_combination l2)
  have e : fm x (z - x) = fm x (y - x) := by linarith
  rw [e] at l
  have k := smul_right_injective (ℝ × ℝ × ℝ) a0 l
  exact yz (sub_left_injective k)

/-- The number k of the plane section through x with the normal c. -/
noncomputable def bend (x c : ℝ × ℝ × ℝ) : ℝ := |dot x c| / √(dot x c ^ 2 - fm c c)

theorem bend_smul {r : ℝ} (hr : r ≠ 0) (x c : ℝ × ℝ × ℝ) : bend x (r • c) = bend x c := by
  have a : dot x (r • c) = r * dot x c := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have b : fm (r • c) (r • c) = r ^ 2 * fm c c := by
    simp only [fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [bend, a, b, show (r * dot x c) ^ 2 - r ^ 2 * fm c c = r ^ 2 * (dot x c ^ 2 - fm c c) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_mul, mul_div_mul_left _ _ (abs_pos.2 hr).ne', bend]

/-- A plane that contains x and the directions p, q has the normal p × q. -/
theorem normal_of {m p q : ℝ × ℝ × ℝ} (m0 : m ≠ 0) (hp : fm m p = 0) (hq : fm m q = 0) :
    ∃ r : ℝ, ∀ x, dot x (crs p q) = r * fm m x := by
  have s : 0 < m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 := by
    by_contra k
    have a := sq_nonneg m.1
    have b := sq_nonneg m.2.1
    have c := sq_nonneg m.2.2
    exact m0 (by
      ext
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  refine ⟨(m.1 * (crs p q).1 - m.2.1 * (crs p q).2.1 - m.2.2 * (crs p q).2.2) /
    (m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff s.ne']
  simp only [fm] at hp hq
  -- n × m = 0 for the normal n
  have c1 : -((crs p q).2.1 * m.2.2) + (crs p q).2.2 * m.2.1 = 0 := by
    simp only [crs]; linear_combination q.1 * hp - p.1 * hq
  have c2 : -((crs p q).2.2 * m.1) - (crs p q).1 * m.2.2 = 0 := by
    simp only [crs]; linear_combination -q.2.1 * hp + p.2.1 * hq
  have c3 : (crs p q).1 * m.2.1 + (crs p q).2.1 * m.1 = 0 := by
    simp only [crs]; linear_combination -q.2.2 * hp + p.2.2 * hq
  obtain ⟨n, hn⟩ : ∃ n, n = crs p q := ⟨_, rfl⟩
  rw [← hn] at c1 c2 c3 ⊢
  simp only [dot, fm]
  linear_combination (x.2.1 * m.2.2 - x.2.2 * m.2.1) * -c1 + (-(x.1 * m.2.2) - x.2.2 * m.1) * c2 +
    (x.1 * m.2.1 + x.2.1 * m.1) * c3

/-- **The number of a plane section from three of its points.** -/
theorem bend_of {m x p q : ℝ × ℝ × ℝ} {h k : ℝ} (m0 : m ≠ 0) (hp : fm m p = 0) (hq : fm m q = 0)
    (hx : fm m x = h) (c0 : crs p q ≠ 0) (k0 : 0 ≤ k) (h0 : 0 < h ^ 2 - fm m m)
    (e : k ^ 2 * (h ^ 2 - fm m m) = h ^ 2) : k = bend x (crs p q) := by
  obtain ⟨r, hr⟩ := normal_of m0 hp hq
  have a1 := hr (1, 0, 0)
  have a2 := hr (0, 1, 0)
  have a3 := hr (0, 0, 1)
  have n : crs p q = r • (m.1, -m.2.1, -m.2.2) := by
    simp only [dot, fm] at a1 a2 a3
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
  have r0 : r ≠ 0 := fun k => c0 (by rw [n, k, zero_smul])
  rw [n, bend_smul r0, bend, show dot x (m.1, -m.2.1, -m.2.2) = h by rw [← hx]; simp only [dot, fm]; ring,
    show fm (m.1, -m.2.1, -m.2.2) (m.1, -m.2.1, -m.2.2) = fm m m by simp only [fm]; ring]
  have s := Real.sqrt_pos.2 h0
  rw [eq_div_iff s.ne', ← abs_of_nonneg (mul_nonneg k0 s.le), ← sq_eq_sq_iff_abs_eq_abs, mul_pow,
    Real.sq_sqrt h0.le, e]

end Planes

/-! ### Every plane section is a uniform line -/

section Sections

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)
include ax h9 t hS

/-- **Points in one plane of the three coordinates lie on a uniform line.**  (The last part of the proof of
`uniform_kind`, for any points instead of a line that slides.) -/
theorem plane_kind {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V) {γ : ℝ → P}
    {w : ℝ × ℝ × ℝ} (w0 : w ≠ 0) {k : ℝ} (hw : ∀ s, fm w (V (γ s)) = k) {a b : ℝ} (ne : γ a ≠ γ b) :
    ∃ K, (IsCircle G K ∨ IsEquidist G K ∨ IsLLine G K) ∧ ∀ s, γ s ∈ K := by
  have zero : ∀ x : ℝ × ℝ × ℝ, x.1 = 0 → x.2.1 = 0 → x.2.2 = 0 → x = 0 := fun x a b c => by
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> assumption
  rcases lt_trichotomy (fm w w) 0 with q | q | q
  · -- a line at a constant distance: the axis ab is where the product is 0
    obtain ⟨m, hm⟩ : ∃ m, m = w.2.1 ^ 2 + w.2.2 ^ 2 := ⟨_, rfl⟩
    have q' : w.1 ^ 2 < m := by rw [hm]; simp only [fm] at q; linarith [q, sq w.1, sq w.2.1, sq w.2.2]
    have m0 : 0 < m := lt_of_le_of_lt (sq_nonneg _) q'
    have pt : ∀ ζ : ℝ, ∃ X, fm w (V X) = 0 ∧ (V X).2.2 * w.2.1 - (V X).2.1 * w.2.2 = ζ * √m := fun ζ => by
      obtain ⟨μ, hμ, μ2⟩ : ∃ μ, 0 < μ ∧ μ ^ 2 = m := ⟨√m, Real.sqrt_pos.2 m0, Real.sq_sqrt m0.le⟩
      have eμ : √m = μ := by rw [← μ2]; exact Real.sqrt_sq hμ.le
      obtain ⟨R, hR, R2⟩ : ∃ R, 0 < R ∧ R ^ 2 = m - w.1 ^ 2 :=
        ⟨√(m - w.1 ^ 2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
      obtain ⟨r, hr, r2⟩ : ∃ r, 0 < r ∧ r ^ 2 = 1 + ζ ^ 2 :=
        ⟨√(1 + ζ ^ 2), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
      obtain ⟨X, hX⟩ := M.surj (μ * r / R, (w.1 * r / R * w.2.1 - ζ * w.2.2) / μ,
        (w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) (by
          have e : ((w.1 * r / R * w.2.1 - ζ * w.2.2) / μ) ^ 2 + ((w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) ^ 2
              = (w.1 * r / R) ^ 2 + ζ ^ 2 := by
            rw [div_pow, div_pow, μ2, hm]
            rw [hm] at m0
            field_simp; ring
          simp only [fm]
          rw [← pow_two, ← pow_two, ← pow_two, sub_sub, e]
          field_simp
          rw [R2, μ2, r2]; ring) (by positivity)
      refine ⟨X, ?_, ?_⟩
      · rw [hX]; simp only [fm]
        have e : w.2.1 * ((w.1 * r / R * w.2.1 - ζ * w.2.2) / μ) +
            w.2.2 * ((w.1 * r / R * w.2.2 + ζ * w.2.1) / μ) = w.1 * r / R * (m / μ) := by
          rw [hm]; ring
        have e2 : m / μ = μ := by rw [← μ2]; field_simp
        rw [e2] at e
        linear_combination -e
      · rw [hX, eμ]
        have : (w.1 * r / R * w.2.2 + ζ * w.2.1) / μ * w.2.1 - (w.1 * r / R * w.2.1 - ζ * w.2.2) / μ * w.2.2 =
            ζ * (m / μ) := by rw [hm]; ring
        rw [this, ← μ2]; field_simp
    obtain ⟨A, a1, a2⟩ := pt 0
    obtain ⟨B, b1, b2⟩ := pt 1
    have hAB : A ≠ B := fun e => by
      rw [e, b2] at a2
      have := Real.sqrt_pos.2 m0
      linarith
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨w', T⟩ := transfer3 M M' w
    obtain ⟨eA, eB⟩ := model_axis ax Φ t M' hAB
    have z1 : w'.1 = 0 := by
      have := T A; rw [a1, eA] at this; simp only [fm] at this; linarith
    have z2 : w'.2.1 = 0 := by
      have := T B; rw [b1, eB] at this; simp only [fm, z1] at this
      have p := trig_sinh_pos ax Φ t hAB
      have : w'.2.1 * Real.sinh (d A B) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right p.ne'
    have val : ∀ X, fm w (V X) = -(w'.2.2 * (V' X).2.2) := fun X => by
      rw [T]; simp only [fm, z1, z2]; ring
    have z3 : w'.2.2 ≠ 0 := fun e => w0 (by
      have all : ∀ X, fm w (V X) = 0 := fun X => by rw [val, e]; ring
      have s2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
      have s0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
      obtain ⟨E0, h0⟩ := M.surj (1, 0, 0) (by simp [fm]) one_pos
      obtain ⟨E1, h1⟩ := M.surj (√2, 1, 0) (by simp only [fm]; linarith) s0
      obtain ⟨E2, h2⟩ := M.surj (√2, 0, 1) (by simp only [fm]; linarith) s0
      have g0 := all E0
      have g1 := all E1
      have g2 := all E2
      rw [h0] at g0
      rw [h1] at g1
      rw [h2] at g2
      simp only [fm] at g0 g1 g2
      have y0 : w.1 = 0 := by linarith
      rw [y0] at g1 g2
      exact zero w y0 (by linarith) (by linarith))
    -- the height is constant
    have co := fun s => M'.ex (γ s)
    choose ξ η hc using co
    have ht : ∀ s, η s = η 0 := fun s => by
      have a := (val (γ s)).symm.trans ((hw s).trans ((hw 0).symm.trans (val (γ 0))))
      rw [M'.coord (hc s), M'.coord (hc 0)] at a
      exact sinh_inj (mul_left_cancel₀ z3 (neg_injective a))
    obtain ⟨H0, c0, p0, -, k2⟩ := hc 0
    rcases k2 with ⟨h0, h1⟩ | h2
    · refine ⟨_, Or.inr (Or.inl ⟨A, B, N, A, A, nN, rfl⟩), fun s => ?_⟩
      obtain ⟨H, cH, p, -, r⟩ := hc s
      rw [ht s, h0] at r
      have e : γ s = H := by
        rcases r with r | r | r
        · exact r.2
        · exact absurd r.1 (_root_.lt_irrefl _)
        · exact absurd r.1 (_root_.lt_irrefl _)
      exact ⟨H, ⟨cH, p⟩, by rw [e]; exact cong_null ax.h3 ax.h4 _ _, Or.inl e⟩
    · have n0' : ¬ G.Col A B (γ 0) := by
        rcases h2 with ⟨-, ⟨_, -, q⟩, -⟩ | ⟨-, q, -⟩
        · exact q.1
        · exact q.2.1
      refine ⟨_, Or.inr (Or.inl ⟨A, B, γ 0, H0, γ 0, n0', rfl⟩), fun s => ?_⟩
      obtain ⟨H, cH, p, -, r⟩ := hc s
      rw [ht s] at r
      refine ⟨H, ⟨cH, p⟩, ?_, Or.inr ?_⟩
      · refine t.eq ?_
        rcases h2 with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rcases r with r | r | r <;>
          first
          | (exfalso; linarith [r.1])
          | rw [r.2.2, h3]
      · rcases h2 with ⟨h1, h3, -⟩ | ⟨h1, h3, -⟩ <;> rcases r with r | r | r <;>
          first
          | (exfalso; linarith [r.1])
          | exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm h3) r.2.1
          | exact ⟨N, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 h3, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 r.2.1⟩
  · -- an L-line
    have q2 : w.1 ^ 2 = w.2.1 ^ 2 + w.2.2 ^ 2 := by simp only [fm] at q; linear_combination q
    have w1 : w.1 ≠ 0 := fun e => w0 (by
      rw [e] at q2
      have a := sq_nonneg w.2.1
      have b := sq_nonneg w.2.2
      exact zero w e (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
        (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
    -- with w₁ > 0
    obtain ⟨w, p1, q, q2, k, hw⟩ : ∃ w : ℝ × ℝ × ℝ, 0 < w.1 ∧ fm w w = 0 ∧
        w.1 ^ 2 = w.2.1 ^ 2 + w.2.2 ^ 2 ∧ ∃ k, ∀ s, fm w (V (γ s)) = k := by
      rcases lt_or_gt_of_ne w1 with h | h
      · refine ⟨(-w.1, -w.2.1, -w.2.2), by simp only; linarith, ?_, by simp only; linear_combination q2,
          -k, fun s => ?_⟩
        · rw [← q]; simp only [fm]; ring
        · rw [← hw s]; simp only [fm]; ring
      · exact ⟨w, h, q, q2, k, hw⟩
    have k1 : 0 < k := by
      rw [← hw 0]
      have a := M.one (γ 0)
      have b := M.pos (γ 0)
      simp only [fm] at a ⊢
      obtain ⟨x, hx⟩ : ∃ x, x = V (γ 0) := ⟨_, rfl⟩
      rw [← hx] at a b ⊢
      by_contra h
      have h := not_lt.1 h
      have r : (w.1 * x.1) ^ 2 ≤ (w.2.1 * x.2.1 + w.2.2 * x.2.2) ^ 2 :=
        pow_le_pow_left₀ (mul_pos p1 b).le (by linarith) 2
      have e1 : x.1 ^ 2 = 1 + x.2.1 ^ 2 + x.2.2 ^ 2 := by linear_combination a
      have p2 : 0 < w.1 ^ 2 := by positivity
      rw [mul_pow, e1] at r
      have r' : w.1 ^ 2 + (w.2.1 ^ 2 + w.2.2 ^ 2) * (x.2.1 ^ 2 + x.2.2 ^ 2) ≤
          (w.2.1 * x.2.1 + w.2.2 * x.2.2) ^ 2 := by rw [← q2]; linarith
      linarith [sq_nonneg (w.2.1 * x.2.2 - w.2.2 * x.2.1)]
    -- the axis from γ(0) towards w
    obtain ⟨x, hx⟩ : ∃ x, x = V (γ 0) := ⟨_, rfl⟩
    have x1 := M.one (γ 0)
    have x2 := M.pos (γ 0)
    have x3 := hw 0
    rw [← hx] at x1 x2 x3
    obtain ⟨c, hc⟩ : ∃ c, c = 3 / (4 * k) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have ck : c * k = 3 / 4 := by rw [hc]; field_simp
    obtain ⟨B, hB⟩ := M.surj (1 / 2 * x.1 + c * w.1, 1 / 2 * x.2.1 + c * w.2.1, 1 / 2 * x.2.2 + c * w.2.2)
      (by simp only [fm] at x1 x3 q ⊢; linear_combination 1 / 4 * x1 + c * x3 + c ^ 2 * q + ck) (by positivity)
    have dB : ∀ X, Real.cosh (d X B) = 1 / 2 * Real.cosh (d X (γ 0)) + c * fm w (V X) := fun X => by
      rw [M.dist, M.dist, hB, ← hx]; simp only [fm]; ring
    have cAB : Real.cosh (d (γ 0) B) = 5 / 4 := by
      rw [dB, dself ax Φ t, Real.cosh_zero, hw]; linarith
    have hAB : γ 0 ≠ B := fun e => by
      rw [← e, dself ax Φ t, Real.cosh_zero] at cAB; norm_num at cAB
    have sAB : Real.sinh (d (γ 0) B) = 3 / 4 := by
      have p := trig_sinh_pos ax Φ t hAB
      have a := Real.cosh_sq (d (γ 0) B)
      rw [cAB] at a
      exact (pow_left_inj₀ p.le (by norm_num) two_ne_zero).1 (by linarith)
    obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨eA, eB⟩ := model_axis ax Φ t M' hAB
    rw [cAB, sAB] at eB
    refine ⟨_, Or.inr (Or.inr ⟨γ 0, B, hAB, rfl⟩), fun s => ?_⟩
    refine (model_L ax h9 Φ t hS M' hAB (γ s)).2 ?_
    have a := dB (γ s)
    rw [M'.dist, M'.dist, eA, eB, hw s, ck] at a
    simp only [fm] at a
    linarith
  · -- a circle
    obtain ⟨r, hr, r2⟩ : ∃ r, 0 < r ∧ r ^ 2 = fm w w := ⟨√(fm w w), Real.sqrt_pos.2 q, Real.sq_sqrt q.le⟩
    have w1 : w.1 ≠ 0 := fun e => by
      simp only [fm, e] at q; linarith [mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * w.1 := by
      rcases lt_or_gt_of_ne w1 with h | h
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, by linarith⟩
    obtain ⟨O, hO⟩ := M.surj (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) (by
      have : fm (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) (σ * w.1 / r, σ * w.2.1 / r, σ * w.2.2 / r) =
          σ ^ 2 * fm w w / r ^ 2 := by simp only [fm]; ring
      rw [this, s1, ← r2]; field_simp) (div_pos s2 hr)
    have e : ∀ s, Real.cosh (d O (γ s)) = σ / r * k := fun s => by
      rw [M.dist, hO, ← hw s]; simp only [fm]; ring
    have e' : ∀ s, G.Cong O (γ s) O (γ 0) := fun s =>
      t.eq (d_eq_of_cosh ax Φ t (by rw [e, e]))
    refine ⟨_, Or.inl ⟨O, γ 0, fun h => ?_, rfl⟩, e'⟩
    have z : ∀ s, γ s = O := fun s => by
      have := e' s; rw [h] at this; exact (ax.h3 _ _ _ this).symm
    exact ne ((z a).trans (z b).symm)

omit ax h9 t hS in
/-- A linear function of the coordinates in any other coordinates, with its square. -/
theorem transfer4 {A B N A' B' N' : P} {V V' : P → ℝ × ℝ × ℝ} (M : Model G d A B N V)
    (M' : Model G d A' B' N' V') (w : ℝ × ℝ × ℝ) :
    ∃ w', (∀ X, fm w (V X) = fm w' (V' X)) ∧ fm w w = fm w' w' := by
  have s2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨E0, h0⟩ := M.surj (1, 0, 0) (by simp [fm]) one_pos
  obtain ⟨E1, h1⟩ := M.surj (√2, 1, 0) (by simp only [fm]; linarith) s0
  obtain ⟨E2, h2⟩ := M.surj (√2, 0, 1) (by simp only [fm]; linarith) s0
  obtain ⟨α, hα⟩ : ∃ α, α = w.1 - √2 * w.2.1 - √2 * w.2.2 := ⟨_, rfl⟩
  have a : ∀ E X, fm (V E) (V X) = fm (V' E) (V' X) := fun E X => by rw [← M.dist, ← M'.dist]
  have ew : w = α • V E0 + w.2.1 • V E1 + w.2.2 • V E2 := by
    rw [h0, h1, h2, hα]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have lin : ∀ x y z u : ℝ × ℝ × ℝ, fm (α • x + w.2.1 • y + w.2.2 • z) u =
      α * fm x u + w.2.1 * fm y u + w.2.2 * fm z u := fun x y z u => by
    simp only [fm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have key : ∀ X, fm w (V X) = fm (α • V' E0 + w.2.1 • V' E1 + w.2.2 • V' E2) (V' X) := fun X => by
    rw [lin, ← a, ← a, ← a, ← lin, ← ew]
  refine ⟨_, key, ?_⟩
  have e1 : fm w w = α * fm w (V E0) + w.2.1 * fm w (V E1) + w.2.2 * fm w (V E2) := by
    rw [fm_comm w (V E0), fm_comm w (V E1), fm_comm w (V E2), ← lin, ← ew]
  rw [e1, lin, fm_comm (V' E0), fm_comm (V' E1), fm_comm (V' E2), ← key, ← key, ← key]

/-- **The curvature k of a uniform line** ("aut ipsius L est, aut per radium circuli, aut distantiam curvae ad
rectam ||lae ab hac recta, determinatur"), with distances measured by i: coth r for the circle of radius r,
1 for L, tanh q for the line at the distance q from a straight line; for q = 0 it is the straight line. -/
def Curved (T : Tarski P) (d : P → P → ℝ) (K : Set P) (k : ℝ) : Prop :=
  (∃ O R, R ≠ O ∧ K = {X | T.Cong O X O R} ∧ k = Real.cosh (d O R) / Real.sinh (d O R)) ∨
  (IsLLine T K ∧ k = 1) ∨
  (∃ A B N U W, ¬ T.Col A B N ∧ K = {X | ∃ H, IsFoot T A B H X ∧ T.Cong H X U W ∧ (X = H ∨ T.OS A B N X)} ∧
    k = Real.sinh (d U W) / Real.cosh (d U W))

omit ax h9 t hS in
theorem curved_of_kind {K : Set P} (h : IsCircle G K ∨ IsEquidist G K ∨ IsLLine G K) :
    ∃ k, Curved G d K k := by
  rcases h with ⟨O, R, h, e⟩ | ⟨A, B, N, U, W, n, e⟩ | h
  · exact ⟨_, Or.inl ⟨O, R, h, e, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inr ⟨A, B, N, U, W, n, e, rfl⟩)⟩
  · exact ⟨1, Or.inr (Or.inl ⟨h, rfl⟩)⟩

/-- **A uniform line is the whole section of a plane**, and the plane gives its curvature. -/
theorem curved_plane {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V) {K : Set P} {k : ℝ}
    (c : Curved G d K k) : ∃ m h, m ≠ 0 ∧ 0 ≤ k ∧ 0 < h ^ 2 - fm m m ∧ k ^ 2 * (h ^ 2 - fm m m) = h ^ 2 ∧
      ∀ X, X ∈ K ↔ fm m (V X) = h := by
  have nz : ∀ {m : ℝ × ℝ × ℝ} {h : ℝ}, 0 < h ^ 2 - fm m m → k ^ 2 * (h ^ 2 - fm m m) = h ^ 2 →
      (∃ X, X ∈ K) → (∀ X, X ∈ K ↔ fm m (V X) = h) → m ≠ 0 := fun {m h} h0 _ ⟨X, hX⟩ H e => by
    have := (H X).1 hX
    rw [e] at this h0
    simp only [fm, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero] at this h0
    rw [← this] at h0; norm_num at h0
  rcases c with ⟨O, R, hR, rfl, hk⟩ | ⟨⟨A, B, hAB, rfl⟩, hk⟩ | ⟨A, B, N, U, W, n, rfl, hk⟩
  · have s := trig_sinh_pos ax Φ t hR.symm
    have cs := Real.cosh_sq (d O R)
    have h0 : 0 < Real.cosh (d O R) ^ 2 - fm (V O) (V O) := by rw [M.one, cs]; nlinarith
    have e0 : k ^ 2 * (Real.cosh (d O R) ^ 2 - fm (V O) (V O)) = Real.cosh (d O R) ^ 2 := by
      rw [M.one, show Real.cosh (d O R) ^ 2 - 1 = Real.sinh (d O R) ^ 2 by rw [cs]; ring, hk]; field_simp
    have H : ∀ X, X ∈ {X | G.Cong O X O R} ↔ fm (V O) (V X) = Real.cosh (d O R) := fun X => by
      rw [← M.dist]
      exact ⟨fun h => by rw [t.cong h], fun h => t.eq (d_eq_of_cosh ax Φ t h)⟩
    exact ⟨V O, _, nz h0 e0 ⟨R, cong_refl ax.h1 ax.h2 _ _⟩ H,
      by rw [hk]; exact (div_pos (Real.cosh_pos _) s).le, h0, e0, H⟩
  · obtain ⟨N, nN⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB
    obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS nN
    obtain ⟨w, T, q⟩ := transfer4 M' M (1, 1, 0)
    have q0 : fm w w = 0 := by rw [← q]; simp [fm]
    have h0 : 0 < (1:ℝ) ^ 2 - fm w w := by rw [q0]; norm_num
    have e0 : k ^ 2 * ((1:ℝ) ^ 2 - fm w w) = 1 ^ 2 := by rw [q0, hk]; norm_num
    have H : ∀ X, X ∈ {X | G.FSurf A B X} ↔ fm w (V X) = 1 := fun X => by
      change G.FSurf A B X ↔ _
      rw [← T, model_L ax h9 Φ t hS M' hAB]; simp only [fm]
      constructor <;> intro h <;> linarith
    exact ⟨w, 1, nz h0 e0 ⟨A, Or.inl rfl⟩ H, by rw [hk]; exact zero_le_one, h0, e0, H⟩
  · obtain ⟨V', M'⟩ := model_exists ax h9 Φ t hS n
    obtain ⟨w, T, q⟩ := transfer4 M' M (0, 0, -1)
    have q0 : fm w w = -1 := by rw [← q]; simp [fm]
    have u0 := dnn ax Φ t U W
    have s0 : 0 ≤ Real.sinh (d U W) := by
      rcases eq_or_lt_of_le u0 with e | e
      · rw [← e, Real.sinh_zero]
      · exact (LFrame.sinh_pos_of_pos e).le
    have cp := Real.cosh_pos (d U W)
    have cs := Real.cosh_sq (d U W)
    have h0 : 0 < Real.sinh (d U W) ^ 2 - fm w w := by rw [q0]; linarith [sq_nonneg (Real.sinh (d U W))]
    have e0 : k ^ 2 * (Real.sinh (d U W) ^ 2 - fm w w) = Real.sinh (d U W) ^ 2 := by
      rw [q0, sub_neg_eq_add, ← cs, hk]; field_simp
    have H : ∀ X, X ∈ {X | ∃ H, IsFoot G A B H X ∧ G.Cong H X U W ∧ (X = H ∨ G.OS A B N X)} ↔
        fm w (V X) = Real.sinh (d U W) := fun X => by
      obtain ⟨ξ, η, co⟩ := M'.ex X
      have e1 := M'.coord co
      rw [← T, e1, show fm (0, 0, -1) (Real.cosh η * Real.cosh ξ, Real.cosh η * Real.sinh ξ,
        Real.sinh η) = Real.sinh η by simp only [fm]; ring]
      obtain ⟨H, cH, p, hξ, hη⟩ := co
      constructor
      · rintro ⟨H', ⟨c', p'⟩, e, o⟩
        have hH : H = H' := foot_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH p c' p'
        subst hH
        have co' : HasCoord G d A B N X ξ (d H X) := ⟨H, cH, p, hξ, by
          by_cases h : X = H
          · exact Or.inl ⟨by rw [← h, dself ax Φ t], h⟩
          · exact Or.inr (Or.inl ⟨t.pos (Ne.symm h), o.resolve_left h, rfl⟩)⟩
        have e2 := congrArg (fun z => z.2.2) (e1.symm.trans (M'.coord co'))
        simp only at e2
        rw [e2, t.cong e]
      · intro e
        have e := sinh_inj e
        refine ⟨H, ⟨cH, p⟩, t.eq ?_, ?_⟩
        · rcases hη with ⟨a, b⟩ | ⟨-, -, b⟩ | ⟨a, -, -⟩
          · rw [← e, a, b, dself ax Φ t]
          · rw [b, e]
          · linarith
        · rcases hη with ⟨a, b⟩ | ⟨-, b, -⟩ | ⟨a, -, -⟩
          · exact Or.inl b
          · exact Or.inr b
          · linarith
    have mem : ∃ X, X ∈ {X | ∃ H, IsFoot G A B H X ∧ G.Cong H X U W ∧ (X = H ∨ G.OS A B N X)} := by
      obtain ⟨X, hX⟩ := coord_surj ax Φ t n 0 (d U W)
      refine ⟨X, (H X).2 ?_⟩
      rw [← T, M'.coord hX]; simp only [fm]; ring
    exact ⟨w, _, nz h0 e0 mem H, by rw [hk]; exact div_nonneg s0 cp.le, h0, e0, H⟩

/-- **Through three different points there is just one uniform line**, and its curvature is that of their plane. -/
theorem three_points {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V) {X Y Z : P}
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) : ∃ K, Curved G d K (bend (V X) (crs (V Y - V X) (V Z - V X))) ∧
      X ∈ K ∧ Y ∈ K ∧ Z ∈ K ∧ ∀ {K' k'}, Curved G d K' k' → X ∈ K' → Y ∈ K' → Z ∈ K' →
        K' = K ∧ k' = bend (V X) (crs (V Y - V X) (V Z - V X)) := by
  have inj : ∀ {X Y : P}, X ≠ Y → V X ≠ V Y := fun {X Y} h e => by
    have a := M.dist X Y
    rw [e, M.one] at a
    linarith [one_lt_cosh (t.pos h)]
  have c0 := chords_ne (M.one X) (M.one Y) (M.one Z) (inj xy) (inj xz) (inj yz)
  have sub3 : ∀ m x y : ℝ × ℝ × ℝ, fm m (y - x) = fm m y - fm m x := fun m x y => by
    simp only [fm, Prod.fst_sub, Prod.snd_sub]; ring
  -- the number of any uniform line through the three points
  have num : ∀ {K k}, Curved G d K k → X ∈ K → Y ∈ K → Z ∈ K →
      k = bend (V X) (crs (V Y - V X) (V Z - V X)) ∧
      ∀ W, W ∈ K ↔ dot (V W) (crs (V Y - V X) (V Z - V X)) = dot (V X) (crs (V Y - V X) (V Z - V X)) := by
    intro K k c hX hY hZ
    obtain ⟨m, h, m0, k0, h0, e, H⟩ := curved_plane ax h9 Φ t hS M c
    have x1 := (H X).1 hX
    have p : fm m (V Y - V X) = 0 := by rw [sub3, (H Y).1 hY, x1, sub_self]
    have q : fm m (V Z - V X) = 0 := by rw [sub3, (H Z).1 hZ, x1, sub_self]
    refine ⟨bend_of m0 p q x1 c0 k0 h0 e, fun W => ?_⟩
    obtain ⟨r, hr⟩ := normal_of m0 p q
    have r0 : r ≠ 0 := fun k => c0 (by
      have a := fun x => (hr x).trans (by rw [k, zero_mul])
      have a1 := a (1, 0, 0)
      have a2 := a (0, 1, 0)
      have a3 := a (0, 0, 1)
      simp only [dot] at a1 a2 a3
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith)
    rw [H, hr, hr, x1, mul_right_inj' r0]
  obtain ⟨n, hn⟩ : ∃ n, n = crs (V Y - V X) (V Z - V X) := ⟨_, rfl⟩
  have fl : ∀ x, fm (n.1, -n.2.1, -n.2.2) x = dot x n := fun x => by simp only [fm, dot]; ring
  have o1 : dot (V Y) n = dot (V X) n := by
    rw [hn]; simp only [dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
  have o2 : dot (V Z) n = dot (V X) n := by
    rw [hn]; simp only [dot, crs, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨K, kind, hK⟩ := plane_kind ax h9 Φ t hS M (γ := fun s => if s = 0 then X else if s = 1 then Y else Z)
    (w := (n.1, -n.2.1, -n.2.2)) (fun e => c0 (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun z => z.2.1) e
      have e3 := congrArg (fun z => z.2.2) e
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2 e3
      rw [← hn]; ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> assumption))
    (k := dot (V X) n) (fun s => by
      rw [fl]; split
      · rfl
      · split
        · exact o1
        · exact o2) (a := 0) (b := 1) (by simpa using xy)
  have hX : X ∈ K := by simpa using hK 0
  have hY : Y ∈ K := by simpa using hK 1
  have hZ : Z ∈ K := by simpa using hK 2
  obtain ⟨k, c⟩ := curved_of_kind (d := d) kind
  obtain ⟨e, H⟩ := num c hX hY hZ
  refine ⟨K, by rw [← e]; exact c, hX, hY, hZ, fun {K' k'} c' h1 h2 h3 => ?_⟩
  obtain ⟨e', H'⟩ := num c' h1 h2 h3
  exact ⟨Set.ext fun W => (H' W).trans (H W).symm, e'⟩

end Sections

/-! ### Three points of a curve that run together -/

section Second

open Filter Topology

theorem Slope.deriv {f : ℝ → ℝ} {x D : ℝ} (h : Slope f x D) : HasDerivAt f D x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine h.congr fun u => ?_
  rw [smul_eq_mul]; ring

/-- The first and the second differences of g from three points r < s < u: they are values of g′ and ½g″. -/
theorem second_diff {g g1 g2 : ℝ → ℝ} {r s u : ℝ} (rs : r < s) (su : s < u)
    (h1 : ∀ x, r ≤ x → x ≤ u → HasDerivAt g (g1 x) x) (h2 : ∀ x, r ≤ x → x ≤ u → HasDerivAt g1 (g2 x) x) :
    (∃ ξ, r ≤ ξ ∧ ξ ≤ u ∧ g s - g r = (s - r) * g1 ξ) ∧
    ∃ ξ, r ≤ ξ ∧ ξ ≤ u ∧ (g u - g r) * (s - r) - (g s - g r) * (u - r) =
      (s - r) * (u - r) * (u - s) * (1 / 2 * g2 ξ) := by
  have a0 : s - r ≠ 0 := by linarith
  have c0 : u - r ≠ 0 := by linarith
  constructor
  · obtain ⟨ξ, m, e⟩ := exists_hasDerivAt_eq_slope g g1 rs
      (fun x hx => (h1 x hx.1 (hx.2.trans su.le)).continuousAt.continuousWithinAt)
      (fun x hx => h1 x hx.1.le (hx.2.le.trans su.le))
    exact ⟨ξ, m.1.le, m.2.le.trans su.le, by rw [e]; field_simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (g s - g r) / (s - r) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ((g u - g r) * (s - r) - (g s - g r) * (u - r)) / ((s - r) * (u - r) * (u - s)) :=
    ⟨_, rfl⟩
  have eA : A * (s - r) = g s - g r := by rw [hA]; field_simp
  have eD : D * ((s - r) * (u - r) * (u - s)) = (g u - g r) * (s - r) - (g s - g r) * (u - r) := by
    rw [hD]; field_simp
  have d1 : ∀ x, r ≤ x → x ≤ u → HasDerivAt (fun x => g x - A * (x - r) - D * ((x - r) * (x - s)))
      (g1 x - A - D * (2 * x - r - s)) x := fun x x0 x1 => by
    have p := (hasDerivAt_id x).sub_const r
    have q := (hasDerivAt_id x).sub_const s
    exact (((h1 x x0 x1).sub (p.const_mul A)).sub ((p.mul q).const_mul D)).congr_deriv (by simp only [id]; ring)
  have d2 : ∀ x, r ≤ x → x ≤ u → HasDerivAt (fun x => g1 x - A - D * (2 * x - r - s)) (g2 x - 2 * D) x :=
    fun x x0 x1 => (((h2 x x0 x1).sub_const A).sub
      (((((hasDerivAt_id x).const_mul 2).sub_const r).sub_const s).const_mul D)).congr_deriv (by ring)
  have z2 : g s - A * (s - r) - D * ((s - r) * (s - s)) = g r - A * (r - r) - D * ((r - r) * (r - s)) := by
    linear_combination -eA
  have z3 : g u - A * (u - r) - D * ((u - r) * (u - s)) = g s - A * (s - r) - D * ((s - r) * (s - s)) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination -eD + (r - u) * eA + (s - r) * eA
  obtain ⟨x1, m1, e1⟩ := exists_hasDerivAt_eq_zero rs
    (fun x hx => (d1 x hx.1 (hx.2.trans su.le)).continuousAt.continuousWithinAt) z2.symm
    (fun x hx => d1 x hx.1.le (hx.2.le.trans su.le))
  obtain ⟨x2, m2, e2⟩ := exists_hasDerivAt_eq_zero su
    (fun x hx => (d1 x (rs.le.trans hx.1) hx.2).continuousAt.continuousWithinAt) z3.symm
    (fun x hx => d1 x (rs.le.trans hx.1.le) hx.2.le)
  obtain ⟨ξ, m, e⟩ := exists_hasDerivAt_eq_zero (m1.2.trans m2.1)
    (fun x hx => (d2 x (m1.1.le.trans hx.1) (hx.2.trans m2.2.le)).continuousAt.continuousWithinAt)
    (e1.trans e2.symm) (fun x hx => d2 x (m1.1.le.trans hx.1.le) (hx.2.le.trans m2.2.le))
  refine ⟨ξ, m1.1.le.trans m.1.le, m.2.le.trans m2.2.le, ?_⟩
  linear_combination (-1 : ℝ) * eD - ((s - r) * (u - r) * (u - s) / 2) * e

theorem bend_cont {x p q : ℝ × ℝ × ℝ} (h : 0 < dot x (crs p q) ^ 2 - fm (crs p q) (crs p q)) :
    ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => bend w.1 (crs w.2.1 w.2.2)) (x, p, q) := by
  have s := (Real.sqrt_pos.2 h).ne'
  have a : ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot w.1 (crs w.2.1 w.2.2))
      (x, p, q) := by simp only [dot, crs]; fun_prop
  have b : ContinuousAt (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      fm (crs w.2.1 w.2.2) (crs w.2.1 w.2.2)) (x, p, q) := by simp only [fm, crs]; fun_prop
  exact a.abs.div (Real.continuous_sqrt.continuousAt.comp ((a.pow 2).sub b)) s

/-- Two chords from the first and the second differences. -/
theorem crs_diff {p q P Q : ℝ × ℝ × ℝ} {α β D : ℝ} (a0 : α ≠ 0) (hp : p = α • P)
    (h1 : q.1 * α - p.1 * β = D * Q.1) (h2 : q.2.1 * α - p.2.1 * β = D * Q.2.1)
    (h3 : q.2.2 * α - p.2.2 * β = D * Q.2.2) : crs p q = D • crs P Q := by
  have t1 : p.1 = α * P.1 := by rw [hp]; rfl
  have t2 : p.2.1 = α * P.2.1 := by rw [hp]; rfl
  have t3 : p.2.2 = α * P.2.2 := by rw [hp]; rfl
  rw [t1] at h1
  rw [t2] at h2
  rw [t3] at h3
  ext <;> simp only [crs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> refine mul_left_cancel₀ a0 ?_
  · rw [t2, t3]; linear_combination α * P.2.1 * h3 - α * P.2.2 * h2
  · rw [t1, t3]; linear_combination α * P.2.2 * h1 - α * P.1 * h3
  · rw [t1, t2]; linear_combination α * P.1 * h2 - α * P.2.1 * h1

/-- The first two derivatives of (c cosh ξ, c sinh ξ, s), with c = cosh η, s = sinh η. -/
theorem frenet {C S c s p q j : ℝ} (A : C ^ 2 = S ^ 2 + 1) (B : c ^ 2 = s ^ 2 + 1) {v v1 v2 : ℝ × ℝ × ℝ}
    (hv : v = (c * C, c * S, s)) (h1 : v1 = (s * p * C + c * (S * j), s * p * S + c * (C * j), c * p))
    (h2 : v2 = (c * p ^ 2 * C + s * q * C + 2 * s * p * S * j + c * C * j ^ 2,
      c * p ^ 2 * S + s * q * S + 2 * s * p * C * j + c * S * j ^ 2, s * p ^ 2 + c * q)) :
    dot v (crs v1 v2) = c * q * j - 2 * s * p ^ 2 * j - s * c ^ 2 * j ^ 3 ∧
    dot v (crs v1 v2) ^ 2 - fm (crs v1 v2) (crs v1 v2) = (p ^ 2 + c ^ 2 * j ^ 2) ^ 3 := by
  have d : dot v (crs v1 v2) = c * q * j - 2 * s * p ^ 2 * j - s * c ^ 2 * j ^ 3 := by
    rw [hv, h1, h2]; simp only [dot, crs]
    linear_combination j * (-2 * p ^ 2 * c ^ 2 * s + 2 * p ^ 2 * s ^ 3 + q * c ^ 3 - q * c * s ^ 2 -
      c ^ 2 * j ^ 2 * s) * A - j * (2 * p ^ 2 * s - q * c) * B
  have f11 : fm v1 v1 = -(p ^ 2 + c ^ 2 * j ^ 2) := by
    rw [h1]; simp only [fm]
    linear_combination (p * s - c * j) * (p * s + c * j) * A - p ^ 2 * B
  have f12 : fm v1 v2 = -(p * q + c * s * p * j ^ 2) := by
    rw [h1, h2]; simp only [fm]
    linear_combination p * s * (p ^ 2 * c + q * s - c * j ^ 2) * A - p * q * B
  have f22 : fm v2 v2 = p ^ 4 - 2 * p ^ 2 * j ^ 2 * s ^ 2 + 2 * p ^ 2 * j ^ 2 - q ^ 2 + 2 * q * c * j ^ 2 * s +
      j ^ 4 * s ^ 2 + j ^ 4 := by
    rw [h2]; simp only [fm]
    linear_combination -(-(p ^ 2 * c) + 2 * p * j * s - q * s - c * j ^ 2) *
      (p ^ 2 * c + 2 * p * j * s + q * s + c * j ^ 2) * A + (p ^ 2 - q + j ^ 2) * (p ^ 2 + q + j ^ 2) * B
  refine ⟨d, ?_⟩
  have k := fm_sq v1 v2
  rw [f11, f12, f22] at k
  rw [d]; simp only [fm]
  linear_combination -k - j ^ 2 * (p ^ 2 + c ^ 2 * j ^ 2) * (2 * p ^ 2 + c ^ 2 * j ^ 2 + j ^ 2) * B

/-- The two chords from r to s and to u, by values of the derivatives between r and u. -/
theorem chords_mean {v v1 v2 : ℝ → ℝ × ℝ × ℝ} {r s u : ℝ} (rs : r < s) (su : s < u)
    (h1 : ∀ x, r ≤ x → x ≤ u → HasDerivAt (fun r => (v r).1) (v1 x).1 x ∧
      HasDerivAt (fun r => (v r).2.1) (v1 x).2.1 x ∧ HasDerivAt (fun r => (v r).2.2) (v1 x).2.2 x)
    (h2 : ∀ x, r ≤ x → x ≤ u → HasDerivAt (fun r => (v1 r).1) (v2 x).1 x ∧
      HasDerivAt (fun r => (v1 r).2.1) (v2 x).2.1 x ∧ HasDerivAt (fun r => (v1 r).2.2) (v2 x).2.2 x) :
    ∃ (D ξ1 ξ2 ξ3 ζ1 ζ2 ζ3 : ℝ), D ≠ 0 ∧ (r ≤ ξ1 ∧ ξ1 ≤ u) ∧ (r ≤ ξ2 ∧ ξ2 ≤ u) ∧ (r ≤ ξ3 ∧ ξ3 ≤ u) ∧
      (r ≤ ζ1 ∧ ζ1 ≤ u) ∧ (r ≤ ζ2 ∧ ζ2 ≤ u) ∧ (r ≤ ζ3 ∧ ζ3 ≤ u) ∧
      crs (v s - v r) (v u - v r) = D • crs ((v1 ξ1).1, (v1 ξ2).2.1, (v1 ξ3).2.2)
        (1 / 2 * (v2 ζ1).1, 1 / 2 * (v2 ζ2).2.1, 1 / 2 * (v2 ζ3).2.2) := by
  obtain ⟨⟨ξ1, l1, r1, e1⟩, ζ1, m1, n1, f1⟩ := second_diff (g := fun r => (v r).1) (g1 := fun r => (v1 r).1)
    (g2 := fun r => (v2 r).1) rs su (fun x x0 x1 => (h1 x x0 x1).1) (fun x x0 x1 => (h2 x x0 x1).1)
  obtain ⟨⟨ξ2, l2, r2, e2⟩, ζ2, m2, n2, f2⟩ := second_diff (g := fun r => (v r).2.1) (g1 := fun r => (v1 r).2.1)
    (g2 := fun r => (v2 r).2.1) rs su (fun x x0 x1 => (h1 x x0 x1).2.1) (fun x x0 x1 => (h2 x x0 x1).2.1)
  obtain ⟨⟨ξ3, l3, r3, e3⟩, ζ3, m3, n3, f3⟩ := second_diff (g := fun r => (v r).2.2) (g1 := fun r => (v1 r).2.2)
    (g2 := fun r => (v2 r).2.2) rs su (fun x x0 x1 => (h1 x x0 x1).2.2) (fun x x0 x1 => (h2 x x0 x1).2.2)
  have a0 : s - r ≠ 0 := by linarith
  refine ⟨(s - r) * (u - r) * (u - s), ξ1, ξ2, ξ3, ζ1, ζ2, ζ3, mul_ne_zero (mul_ne_zero a0 (by linarith))
    (by linarith), ⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, ⟨m3, n3⟩, ?_⟩
  refine crs_diff (β := u - r) a0 ?_ f1 f2 f3
  ext
  · exact e1
  · exact e2
  · exact e3

theorem dist3 {y z : ℝ × ℝ × ℝ} {η : ℝ} : dist y z < η ↔ dist y.1 z.1 < η ∧ dist y.2.1 z.2.1 < η ∧
    dist y.2.2 z.2.2 < η := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]

theorem bend_near {x p q : ℝ × ℝ × ℝ} (h : 0 < dot x (crs p q) ^ 2 - fm (crs p q) (crs p q)) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ y P Q : ℝ × ℝ × ℝ, dist y x < η → dist P p < η →
      dist Q ((1 / 2 : ℝ) • q) < η → |bend y (crs P Q) - bend x (crs p q)| < ε := by
  have half : crs p ((1 / 2 : ℝ) • q) = (1 / 2 : ℝ) • crs p q := by
    ext <;> simp only [crs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have p' : 0 < dot x (crs p ((1 / 2 : ℝ) • q)) ^ 2 - fm (crs p ((1 / 2 : ℝ) • q)) (crs p ((1 / 2 : ℝ) • q)) := by
    rw [half]
    have : dot x ((1 / 2 : ℝ) • crs p q) ^ 2 - fm ((1 / 2 : ℝ) • crs p q) ((1 / 2 : ℝ) • crs p q) =
        1 / 4 * (dot x (crs p q) ^ 2 - fm (crs p q) (crs p q)) := by
      simp only [dot, fm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; linarith
  obtain ⟨η, η0, H⟩ := Metric.continuousAt_iff.1 (bend_cont p') ε hε
  refine ⟨η, η0, fun y P Q hy hP hQ => ?_⟩
  have k := H (x := (y, P, Q)) (max_lt hy (max_lt hP hQ))
  rwa [half, bend_smul (by norm_num), Real.dist_eq] at k

/-- **The limit of the plane through three points that run together**: it is given by g′ and g″. -/
theorem bend_limit {v v1 v2 : ℝ → ℝ × ℝ × ℝ} {a b x : ℝ}
    (h1 : ∀ r, a ≤ r → r ≤ b → HasDerivAt (fun r => (v r).1) (v1 r).1 r ∧
      HasDerivAt (fun r => (v r).2.1) (v1 r).2.1 r ∧ HasDerivAt (fun r => (v r).2.2) (v1 r).2.2 r)
    (h2 : ∀ r, a ≤ r → r ≤ b → HasDerivAt (fun r => (v1 r).1) (v2 r).1 r ∧
      HasDerivAt (fun r => (v1 r).2.1) (v2 r).2.1 r ∧ HasDerivAt (fun r => (v1 r).2.2) (v2 r).2.2 r)
    (c0 : ContinuousAt v x) (c1 : ContinuousAt v1 x) (c2 : ContinuousAt v2 x)
    (p : 0 < dot (v x) (crs (v1 x) (v2 x)) ^ 2 - fm (crs (v1 x) (v2 x)) (crs (v1 x) (v2 x)))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
      |bend (v r) (crs (v s - v r) (v u - v r)) - bend (v x) (crs (v1 x) (v2 x))| < ε := by
  obtain ⟨η, η0, H⟩ := bend_near p hε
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
  rw [key, bend_smul D0]
  have q1 := fun {ξ} (h : r ≤ ξ ∧ ξ ≤ u) => dist3.1 (H1 (near h).2.1)
  have q2 := fun {ξ} (h : r ≤ ξ ∧ ξ ≤ u) => dist3.1 (H2 (near h).2.2)
  refine H _ _ _ (H0 (near ⟨le_rfl, (rs.trans su).le⟩).1) (dist3.2 ⟨(q1 a1).1, (q1 a2).2.1, (q1 a3).2.2⟩)
    (dist3.2 ⟨(q2 b1).1, (q2 b2).2.1, (q2 b3).2.2⟩)

/-- **The formula**, for the coordinates of the point at the height f(x) over the abscissa x. -/
theorem curve_bend {f f' f'' : ℝ → ℝ} {i a b x : ℝ} (hi : 0 < i) (ax' : a ≤ x) (xb : x ≤ b)
    (h1 : ∀ r, a ≤ r → r ≤ b → HasDerivAt f (f' r) r) (h2 : ∀ r, a ≤ r → r ≤ b → HasDerivAt f' (f'' r) r)
    (c2 : ContinuousAt f'' x) {v : ℝ → ℝ × ℝ × ℝ} (hv : v = fun r => (Real.cosh (f r / i) * Real.cosh (r / i),
      Real.cosh (f r / i) * Real.sinh (r / i), Real.sinh (f r / i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
      |bend (v r) (crs (v s - v r) (v u - v r)) - |Real.sinh (f x / i) * (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2) -
        i * Real.cosh (f x / i) * f'' x| / √((f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3)| < ε := by
  obtain ⟨v1, e1⟩ : ∃ v1 : ℝ → ℝ × ℝ × ℝ, v1 = fun r =>
      (Real.sinh (f r / i) * (f' r / i) * Real.cosh (r / i) + Real.cosh (f r / i) * (Real.sinh (r / i) * (1 / i)),
       Real.sinh (f r / i) * (f' r / i) * Real.sinh (r / i) + Real.cosh (f r / i) * (Real.cosh (r / i) * (1 / i)),
       Real.cosh (f r / i) * (f' r / i)) := ⟨_, rfl⟩
  obtain ⟨v2, e2⟩ : ∃ v2 : ℝ → ℝ × ℝ × ℝ, v2 = fun r =>
      (Real.cosh (f r / i) * (f' r / i) ^ 2 * Real.cosh (r / i) + Real.sinh (f r / i) * (f'' r / i) * Real.cosh (r / i)
        + 2 * Real.sinh (f r / i) * (f' r / i) * Real.sinh (r / i) * (1 / i) +
        Real.cosh (f r / i) * Real.cosh (r / i) * (1 / i) ^ 2,
       Real.cosh (f r / i) * (f' r / i) ^ 2 * Real.sinh (r / i) + Real.sinh (f r / i) * (f'' r / i) * Real.sinh (r / i)
        + 2 * Real.sinh (f r / i) * (f' r / i) * Real.cosh (r / i) * (1 / i) +
        Real.cosh (f r / i) * Real.sinh (r / i) * (1 / i) ^ 2,
       Real.sinh (f r / i) * (f' r / i) ^ 2 + Real.cosh (f r / i) * (f'' r / i)) := ⟨_, rfl⟩
  have X : ∀ r : ℝ, HasDerivAt (fun r => r / i) (1 / i) r := fun r => (hasDerivAt_id r).div_const i
  have F : ∀ r, a ≤ r → r ≤ b → HasDerivAt (fun r => f r / i) (f' r / i) r := fun r r0 r1 =>
    (h1 r r0 r1).div_const i
  have F' : ∀ r, a ≤ r → r ≤ b → HasDerivAt (fun r => f' r / i) (f'' r / i) r := fun r r0 r1 =>
    (h2 r r0 r1).div_const i
  have cf := (h1 x ax' xb).continuousAt
  have cf' := (h2 x ax' xb).continuousAt
  have val : dot (v x) (crs (v1 x) (v2 x)) = (i * Real.cosh (f x / i) * f'' x - Real.sinh (f x / i) *
      (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2)) / i ^ 3 ∧
      dot (v x) (crs (v1 x) (v2 x)) ^ 2 - fm (crs (v1 x) (v2 x)) (crs (v1 x) (v2 x)) =
        (f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3 / (i ^ 3) ^ 2 := by
    have k := frenet (Real.cosh_sq (x / i)) (Real.cosh_sq (f x / i)) (v := v x) (v1 := v1 x) (v2 := v2 x)
      (p := f' x / i) (q := f'' x / i) (j := 1 / i) (by rw [hv]) (by rw [e1]) (by rw [e2])
    rw [k.2, k.1]
    constructor
    · field_simp; ring
    · field_simp
  obtain ⟨val1, val2⟩ := val
  have goal : bend (v x) (crs (v1 x) (v2 x)) = |Real.sinh (f x / i) * (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2) -
        i * Real.cosh (f x / i) * f'' x| / √((f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3) := by
    have i3 : (0:ℝ) < i ^ 3 := by positivity
    rw [bend, val2, val1, Real.sqrt_div (by positivity), Real.sqrt_sq i3.le, abs_div, abs_of_pos i3,
      div_div_div_cancel_right₀ i3.ne', abs_sub_comm]
  rw [← goal]
  refine bend_limit (v := v) (v1 := v1) (v2 := v2) (fun r r0 r1 => ?_) (fun r r0 r1 => ?_) ?_ ?_ ?_
    (by rw [val2]; positivity) hε
  · rw [hv, e1]
    exact ⟨(F r r0 r1).cosh.mul (X r).cosh, (F r r0 r1).cosh.mul (X r).sinh, (F r r0 r1).sinh⟩
  · rw [e1, e2]
    have s : HasDerivAt (fun r => Real.sinh (f r / i) * (f' r / i)) (Real.cosh (f r / i) * (f' r / i) * (f' r / i) +
      Real.sinh (f r / i) * (f'' r / i)) r := (F r r0 r1).sinh.mul (F' r r0 r1)
    refine ⟨?_, ?_, ?_⟩
    · exact ((s.mul (X r).cosh).add ((F r r0 r1).cosh.mul ((X r).sinh.mul_const (1 / i)))).congr_deriv (by ring)
    · exact ((s.mul (X r).sinh).add ((F r r0 r1).cosh.mul ((X r).cosh.mul_const (1 / i)))).congr_deriv (by ring)
    · exact ((F r r0 r1).cosh.mul (F' r r0 r1)).congr_deriv (by ring)
  · rw [hv]
    have : Continuous Real.cosh := Real.continuous_cosh
    have : Continuous Real.sinh := Real.continuous_sinh
    fun_prop
  · rw [e1]
    have : Continuous Real.cosh := Real.continuous_cosh
    have : Continuous Real.sinh := Real.continuous_sinh
    fun_prop
  · rw [e2]
    have : Continuous Real.cosh := Real.continuous_cosh
    have : Continuous Real.sinh := Real.continuous_sinh
    fun_prop

end Second

/-! ### The kind of the curvature -/

section Kinds

theorem coth_lt {a b : ℝ} (ha : 0 < a) (h : a < b) :
    Real.cosh b / Real.sinh b < Real.cosh a / Real.sinh a := by
  have p := LFrame.sinh_pos_of_pos ha
  have q := LFrame.sinh_pos_of_pos (ha.trans h)
  have k := LFrame.sinh_pos_of_pos (show 0 < b - a by linarith)
  rw [Real.sinh_sub] at k
  rw [div_lt_div_iff₀ q p]; linarith

theorem tanh_lt {a b : ℝ} (h : a < b) : Real.sinh a / Real.cosh a < Real.sinh b / Real.cosh b := by
  have k := LFrame.sinh_pos_of_pos (show 0 < b - a by linarith)
  rw [Real.sinh_sub] at k
  rw [div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]; linarith

theorem one_lt_coth {a : ℝ} (ha : 0 < a) : 1 < Real.cosh a / Real.sinh a := by
  rw [one_lt_div (LFrame.sinh_pos_of_pos ha)]; exact Real.sinh_lt_cosh a

theorem tanh_lt_one (a : ℝ) : Real.sinh a / Real.cosh a < 1 := by
  rw [div_lt_one (Real.cosh_pos a)]; exact Real.sinh_lt_cosh a

theorem coth_onto {k : ℝ} (h : 1 < k) : ∃ r, 0 < r ∧ k = Real.cosh r / Real.sinh r := by
  have k2 : 0 < k ^ 2 - 1 := by nlinarith
  obtain ⟨r, r0, e⟩ := sinh_surj_pos (S := 1 / √(k ^ 2 - 1)) (by have := Real.sqrt_pos.2 k2; positivity)
  refine ⟨r, r0, ?_⟩
  have s := LFrame.sinh_pos_of_pos r0
  rw [eq_div_iff s.ne']
  refine (pow_left_inj₀ (by positivity) (Real.cosh_pos r).le two_ne_zero).1 ?_
  rw [Real.cosh_sq, mul_pow, e, div_pow, Real.sq_sqrt k2.le]; field_simp; ring

theorem tanh_onto {k : ℝ} (k0 : 0 ≤ k) (h : k < 1) : ∃ q, 0 ≤ q ∧ k = Real.sinh q / Real.cosh q := by
  rcases eq_or_lt_of_le k0 with e | k0
  · exact ⟨0, le_rfl, by rw [← e, Real.sinh_zero, zero_div]⟩
  have k2 : 0 < 1 - k ^ 2 := by nlinarith
  obtain ⟨r, r0, e⟩ := sinh_surj_pos (S := k / √(1 - k ^ 2)) (by have := Real.sqrt_pos.2 k2; positivity)
  refine ⟨r, r0.le, ?_⟩
  have s := LFrame.sinh_pos_of_pos r0
  rw [eq_div_iff (Real.cosh_pos r).ne']
  refine (pow_left_inj₀ (mul_pos k0 (Real.cosh_pos r)).le s.le two_ne_zero).1 ?_
  rw [mul_pow, Real.cosh_sq, e, div_pow, Real.sq_sqrt k2.le]; field_simp; ring

variable {d : P → P → ℝ}

/-- Near the curvature of a circle there are only circles of nearly the same radius. -/
theorem near_circle (dp : ∀ {X Y : P}, X ≠ Y → 0 < d X Y) {r ε : ℝ} (r0 : 0 < r) (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ {K k}, Curved G d K k → |k - Real.cosh r / Real.sinh r| < η →
      ∃ O R, R ≠ O ∧ K = {X | G.Cong O X O R} ∧ |d O R - r| < ε := by
  have a0 : 0 < max (r - ε) (r / 2) := lt_max_of_lt_right (by linarith)
  have a1 := coth_lt a0 (max_lt (by linarith) (by linarith) : max (r - ε) (r / 2) < r)
  have b1 := coth_lt r0 (show r < r + ε by linarith)
  have b2 := one_lt_coth (show 0 < r + ε by linarith)
  refine ⟨_, lt_min (sub_pos.2 a1) (sub_pos.2 b1), fun {K k} c h => ?_⟩
  rw [lt_min_iff, abs_lt, abs_lt] at h
  rcases c with ⟨O, R, n, e, hk⟩ | ⟨-, hk⟩ | ⟨A, B, N, U, W, -, -, hk⟩
  · refine ⟨O, R, n, e, abs_lt.2 ⟨?_, ?_⟩⟩
    · by_contra q
      have q : d O R ≤ max (r - ε) (r / 2) := le_max_of_le_left (by linarith)
      rcases eq_or_lt_of_le q with q | q
      · rw [← q] at h; linarith [h.1.2]
      · linarith [h.1.2, coth_lt (dp n.symm) q]
    · by_contra q
      have q : r + ε ≤ d O R := by linarith
      rcases eq_or_lt_of_le q with q | q
      · rw [q] at h; linarith [h.2.1]
      · linarith [h.2.1, coth_lt (show 0 < r + ε by linarith) q]
  · linarith [h.2.1]
  · linarith [h.2.1, tanh_lt_one (d U W)]

/-- Near the curvature of a line at a constant distance there are only such lines, at nearly the same
distance. -/
theorem near_equidist (dp : ∀ {X Y : P}, X ≠ Y → 0 < d X Y) {q ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ {K k}, Curved G d K k → |k - Real.sinh q / Real.cosh q| < η →
      ∃ A B N U W, ¬ G.Col A B N ∧ K = {X | ∃ H, IsFoot G A B H X ∧ G.Cong H X U W ∧ (X = H ∨ G.OS A B N X)} ∧
        |d U W - q| < ε := by
  have a1 := tanh_lt (show q - ε < q by linarith)
  have b1 := tanh_lt (show q < q + ε by linarith)
  have b2 := tanh_lt_one (q + ε)
  refine ⟨_, lt_min (sub_pos.2 a1) (sub_pos.2 b1), fun {K k} c h => ?_⟩
  rw [lt_min_iff, abs_lt, abs_lt] at h
  rcases c with ⟨O, R, n, -, hk⟩ | ⟨-, hk⟩ | ⟨A, B, N, U, W, n, e, hk⟩
  · linarith [h.2.2, one_lt_coth (dp n.symm)]
  · linarith [h.2.2]
  · refine ⟨A, B, N, U, W, n, e, abs_lt.2 ⟨?_, ?_⟩⟩
    · by_contra p
      have p : d U W ≤ q - ε := by linarith
      rcases eq_or_lt_of_le p with p | p
      · rw [← p] at h; linarith [h.1.1]
      · linarith [h.1.1, tanh_lt p]
    · by_contra p
      have p : q + ε ≤ d U W := by linarith
      rcases eq_or_lt_of_le p with p | p
      · rw [p] at h; linarith [h.2.2]
      · linarith [h.2.2, tanh_lt p]

/-- **The curvature of L from its equation**, y = i log(X + √(X² − 1)) (§32, II): it is 1 everywhere. -/
theorem curv_line {i x : ℝ} (hi : 0 < i) (hx : 0 < x) {X y : ℝ → ℝ} (eX : X = fun x => Real.exp (x / i))
    (ey : y = fun x => i * Real.log (X x + √(X x ^ 2 - 1))) :
    Slope (fun x => X x / √(X x ^ 2 - 1)) x (-X x / (i * √(X x ^ 2 - 1) ^ 3)) ∧
    |Real.sinh (y x / i) * (2 * (X x / √(X x ^ 2 - 1)) ^ 2 + Real.cosh (y x / i) ^ 2) -
      i * Real.cosh (y x / i) * (-X x / (i * √(X x ^ 2 - 1) ^ 3))| /
      √(((X x / √(X x ^ 2 - 1)) ^ 2 + Real.cosh (y x / i) ^ 2) ^ 3) = 1 := by
  subst eX ey
  obtain ⟨X1, -, s2, -⟩ := slope_line hi hx rfl
  have r0 : 0 < Real.exp (x / i) ^ 2 - 1 := by nlinarith
  have s0 := Real.sqrt_pos.2 r0
  have q := Real.sq_sqrt r0.le
  constructor
  · have a : HasDerivAt (fun s => Real.exp (s / i)) (Real.exp (x / i) * (1 / i)) x :=
      ((hasDerivAt_id x).div_const i).exp
    have b : HasDerivAt (fun s => √(Real.exp (s / i) ^ 2 - 1))
        (i⁻¹ * (Real.exp (x / i) ^ 2 / √(Real.exp (x / i) ^ 2 - 1))) x := by
      refine (s2.deriv.const_mul i⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only; field_simp
    refine (hasDerivAt_iff_tendsto_slope_zero.1 ((a.div b s0.ne').congr_deriv ?_)).congr fun u => ?_
    · simp only
      generalize √(Real.exp (x / i) ^ 2 - 1) = s at *
      field_simp
      linear_combination q
    · rw [smul_eq_mul]; simp only [Pi.div_apply]; ring
  · simp only
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (x / i) := ⟨_, rfl⟩
    rw [← hX] at X1 r0 s0 q ⊢
    generalize √(X ^ 2 - 1) = s at *
    have p : 0 < X + s := by linarith
    have ex : Real.exp (Real.log (X + s)) = X + s := Real.exp_log p
    have en : Real.exp (-Real.log (X + s)) = X - s := by
      rw [Real.exp_neg, ex]; exact inv_eq_of_mul_eq_one_right (by linear_combination -q)
    have c : Real.cosh (Real.log (X + s)) = X := by rw [Real.cosh_eq, ex, en]; ring
    have h : Real.sinh (Real.log (X + s)) = s := by rw [Real.sinh_eq, ex, en]; ring
    rw [mul_div_cancel_left₀ _ hi.ne', c, h]
    have n : s * (2 * (X / s) ^ 2 + X ^ 2) - i * X * (-X / (i * s ^ 3)) = X ^ 6 / s ^ 3 := by
      field_simp
      linear_combination (s ^ 2 + 1 + X ^ 2) * q
    have m : ((X / s) ^ 2 + X ^ 2) ^ 3 = (X ^ 6 / s ^ 3) ^ 2 := by
      rw [show (X / s) ^ 2 + X ^ 2 = X ^ 4 / s ^ 2 by field_simp; linear_combination q]; ring
    have w : 0 < X ^ 6 / s ^ 3 := by positivity
    rw [n, m, Real.sqrt_sq w.le, abs_of_pos w, div_self w.ne']

end Kinds

section CurveLimit

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
include ax h9 hi t hS

omit h9 hS in
/-- The coordinates of a point of the curve. -/
theorem curve_coord {A B N : P} {V : P → ℝ × ℝ × ℝ} (M : Model G (fun X Y => l X Y / i) A B N V) {f : ℝ → ℝ}
    {a b r : ℝ} {γ : ℝ → P} (c : IsCurve G l A B N f a b γ) (r0 : a ≤ r) (r1 : r ≤ b) :
    V (γ r) = (Real.cosh (f r / i) * Real.cosh (r / i), Real.cosh (f r / i) * Real.sinh (r / i),
      Real.sinh (f r / i)) := by
  obtain ⟨f0, H, o, e, p, e', os⟩ := c r r0 r1
  have cH : G.Col A B H := by
    rcases o with o | o
    · rw [o]; exact cll ax _ _
    · exact col_rot (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o))))
  have r2 : 0 ≤ r / i := by
    have := dnn ax Φ t A H
    simp only [e] at this; exact this
  have ne : γ r ≠ H := fun k => by
    have z := dself ax Φ t H
    rw [k] at e'
    simp only [e'] at z
    exact absurd z (div_pos f0 hi).ne'
  exact M.coord ⟨H, cH, p, Or.inl ⟨r2, o, by simp only [e]⟩,
    Or.inr (Or.inl ⟨div_pos f0 hi, os.resolve_left ne, by simp only [e']⟩)⟩

/-- Different abscissas, different points. -/
theorem curve_inj {A B N : P} (n : ¬ G.Col A B N) {f : ℝ → ℝ} {a b r s : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (r0 : a ≤ r) (r1 : r ≤ b) (s0 : a ≤ s) (s1 : s ≤ b) (h : r < s) :
    γ r ≠ γ s := fun e => by
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n
  have hV := fun r r0 r1 => curve_coord ax Φ hi t M c (r := r) r0 r1
  have k := (hV r r0 r1).symm.trans ((congrArg V e).trans (hV s s0 s1))
  have k1 := congrArg Prod.fst k
  have k2 := congrArg (fun z => z.2.1) k
  have k3 := congrArg (fun z => z.2.2) k
  simp only at k1 k2 k3
  rw [sinh_inj k3] at k2
  have := sinh_inj (mul_left_cancel₀ (Real.cosh_pos _).ne' k2)
  rw [div_left_inj₀ hi.ne'] at this
  exact h.ne this

/-- **The curvature of a curve**: that of the uniform line through three of its points that run together. -/
theorem curve_curv {A B N : P} (n : ¬ G.Col A B N) {f f' f'' : ℝ → ℝ} {a b x : ℝ} {γ : ℝ → P}
    (c : IsCurve G l A B N f a b γ) (ax' : a ≤ x) (xb : x ≤ b) (h1 : ∀ r, a ≤ r → r ≤ b → Slope f r (f' r))
    (h2 : ∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r)) (c2 : ContinuousAt f'' x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ → ∀ {K k},
      Curved G (fun X Y => l X Y / i) K k → γ r ∈ K → γ s ∈ K → γ u ∈ K →
        |k - |Real.sinh (f x / i) * (2 * f' x ^ 2 + Real.cosh (f x / i) ^ 2) - i * Real.cosh (f x / i) * f'' x| /
          √((f' x ^ 2 + Real.cosh (f x / i) ^ 2) ^ 3)| < ε := by
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n
  have hV := fun r r0 r1 => curve_coord ax Φ hi t M c (r := r) r0 r1
  have inj := fun {r s} => curve_inj ax h9 Φ hi t hS n c (r := r) (s := s)
  obtain ⟨δ, d0, D⟩ := curve_bend hi ax' xb (fun r r0 r1 => (h1 r r0 r1).deriv)
    (fun r r0 r1 => (h2 r r0 r1).deriv) c2 rfl hε
  refine ⟨δ, d0, fun r s u ar rs su ub hr hu {K k} hK m1 m2 m3 => ?_⟩
  have sb := su.le.trans ub
  have as := ar.trans rs.le
  obtain ⟨K0, -, -, -, -, U⟩ := three_points ax h9 Φ t hS M (inj ar (rs.le.trans sb) as sb rs)
    (inj ar (rs.le.trans sb) (as.trans su.le) ub (rs.trans su)) (inj as sb (as.trans su.le) ub su)
  have := D r s u ar rs su ub hr hu
  rw [(U hK m1 m2 m3).2, hV r ar (rs.le.trans sb), hV s as sb, hV u (as.trans su.le) ub]
  exact this

end CurveLimit

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §32, III: the curvature of any curve** in a plane of S.  "Quod curvaturam attinet; ea in S
aut ipsius L est, aut per radium circuli, aut distantiam curvae ad rectam ||lae ab hac recta, determinatur; cum
… praeter L, lineas circulares, ac rectae ||las, nullas in plano alias lineas uniformes dari."
Bolyai gives no definition; here the curvature is that of the uniform line through three points of the curve
that run together.  Let i be the length of §30.
1. Through three different points of the plane there is just one uniform line, and it has one number k
   (`Curved`): coth(r/i) for the circle of radius r, 1 for L, tanh(q/i) for the line at the distance q from
   a straight line, 0 for the straight line itself.
2. Let y = f(x) be a curve as in `bolyai_32_curve`, with the slopes f′ of f and f″ of f′, f″ continuous at x,
   and bh = ½(e^{y/i} + e^{−y/i}), sh = ½(e^{y/i} − e^{−y/i}).  Then the number k of the uniform line through
   three points of the curve near x tends to κ = |sh (2f′² + bh²) − i bh f″| : (f′² + bh²)^{3/2}.
3. If κ > 1, the curve is curved like a circle: near x these lines are circles, and their radius tends to the
   ρ with coth(ρ/i) = κ.
4. If κ < 1, it is curved like a line at a constant distance from a straight line: near x they are such lines,
   and the distance tends to the q with tanh(q/i) = κ.
5. For the L-line, by its equation in §32, II, κ = 1 everywhere. -/
theorem bolyai_32_curvature (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (_ : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1),
      -- 1. three points
      (∀ {X Y Z : {X : P // G.Cong X P0 X Q0}}, X ≠ Y → X ≠ Z → Y ≠ Z →
        ∃ K k, Curved (G.planeG P0 Q0) (fun X Y => l X Y / i) K k ∧ X ∈ K ∧ Y ∈ K ∧ Z ∈ K ∧
          ∀ {K' k'}, Curved (G.planeG P0 Q0) (fun X Y => l X Y / i) K' k' → X ∈ K' → Y ∈ K' → Z ∈ K' →
            K' = K ∧ k' = k) ∧
      (∀ {A B N : {X : P // G.Cong X P0 X Q0}} {f f' f'' bh sh : ℝ → ℝ} {a b x κ : ℝ}
        {γ : ℝ → {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A B N →
        IsCurve (G.planeG P0 Q0) l A B N f a b γ → (∀ r, a ≤ r → r ≤ b → Slope f r (f' r)) →
        (∀ r, a ≤ r → r ≤ b → Slope f' r (f'' r)) → a ≤ x → x ≤ b → ContinuousAt f'' x →
        bh = (fun x => 1 / 2 * (Real.exp (f x / i) + Real.exp (-(f x / i)))) →
        sh = (fun x => 1 / 2 * (Real.exp (f x / i) - Real.exp (-(f x / i)))) →
        κ = |sh x * (2 * f' x ^ 2 + bh x ^ 2) - i * bh x * f'' x| / √((f' x ^ 2 + bh x ^ 2) ^ 3) →
        -- 2. the limit
        (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
          ∀ {K k}, Curved (G.planeG P0 Q0) (fun X Y => l X Y / i) K k → γ r ∈ K → γ s ∈ K → γ u ∈ K →
            |k - κ| < ε) ∧
        -- 3. like a circle
        (1 < κ → ∃ ρ, 0 < ρ ∧ κ = Real.cosh (ρ / i) / Real.sinh (ρ / i) ∧ ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
          ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
            ∃ O R, R ≠ O ∧ |l O R - ρ| < ε ∧ ∀ v ∈ ({r, s, u} : Set ℝ), (G.planeG P0 Q0).Cong O (γ v) O R) ∧
        -- 4. like a line at a constant distance
        (κ < 1 → ∃ q, 0 ≤ q ∧ κ = Real.sinh (q / i) / Real.cosh (q / i) ∧ ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
          ∀ r s u, a ≤ r → r < s → s < u → u ≤ b → |r - x| < δ → |u - x| < δ →
            ∃ A' B' N' U W, ¬ (G.planeG P0 Q0).Col A' B' N' ∧ |l U W - q| < ε ∧ ∀ v ∈ ({r, s, u} : Set ℝ),
              ∃ H, IsFoot (G.planeG P0 Q0) A' B' H (γ v) ∧ (G.planeG P0 Q0).Cong H (γ v) U W ∧
                (γ v = H ∨ (G.planeG P0 Q0).OS A' B' N' (γ v)))) ∧
      -- 5. L
      ∀ {X y bh sh : ℝ → ℝ} {x : ℝ}, 0 < x → X = (fun x => Real.exp (x / i)) →
        y = (fun x => i * Real.log (X x + √(X x ^ 2 - 1))) →
        bh = (fun x => 1 / 2 * (Real.exp (y x / i) + Real.exp (-(y x / i)))) →
        sh = (fun x => 1 / 2 * (Real.exp (y x / i) - Real.exp (-(y x / i)))) →
        ∃ y' y'' : ℝ → ℝ, Slope y x (y' x) ∧ Slope y' x (y'' x) ∧
          |sh x * (2 * y' x ^ 2 + bh x ^ 2) - i * bh x * y'' x| / √((y' x ^ 2 + bh x ^ 2) ^ 3) = 1 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  have ch : ∀ z : ℝ, 1 / 2 * (Real.exp z + Real.exp (-z)) = Real.cosh z := fun z => by rw [Real.cosh_eq]; ring
  have shh : ∀ z : ℝ, 1 / 2 * (Real.exp z - Real.exp (-z)) = Real.sinh z := fun z => by rw [Real.sinh_eq]; ring
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 {l} hl => ?_⟩
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  subst hl
  refine ⟨fun {X Y Z} xy xz yz => ?_, fun {A B N f f' f'' bh sh a b x κ γ} n c h1 h2 ax' xb c2 hb hs hκ => ?_,
    fun {X y bh sh x} hx eX ey hb hs => ?_⟩
  · obtain ⟨V, M⟩ := model_exists axT h9 Φ t hT Φ.nE
    obtain ⟨K, a, b, c, d, e⟩ := three_points axT h9 Φ t hT M xy xz yz
    exact ⟨K, _, a, b, c, d, e⟩
  · have lim := fun {ε : ℝ} (hε : 0 < ε) => curve_curv axT h9 Φ hi t hT n c ax' xb h1 h2 c2 hε
    simp only [hb, hs, ch, shh] at hκ
    rw [← hκ] at lim
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    -- the three points are different
    have line : ∀ {r s u}, a ≤ r → r < s → s < u → u ≤ b → ∃ K k, Curved (G.planeG P0 Q0)
        (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) K k ∧ ∀ v ∈ ({r, s, u} : Set ℝ), γ v ∈ K := by
      intro r s u ar rs su ub
      have inj := fun {r s} => curve_inj axT h9 Φ hi t hT n c (r := r) (s := s)
      have sb := su.le.trans ub
      have as := ar.trans rs.le
      obtain ⟨V, M⟩ := model_exists axT h9 Φ t hT n
      obtain ⟨K, hK, m1, m2, m3, -⟩ := three_points axT h9 Φ t hT M (inj ar (rs.le.trans sb) as sb rs)
        (inj ar (rs.le.trans sb) (as.trans su.le) ub (rs.trans su)) (inj as sb (as.trans su.le) ub su)
      refine ⟨K, _, hK, fun v hv => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with e | e | e <;> rw [e] <;> assumption
    refine ⟨fun ε hε => lim hε, fun k1 => ?_, fun k1 => ?_⟩
    · obtain ⟨ρ, ρ0, e⟩ := coth_onto k1
      refine ⟨ρ * i, mul_pos ρ0 hi, by rw [mul_div_cancel_right₀ _ hi.ne']; exact e, fun ε hε => ?_⟩
      obtain ⟨η, η0, E⟩ := near_circle (G := G.planeG P0 Q0) t.pos ρ0 (div_pos hε hi)
      obtain ⟨δ, d0, D⟩ := lim η0
      refine ⟨δ, d0, fun r s u ar rs su ub hr hu => ?_⟩
      obtain ⟨K, k, hK, m⟩ := line ar rs su ub
      obtain ⟨O, R, ne, eK, h⟩ := E hK (by
        rw [← e]; exact D r s u ar rs su ub hr hu hK (m r (by simp)) (m s (by simp)) (m u (by simp)))
      refine ⟨O, R, ne, ?_, fun v hv => ?_⟩
      · rw [lt_div_iff₀ hi, ← abs_of_pos hi, ← abs_mul, abs_of_pos hi, sub_mul, div_mul_cancel₀ _ hi.ne'] at h
        exact h
      · have := m v hv; rw [eK] at this; exact this
    · obtain ⟨q, q0, e⟩ := tanh_onto κ0 k1
      refine ⟨q * i, mul_nonneg q0 hi.le, by rw [mul_div_cancel_right₀ _ hi.ne']; exact e, fun ε hε => ?_⟩
      obtain ⟨η, η0, E⟩ := near_equidist (G := G.planeG P0 Q0) t.pos (q := q) (div_pos hε hi)
      obtain ⟨δ, d0, D⟩ := lim η0
      refine ⟨δ, d0, fun r s u ar rs su ub hr hu => ?_⟩
      obtain ⟨K, k, hK, m⟩ := line ar rs su ub
      obtain ⟨A', B', N', U, W, ne, eK, h⟩ := E hK (by
        rw [← e]; exact D r s u ar rs su ub hr hu hK (m r (by simp)) (m s (by simp)) (m u (by simp)))
      refine ⟨A', B', N', U, W, ne, ?_, fun v hv => ?_⟩
      · rw [lt_div_iff₀ hi, ← abs_of_pos hi, ← abs_mul, abs_of_pos hi, sub_mul, div_mul_cancel₀ _ hi.ne'] at h
        exact h
      · have := m v hv; rw [eK] at this; exact this
  · obtain ⟨s1, s2⟩ := curv_line hi hx eX ey
    refine ⟨fun x => X x / √(X x ^ 2 - 1), fun x => -X x / (i * √(X x ^ 2 - 1) ^ 3), ?_, s1, ?_⟩
    · subst eX ey; exact (slope_line hi hx rfl).2.1
    · simp only [hb, hs, ch, shh]; exact s2

end LFrame

end Tarski
end Bolyai.Absolute
