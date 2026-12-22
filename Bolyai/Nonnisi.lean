import Bolyai.Only
import Bolyai.Ratio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# "Et nonnisi" (§43) for an irrational tang² z

"… etiam ipsi tang z² · □ = ⊙s (et nonnisi pro talibus valoribus ipsius z) figuram rectilineam
aequalem constituere licet."

* `GelfondSchneider`: the theorem of Gelfond and Schneider (1934), only stated, not proved;
* `rc_coord_alg`: ruler and compass do not lead out of the algebraic coordinates;
* `LFrame.bolyai_43_algebraic`: from this hypothesis, "et nonnisi" holds for algebraic tang² z;
* `seven_root`, `seven_irrational`: tang (πT : 14) = T : (4 + T) has an irrational solution T;
* `LFrame.bolyai_43_seven`: without any hypothesis, a circle with an irrational tang² z that is
  squared by seven right triangles.  So "et nonnisi" is not true for every z.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Algebraic coordinates -/

section Algebraic

/-- An algebraic real number. -/
def ANum (x : ℝ) : Prop := IsAlgebraic ℚ x

namespace ANum

theorem zero : ANum 0 := isAlgebraic_zero

theorem one : ANum 1 := isAlgebraic_one

theorem sub {x y : ℝ} (h : ANum x) (k : ANum y) : ANum (x - y) := IsAlgebraic.sub h k

theorem mul {x y : ℝ} (h : ANum x) (k : ANum y) : ANum (x * y) := IsAlgebraic.mul h k

theorem neg {x : ℝ} (h : ANum x) : ANum (-x) := IsAlgebraic.neg h

theorem add {x y : ℝ} (h : ANum x) (k : ANum y) : ANum (x + y) := IsAlgebraic.add h k

theorem div {x y : ℝ} (h : ANum x) (k : ANum y) : ANum (x / y) := by
  rw [div_eq_mul_inv]; exact IsAlgebraic.mul h (IsAlgebraic.inv k)

theorem two : ANum 2 := by
  have := one.add one
  rwa [one_add_one_eq_two] at this

end ANum

theorem anum_sq {x : ℝ} (h : ANum (x ^ 2)) : ANum x := IsAlgebraic.of_pow two_pos h

/-- Three coordinates that are algebraic numbers. -/
def VAlg (v : ℝ × ℝ × ℝ) : Prop := ANum v.1 ∧ ANum v.2.1 ∧ ANum v.2.2

theorem VAlg.crs {u v : ℝ × ℝ × ℝ} (h : VAlg u) (k : VAlg v) : VAlg (crs u v) :=
  ⟨(h.2.1.mul k.2.2).sub (h.2.2.mul k.2.1), (h.2.2.mul k.1).sub (h.1.mul k.2.2),
    (h.1.mul k.2.1).sub (h.2.1.mul k.1)⟩

theorem VAlg.dot {u v : ℝ × ℝ × ℝ} (h : VAlg u) (k : VAlg v) : ANum (dot u v) :=
  ((h.1.mul k.1).add (h.2.1.mul k.2.1)).add (h.2.2.mul k.2.2)

theorem VAlg.fm {u v : ℝ × ℝ × ℝ} (h : VAlg u) (k : VAlg v) : ANum (fm u v) :=
  ((h.1.mul k.1).sub (h.2.1.mul k.2.1)).sub (h.2.2.mul k.2.2)

theorem VAlg.refl3 {o : ℝ × ℝ × ℝ} (h : VAlg o) : VAlg (refl3 o) := ⟨h.1, h.2.1.neg, h.2.2.neg⟩

/-- **Two planes and the surface ww = 1**: their common points have coordinates that are algebraic numbers. -/
theorem solve3_alg {n1 n2 x : ℝ × ℝ × ℝ} {k1 k2 : ℝ} (h1 : VAlg n1) (h2 : VAlg n2) (q1 : ANum k1) (q2 : ANum k2)
    (e1 : dot n1 x = k1) (e2 : dot n2 x = k2) (n : crs n1 n2 ≠ 0) (hx : fm x x = 1) : VAlg x := by
  obtain ⟨w, hw⟩ : ∃ w, w = crs n1 n2 := ⟨_, rfl⟩
  have vw : VAlg w := by rw [hw]; exact h1.crs h2
  rw [← hw] at n
  have m0 := dot_pos n
  obtain ⟨m, hm⟩ : ∃ m, m = dot w w := ⟨_, rfl⟩
  rw [← hm] at m0
  have qm : ANum m := by rw [hm]; exact vw.dot vw
  obtain ⟨s, hs⟩ : ∃ s, s = dot w x / m := ⟨_, rfl⟩
  have u1 := h2.crs vw
  have u2 := vw.crs h1
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ × ℝ, p = ((k1 * (crs n2 w).1 + k2 * (crs w n1).1) / m,
    (k1 * (crs n2 w).2.1 + k2 * (crs w n1).2.1) / m, (k1 * (crs n2 w).2.2 + k2 * (crs w n1).2.2) / m) := ⟨_, rfl⟩
  have vp : VAlg p := by
    rw [hp]
    exact ⟨((q1.mul u1.1).add (q2.mul u2.1)).div qm, ((q1.mul u1.2.1).add (q2.mul u2.2.1)).div qm,
      ((q1.mul u1.2.2).add (q2.mul u2.2.2)).div qm⟩
  -- x = p + s w
  have x1 : x.1 = p.1 + s * w.1 := by
    rw [hp, hs]; simp only
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff m0.ne', hm, ← e1, ← e2, hw]; simp only [dot, crs]; ring
  have x2 : x.2.1 = p.2.1 + s * w.2.1 := by
    rw [hp, hs]; simp only
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff m0.ne', hm, ← e1, ← e2, hw]; simp only [dot, crs]; ring
  have x3 : x.2.2 = p.2.2 + s * w.2.2 := by
    rw [hp, hs]; simp only
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff m0.ne', hm, ← e1, ← e2, hw]; simp only [dot, crs]; ring
  -- the quadratic equation for s
  obtain ⟨a, ha⟩ : ∃ a, a = fm w w := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * fm p w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = fm p p - 1 := ⟨_, rfl⟩
  have qa : ANum a := by rw [ha]; exact vw.fm vw
  have qb : ANum b := by rw [hb]; exact ANum.two.mul (vp.fm vw)
  have qc : ANum c := by rw [hc]; exact (vp.fm vp).sub ANum.one
  have eq : a * s ^ 2 + b * s + c = 0 := by
    rw [ha, hb, hc]
    simp only [fm] at hx ⊢
    rw [x1, x2, x3] at hx
    linear_combination hx
  have qs : ANum s := by
    by_cases a0 : a = 0
    · by_cases b0 : b = 0
      · exfalso
        have c0 : c = 0 := by rw [a0, b0] at eq; linarith
        rw [ha] at a0
        rw [hb] at b0
        rw [hc] at c0
        simp only [fm] at a0 b0 c0
        -- (p₂² + p₃²)(w₂² + w₃²) ≥ (p₂w₂ + p₃w₃)²
        have k : (p.2.1 * w.2.2 - p.2.2 * w.2.1) ^ 2 + w.1 ^ 2 = 0 := by
          linear_combination (-(p.1 ^ 2) + 1) * a0 + (p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2) / 2 * b0 -
            (w.2.1 ^ 2 + w.2.2 ^ 2) * c0
        have w1 : w.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
          (_root_.le_antisymm (by linarith [sq_nonneg (p.2.1 * w.2.2 - p.2.2 * w.2.1)]) (sq_nonneg _))
        have z : dot w w = 0 := by simp only [dot]; rw [w1] at a0 ⊢; linarith
        rw [← hm] at z; linarith
      · have : s = -c / b := by rw [eq_div_iff b0]; rw [a0] at eq; linarith
        rw [this]; exact qc.neg.div qb
    · have r : ANum (2 * a * s + b) := anum_sq (by
        have := (qb.mul qb).sub (((ANum.two.mul ANum.two).mul qa).mul qc)
        rwa [show b * b - 2 * 2 * a * c = (2 * a * s + b) ^ 2 by linear_combination (-4 * a) * eq] at this)
      have := (r.sub qb).div (ANum.two.mul qa)
      rwa [show (2 * a * s + b - b) / (2 * a) = s by field_simp; ring] at this
  exact ⟨by rw [x1]; exact vp.1.add (qs.mul vw.1), by rw [x2]; exact vp.2.1.add (qs.mul vw.2.1),
    by rw [x3]; exact vp.2.2.add (qs.mul vw.2.2)⟩

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar) {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V)
include ax h9 t hS M

/-- **Ruler and compass do not lead out of the numbers that are algebraic numbers.** -/
theorem rc_coord_alg {S : Set P} (hV : ∀ X ∈ S, VAlg (V X)) {X : P} (r : RC G S X) : VAlg (V X) := by
  have col := fun {A B X} => col_iff_dt ax h9 Φ t hS M A B X
  have ge1 : ∀ X Y, 1 ≤ fm (V X) (V Y) := fun X Y => by rw [← M.dist]; exact cosh_ge _
  have dc : ∀ a b x : ℝ × ℝ × ℝ, dot (crs a b) x = dt a b x := fun a b x => by
    simp only [dt, dot, crs]; ring
  have ne0 : ∀ {A B}, A ≠ B → crs (V A) (V B) ≠ 0 := fun {A B} h k => by
    -- parallel triples of the surface are equal
    have c := crs_zero k (refl3 (V A))
    have c' := crs_zero k (refl3 (V B))
    have s : ∀ x y : ℝ × ℝ × ℝ, dot x (refl3 y) = fm x y := fun x y => by simp only [dot, refl3, fm]; ring
    rw [s, s, M.one, one_mul] at c
    rw [s, s, M.one, mul_one] at c'
    have g := ge1 A B
    rw [fm_comm (V B) (V A)] at c
    have p : 0 < dot (V B) (V B) := by
      have := M.pos B
      simp only [dot]; linarith [mul_pos this this, mul_self_nonneg (V B).2.1, mul_self_nonneg (V B).2.2]
    have f1 : fm (V A) (V B) = 1 := by
      have : (fm (V A) (V B) ^ 2 - 1) * dot (V B) (V B) = 0 := by rw [← c'] at c; linear_combination -c
      have := (mul_eq_zero.1 this).resolve_right p.ne'
      have q : (fm (V A) (V B) - 1) * (fm (V A) (V B) + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 q with q | q <;> linarith
    exact h (model_inj ax Φ t M (fm_eq (M.one A) (M.one B) f1))
  induction r with
  | given h => exact hV _ h
  | @ll A B C D X _ _ _ _ hAB hCD hn k1 k2 a b c d' =>
    refine solve3_alg (a.crs b) (c.crs d') ANum.zero ANum.zero ((dc _ _ _).trans (col.1 k1))
      ((dc _ _ _).trans (col.1 k2)) (fun z => hn ?_) (M.one X)
    have p := dot_pos (ne0 hCD)
    have on : ∀ Y, dt (V C) (V D) (V Y) = 0 → G.Col A B Y := fun Y h => col.2 (by
      have := crs_zero z (V Y)
      rw [dc (V A) (V B) (V Y), dc (V C) (V D) (V Y), h, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right p.ne')
    exact ⟨on C (by simp only [dt, dot, crs]; ring), on D (by simp only [dt, dot, crs]; ring)⟩
  | @lc A B O C D X _ _ _ _ _ hAB k1 e a b o c d' =>
    refine solve3_alg (a.crs b) o.refl3 ANum.zero (c.fm d') ((dc _ _ _).trans (col.1 k1))
      (by rw [dot_refl3, ← M.dist, ← M.dist, t.cong e]) (fun z => ?_) (M.one X)
    have q0 : refl3 (V O) ≠ 0 := fun h => by
      have := dot_refl3 (V O) (V O)
      rw [h, M.one] at this; simp [dot] at this
    have p := dot_pos q0
    have h1 := crs_zero z (V A)
    rw [dc (V A) (V B) (V A), dot_refl3 (V O) (V A), show dt (V A) (V B) (V A) = 0 by simp only [dt, dot, crs]; ring, zero_mul] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_right (by have := ge1 O A; linarith)
    have h3 := crs_zero z (crs (V A) (V B))
    rw [h2, zero_mul] at h3
    exact ((mul_pos (dot_pos (ne0 hAB)) p).ne') h3
  | @cc O C D O' C' D' X _ _ _ _ _ _ hO e e' o c d' o' c' d'' =>
    refine solve3_alg o.refl3 o'.refl3 (c.fm d') (c'.fm d'') (by rw [dot_refl3, ← M.dist, ← M.dist, t.cong e])
      (by rw [dot_refl3, ← M.dist, ← M.dist, t.cong e']) (fun z => ?_) (M.one X)
    refine ne0 hO ?_
    have h1 : (crs (refl3 (V O)) (refl3 (V O'))).1 = 0 := by rw [z]; rfl
    have h2 : (crs (refl3 (V O)) (refl3 (V O'))).2.1 = 0 := by rw [z]; rfl
    have h3 : (crs (refl3 (V O)) (refl3 (V O'))).2.2 = 0 := by rw [z]; rfl
    simp only [crs, refl3] at h1 h2 h3
    ext <;> simp only [crs, Prod.fst_zero, Prod.snd_zero] <;> linarith

/-- The angles between such points have cosines that are algebraic numbers. -/
theorem ang_coord_alg {X Y Z : P} (x : VAlg (V X)) (y : VAlg (V Y)) (z : VAlg (V Z)) (n : ¬ G.Col Y X Z) :
    ANum (Real.cos (Real.pi / 2 * ang ax Φ X Y Z)) := by
  have l := law_cos ax h9 Φ t hS n
  obtain ⟨h1, h2, -⟩ := ncne ax n
  have s1 := LFrame.sinh_pos_of_pos (t.pos h1)
  have s2 := LFrame.sinh_pos_of_pos (t.pos h2)
  have q : ∀ {A B}, VAlg (V A) → VAlg (V B) → ANum (Real.cosh (d A B)) := fun {A B} a b => by
    rw [M.dist]; exact a.fm b
  have sh : ∀ {A B}, VAlg (V A) → VAlg (V B) → ANum (Real.sinh (d A B)) := fun {A B} a b => anum_sq (by
    rw [Real.sinh_sq, sq]; exact ((q a b).mul (q a b)).sub ANum.one)
  have := (((q y x).mul (q y z)).sub (q x z)).div ((sh y x).mul (sh y z))
  rwa [show (Real.cosh (d Y X) * Real.cosh (d Y Z) - Real.cosh (d X Z)) / (Real.sinh (d Y X) * Real.sinh (d Y Z)) =
    Real.cos (Real.pi / 2 * ang ax Φ X Y Z) by rw [l]; field_simp; ring] at this

end Algebraic

/-! ### The theorem of Gelfond and Schneider, as a hypothesis -/

section Hypothesis

open Complex

/-- **The theorem of Gelfond and Schneider (1934)**, here only a statement, not proved: for algebraic a ≠ 0, 1 and an algebraic,
irrational b the number aᵇ is transcendental. -/
def GelfondSchneider : Prop :=
  ∀ a b : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 → (∀ q : ℚ, (q : ℂ) ≠ b) → Transcendental ℚ (a ^ b)

theorem alg_real {x : ℝ} (h : ANum x) : IsAlgebraic ℚ (x : ℂ) :=
  (isAlgebraic_algebraMap_iff (R := ℚ) (A := ℂ) (S := ℝ) (algebraMap ℝ ℂ).injective).2 h

theorem alg_cis {x : ℝ} (h : ANum (Real.cos x)) : IsAlgebraic ℚ (cis x) := by
  have s : ANum (Real.sin x) := anum_sq (by rw [Real.sin_sq, sq]; exact ANum.one.sub (h.mul h))
  have I1 : IsAlgebraic ℚ I := IsAlgebraic.of_pow two_pos (by rw [I_sq]; exact isAlgebraic_one.neg)
  have e : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  rw [← re_add_im (cis x), cis_re, e]
  exact (alg_real h).add ((alg_real s).mul I1)

/-- **(−1)ᵀ**: if T is algebraic and the angle 2R · T has an algebraic cosine, then T is rational. -/
theorem rational_of_gs (gs : GelfondSchneider) {T : ℝ} (hT : ANum T) (h : IsAlgebraic ℚ (cis (T * Real.pi))) :
    ∃ q : ℚ, (q : ℝ) = T := by
  by_contra k
  push Not at k
  refine gs (-1) T isAlgebraic_one.neg (alg_real hT) (by norm_num) (by norm_num) (fun q e => k q ?_) ?_
  · have : ((q : ℝ) : ℂ) = (T : ℂ) := by rw [← e]; norm_cast
    exact_mod_cast this
  · have e : (-1 : ℂ) ^ (T : ℂ) = cis (T * Real.pi) := by
      rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]
      unfold cis; congr 1; push_cast; ring
    rw [e]; exact h

/-- **The cosine of a rational angle**, if it is rational, is a multiple of ½. -/
theorem niven {x : ℝ} {n : ℕ} {m : ℤ} (n0 : 0 < n) (hx : n * x = m * (2 * Real.pi)) {q : ℚ} (hq : (q : ℝ) = 2 * Real.cos x) :
    ∃ k : ℤ, (k : ℝ) = 2 * Real.cos x := by
  have root : ∀ {y : ℝ} {j : ℤ}, n * y = j * (2 * Real.pi) → IsIntegral ℤ (cis y) := fun {y j} h => by
    refine IsIntegral.of_pow n0 ?_
    have : cis y ^ n = 1 := by
      have a := cis_int y n
      rw [zpow_natCast] at a
      rw [← a, show ((n : ℤ) : ℝ) * y = j * (2 * Real.pi) by exact_mod_cast h, cis_two_pi]
    rw [this]; exact isIntegral_one
  have s : IsIntegral ℤ (cis x + cis (-x)) := (root hx).add (root (j := -m) (by push_cast; linear_combination -hx))
  have e : cis x + cis (-x) = algebraMap ℚ ℂ q := by
    have h1 : (cis (-x)).re = Real.cos x := by rw [cis_re, Real.cos_neg]
    have h2 : (cis (-x)).im = -Real.sin x := by
      have : (cis (-x)).im = Real.sin (-x) := Complex.exp_ofReal_mul_I_im (-x)
      rw [this, Real.sin_neg]
    have h3 : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
    have h4 : algebraMap ℚ ℂ q = ((q : ℝ) : ℂ) := by simp
    rw [h4, hq]
    apply Complex.ext
    · rw [add_re, cis_re, h1, ofReal_re]; ring
    · rw [add_im, h3, h2, ofReal_im]; ring
  rw [e] at s
  have s' : IsIntegral ℤ q := isIntegral_algebraMap_iff.1 s
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 s'
  refine ⟨k, ?_⟩
  rw [← hq, ← hk]; simp

end Hypothesis

section DefectAlg

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar) {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V)
include ax h9 t hS M

/-- The defects of triangles with algebraic coordinates. -/
theorem defect_alg_sum {a b c : ℕ → P} (N : ℕ) (h : ∀ k < N, VAlg (V (a k)) ∧ VAlg (V (b k)) ∧ VAlg (V (c k)) ∧
    ¬ G.Col (a k) (b k) (c k)) :
    IsAlgebraic ℚ (cis (∑ k ∈ Finset.range N, Real.pi / 2 * defect ax Φ (a k) (b k) (c k))) := by
  have inv : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by
    have := cis_int x (-1)
    rwa [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact alg_cis (by rw [Real.cos_zero]; exact ANum.one)
  | succ N ih =>
    rw [Finset.sum_range_succ, cis_add]
    obtain ⟨x, y, z, n⟩ := h N (Nat.lt_succ_self N)
    refine (ih fun k hk => h k (Nat.lt_succ_of_lt hk)).mul ?_
    have x' := alg_cis (ang_coord_alg ax h9 Φ t hS M y x z n)
    have y' := alg_cis (ang_coord_alg ax h9 Φ t hS M x y z (fun k => n (by cp ax k)))
    have z' := alg_cis (ang_coord_alg ax h9 Φ t hS M x z y (fun k => n (by cp ax k)))
    have p : IsAlgebraic ℚ (cis Real.pi) := alg_cis (by rw [Real.cos_pi]; exact ANum.one.neg)
    rw [defect_nc ax Φ n, show Real.pi / 2 * (2 - ang ax Φ (b N) (a N) (c N) - ang ax Φ (a N) (b N) (c N) -
      ang ax Φ (a N) (c N) (b N)) = Real.pi + -(Real.pi / 2 * ang ax Φ (b N) (a N) (c N)) +
        -(Real.pi / 2 * ang ax Φ (a N) (b N) (c N)) + -(Real.pi / 2 * ang ax Φ (a N) (c N) (b N)) by ring,
      cis_add, cis_add, cis_add, inv, inv, inv]
    exact ((p.mul x'.inv).mul y'.inv).mul z'.inv

end DefectAlg

/-! ### Seven triangles -/

section Seven

theorem sin_high {x : ℝ} (hx : 0 < x) : Real.sin x ≤ x := by
  by_cases h1 : x ≤ 1
  · have a := (abs_le.1 (Real.sin_bound (x := x) (by rw [abs_of_pos hx]; exact h1))).2
    rw [abs_of_pos hx] at a
    have : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le h1 (by norm_num)
    have : 0 < x ^ 3 := by positivity
    linarith
  · linarith [Real.sin_le_one x]

theorem cos_low {x : ℝ} (hx : 0 < x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have a := Real.cos_sq' (x / 2)
  have b := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, a] at b
  have c := sin_high (half_pos hx)
  by_cases h : 0 ≤ Real.sin (x / 2)
  · have := pow_le_pow_left₀ h c 2
    rw [b]; linarith
  · by_cases k : x ≤ 2
    · exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])) h
    · have := Real.neg_one_le_cos x
      nlinarith

theorem sin_low {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : x - x ^ 3 / 4 ≤ Real.sin x := by
  have a := (abs_le.1 (Real.sin_bound (x := x) (by rw [abs_of_pos hx]; exact h1))).1
  rw [abs_of_pos hx] at a
  have : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le h1 (by norm_num)
  have : 0 < x ^ 3 := by positivity
  linarith

/-- 3 ≤ π < 3.3, enough here. -/
theorem pi_rough : 3 ≤ Real.pi ∧ Real.pi < 3.3 := by
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_le_four
  constructor
  · have a := cos_low (x := Real.pi / 3) (by positivity)
    rw [Real.cos_pi_div_three] at a
    nlinarith
  · by_contra k
    push Not at k
    have a := sin_low (x := Real.pi / 6) (by positivity) (by linarith)
    rw [Real.sin_pi_div_six] at a
    obtain ⟨x, hx⟩ : ∃ x, x = Real.pi / 6 := ⟨_, rfl⟩
    rw [← hx] at a
    have x1 : 0.55 ≤ x := by rw [hx]; linarith
    have x2 : x ≤ 2 / 3 := by rw [hx]; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2), mul_nonneg (mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2)) (by linarith : 0 ≤ x)]

/-- **The equation of the seven triangles**: tang (πT : 14) = T : (4 + T) has a solution between 0 and 1. -/
theorem seven_root : ∃ T : ℝ, 0 < T ∧ T < 1 ∧ (4 + T) * Real.sin (Real.pi * T / 14) = T * Real.cos (Real.pi * T / 14) := by
  obtain ⟨p1, p2⟩ := pi_rough
  let f : ℝ → ℝ := fun T => T * Real.cos (Real.pi * T / 14) - (4 + T) * Real.sin (Real.pi * T / 14)
  have cf : Continuous f := by
    have a : Continuous fun T : ℝ => Real.pi * T / 14 := (continuous_const.mul continuous_id).div_const _
    exact (continuous_id.mul (Real.continuous_cos.comp a)).sub ((continuous_const.add continuous_id).mul (Real.continuous_sin.comp a))
  have f1 : f 1 < 0 := by
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi * 1 / 14 := ⟨_, rfl⟩
    have t0 : 3 / 14 ≤ θ := by rw [hθ]; linarith
    have t1 : θ < 1 / 4 := by rw [hθ]; linarith
    have a := sin_low (x := θ) (by linarith) (by linarith)
    have c := Real.cos_le_one θ
    simp only [f]
    rw [← hθ]
    have q : θ ^ 3 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ (show 0 ≤ θ by linarith) t1.le 3
      linarith
    linarith
  have f0 : 0 < f (1 / 10) := by
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi * (1 / 10) / 14 := ⟨_, rfl⟩
    have t0 : 0 < θ := by rw [hθ]; linarith
    have t1 : θ < 0.02358 := by rw [hθ]; linarith
    have cs := cos_low t0
    have sn := sin_high t0
    simp only [f]
    rw [← hθ]
    nlinarith
  obtain ⟨T, hT, e⟩ := intermediate_value_Icc' (show (1:ℝ) / 10 ≤ 1 by norm_num) cf.continuousOn ⟨f1.le, f0.le⟩
  refine ⟨T, by linarith [hT.1], lt_of_le_of_ne hT.2 fun k => ?_, by simp only [f] at e; linarith⟩
  rw [k] at e; exact f1.ne e

/-- The cosine and the sine of the double angle. -/
theorem seven_double {T : ℝ} (T0 : 0 < T) (e : (4 + T) * Real.sin (Real.pi * T / 14) = T * Real.cos (Real.pi * T / 14)) :
    Real.cos (Real.pi * T / 7) = (1 - (T / (4 + T)) ^ 2) / (1 + (T / (4 + T)) ^ 2) ∧
      Real.sin (Real.pi * T / 7) = 2 * (T / (4 + T)) / (1 + (T / (4 + T)) ^ 2) := by
  have T4 : 4 + T ≠ 0 := by linarith
  set x := T / (4 + T) with hx
  have x0 : 0 < 1 + x ^ 2 := by positivity
  have s : Real.sin (Real.pi * T / 14) = x * Real.cos (Real.pi * T / 14) := by
    rw [hx, div_mul_eq_mul_div, eq_div_iff T4]; linarith
  have q := Real.sin_sq_add_cos_sq (Real.pi * T / 14)
  rw [s] at q
  rw [show Real.pi * T / 7 = 2 * (Real.pi * T / 14) by ring, Real.cos_two_mul, Real.sin_two_mul, s, eq_div_iff x0.ne',
    eq_div_iff x0.ne']
  exact ⟨by linear_combination 2 * q, by linear_combination 2 * x * q⟩

/-- Such a T is irrational. -/
theorem seven_irrational {T : ℝ} (T0 : 0 < T) (T1 : T < 1)
    (e : (4 + T) * Real.sin (Real.pi * T / 14) = T * Real.cos (Real.pi * T / 14)) : Irrational T := by
  have pi0 := Real.pi_pos
  rintro ⟨q, hq⟩
  have Tq : T = q.num / q.den := by rw [← hq]; exact_mod_cast (Rat.num_div_den q).symm
  obtain ⟨k, hk⟩ := niven (x := Real.pi * T / 7) (n := 14 * q.den) (m := q.num) (by have := q.pos; positivity)
    (by push_cast; rw [Tq]; field_simp; ring) (q := 2 * ((1 - (q / (4 + q)) ^ 2) / (1 + (q / (4 + q)) ^ 2))) (by
      rw [(seven_double T0 e).1, ← hq]; push_cast; ring)
  have lo : 1 / 2 < Real.cos (Real.pi * T / 7) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  have hi : Real.cos (Real.pi * T / 7) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  have k1 : (1:ℝ) < k := by rw [hk]; linarith
  have k2 : (k:ℝ) < 2 := by rw [hk]; linarith
  have k1' : (1:ℤ) < k := by exact_mod_cast k1
  have k2' : k < (2:ℤ) := by exact_mod_cast k2
  omega

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9 t

/-- The right triangle whose legs are the radius r of a circle with 4 sinh² ½r = T: seven of its defects are πT. -/
theorem seven_defect (hS : G.SPar) {T : ℝ} (T0 : 0 < T) (T1 : T < 1)
    (e : (4 + T) * Real.sin (Real.pi * T / 14) = T * Real.cos (Real.pi * T / 14))
    {U V W : P} (n : ¬ G.Col V U W) (p : G.Per V U W) (c : G.Cong U V U W) (hr : Real.cosh (l U V / i) = 1 + T / 2) :
    7 * (Real.pi / 2 * defect ax Φ V U W) = Real.pi * T := by
  have td := trig_defect ax h9 Φ t hS n p
  have e1 : l V U / i = l U V / i := t.cong (ax.h1 _ _)
  have e2 : l W U / i = l U V / i := t.cong (by cg ax c)
  beta_reduce at td
  obtain ⟨a0, a1, a2, -⟩ := sector ax h9 Φ t hS n p rfl rfl
  have sq := Real.cosh_sq (l U V / i)
  rw [e1, e2] at td
  have s : Real.sin (Real.pi * T / 7) = Real.sin (Real.pi / 2 * defect ax Φ V U W) := by
    have : 0 < 4 + T := by linarith
    rw [td, (seven_double T0 e).2,
      show Real.sinh (l U V / i) * Real.sinh (l U V / i) = (1 + T / 2) ^ 2 - 1 by rw [← hr]; linear_combination -sq, hr]
    field_simp; ring
  have := Real.injOn_sin (x₁ := Real.pi * T / 7) (x₂ := Real.pi / 2 * defect ax Φ V U W)
    ⟨by have : 0 < Real.pi * T / 7 := by positivity
        linarith, by nlinarith⟩ ⟨by linarith, by linarith⟩ s
  linarith

end Seven

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **"Et nonnisi pro talibus valoribus", for every algebraic tang² z** (§43), from the theorem of Gelfond and Schneider, which
is a hypothesis here.  In S let the circle of radius uv have the area T · □, with □ = πi²; by §43 T = tang² z, for the z of
Fig. 15.  Let T be algebraic, rational or not.  From u and v ruler and compass give a rectilinear figure of this area if and
only if T = m : n with an n of Gauss's form.

If a figure is constructed, the sum of its complements is the angle 2R · T, and its cosine is algebraic.  Then (−1)ᵀ is
algebraic, so T is rational, and `bolyai_43_only` gives the rest. -/
theorem bolyai_43_algebraic (gs : GelfondSchneider) (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
        {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
      FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
      ∀ {u v : {X : P // G.Cong X P0 X Q0}} {T : ℝ}, u ≠ v → IsAlgebraic ℚ T →
        DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          ((L.amFrame ax).len ax u.1 v.1) (T * (Real.pi * i ^ 2)) →
        (∀ {n b a}, (G.planeG P0 Q0).Corr u n v b → IsFoot (G.planeG P0 Q0) v b a u →
          Real.tan (Real.pi / 2 * (1 - ang axT Φ a u n)) ^ 2 = T) ∧
        ((∃ (N : ℕ) (a b c : ℕ → {X : P // G.Cong X P0 X Q0}), (∀ k < N,
          RC (G.planeG P0 Q0) {u, v} (a k) ∧ RC (G.planeG P0 Q0) {u, v} (b k) ∧
            RC (G.planeG P0 Q0) {u, v} (c k) ∧ ¬ (G.planeG P0 Q0).Col (a k) (b k) (c k)) ∧
          ∑ k ∈ Finset.range N, μ (a k) (b k) (c k) = T * (Real.pi * i ^ 2)) ↔
            ∃ m n : ℕ, 0 < m ∧ GaussForm n ∧ T = m / n) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨j, hj, hY, Only⟩ := L.bolyai_43_only ax hup hn hS
  have hij := L.unit_one ax hup hn hi hj hX hY
  subst hij
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {μ} hμ hf {u v T} huv hT D => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT', al⟩ := H hPQ axT h9 Φ
  have ar := area_unit axT h9 Φ hi t hT' hμ hf
  have k0 : 0 < Real.pi * i ^ 2 := by positivity
  have r0 := (L.amFrame ax).len_pos ax (fun k => huv (Subtype.ext k))
  have e := (disc_area axT h9 Φ hi t ar hT' r0 _).1 D
  obtain ⟨r, hr⟩ : ∃ r, r = (L.amFrame ax).len ax u.1 v.1 / i := ⟨_, rfl⟩
  have r1 : 0 < r := by rw [hr]; positivity
  have ch : Real.cosh r = 1 + T / 2 := by
    rw [← hr] at e
    have k : T = Real.exp r - 2 + Real.exp (-r) := mul_right_cancel₀ k0.ne' (by rw [e]; ring)
    rw [Real.cosh_eq, k]; ring
  have T0 : 0 < T := by have := one_lt_cosh r1; linarith
  refine ⟨fun {n b a} c f => ?_, ?_, ?_⟩
  · have := (disc_tan axT h9 Φ t hT' hi al ar c f huv _).1 D
    exact (mul_right_cancel₀ k0.ne' this).symm
  · rintro ⟨N, a, b, c, h, sum⟩
    -- T is rational
    have q1 : ANum (Real.cosh r) := by rw [ch]; exact ANum.one.add (ANum.div hT ANum.two)
    have q2 : ANum (Real.sinh r) := anum_sq (by rw [Real.sinh_sq, sq]; exact (q1.mul q1).sub ANum.one)
    obtain ⟨w, nw⟩ : ∃ w, ¬ (G.planeG P0 Q0).Col u v w := by
      by_contra k; push Not at k
      exact Φ.nE (c3 axT huv (k _) (k _) (k _))
    obtain ⟨V, M⟩ := model_exists axT h9 Φ t hT' nw
    have triv : ∀ X Y, (G.planeG P0 Q0).Per X Y Y := fun X Y => per_trivial axT.h1 axT.h2 axT.h3 axT.h4 X Y
    have vu : V u = (1, 0, 0) := by
      have := M.coord (X := u) (ξ := 0) (η := 0) ⟨u, cll axT _ _, fun W _ => triv W u,
        Or.inl ⟨le_rfl, Or.inl rfl, dself axT Φ t u⟩, Or.inl ⟨rfl, rfl⟩⟩
      simpa using this
    have vv : V v = (Real.cosh r, Real.sinh r, 0) := by
      have := M.coord (X := v) (ξ := r) (η := 0) ⟨v, crr axT _ _, fun W _ => triv W v,
        Or.inl ⟨r1.le, Or.inr (orefl axT huv.symm), hr.symm⟩, Or.inl ⟨rfl, rfl⟩⟩
      simpa using this
    have hV : ∀ X ∈ ({u, v} : Set _), VAlg (V X) := fun X hX => by
      rcases hX with k | k
      · rw [k, vu]; exact ⟨ANum.one, ANum.zero, ANum.zero⟩
      · rw [k, vv]; exact ⟨q1, q2, ANum.zero⟩
    have co := fun {X} r => rc_coord_alg axT h9 Φ t hT' M hV (X := X) r
    have s : ∑ k ∈ Finset.range N, Real.pi / 2 * defect axT Φ (a k) (b k) (c k) = T * Real.pi := by
      refine mul_left_cancel₀ (show i ^ 2 ≠ 0 by positivity) ?_
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => ar (a k) (b k) (c k), sum]; ring
    have z := defect_alg_sum axT h9 Φ t hT' M (a := a) (b := b) (c := c) N
      fun k hk => ⟨co (h k hk).1, co (h k hk).2.1, co (h k hk).2.2.1, (h k hk).2.2.2⟩
    rw [s] at z
    obtain ⟨q, hq⟩ := rational_of_gs gs hT z
    have q0 : 0 < q := by rw [← hq] at T0; exact_mod_cast T0
    have eT : T = (q.num.toNat : ℝ) / q.den := by
      have n0 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 q0).le
      have n1 : ((q.num.toNat : ℕ) : ℝ) = q.num := by exact_mod_cast n0
      rw [← hq, n1]; exact_mod_cast (Rat.num_div_den q).symm
    have m0 : 0 < q.num.toNat := by have := Rat.num_pos.2 q0; omega
    have cop : Nat.Coprime q.num.toNat q.den := by
      have := q.reduced
      rwa [show q.num.natAbs = q.num.toNat by have := Rat.num_pos.2 q0; omega] at this
    rw [eT] at D sum
    exact ⟨_, _, m0, (Only hPQ axT Φ hμ hf huv m0 q.pos cop D).1 ⟨N, a, b, c, h, sum⟩, eT⟩
  · rintro ⟨m, n, m0, g, eT⟩
    -- in lowest terms
    have g0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ m0
    obtain ⟨m', hm⟩ := Nat.gcd_dvd_left m n
    obtain ⟨n', hn'⟩ := Nat.gcd_dvd_right m n
    have m1 : 0 < m' := Nat.pos_of_ne_zero fun k => by rw [k, mul_zero] at hm; omega
    have g' : GaussForm n' := GaussForm.of_mul (k := Nat.gcd m n) (by rw [← hn']; exact g)
    have cop : Nat.Coprime m' n' := by
      refine Nat.eq_of_mul_eq_mul_left g0 ?_
      rw [← Nat.gcd_mul_left, ← hm, ← hn', mul_one]
    have eT' : T = m' / n' := by
      have a : (m:ℝ) = Nat.gcd m n * m' := by exact_mod_cast hm
      have b : (n:ℝ) = Nat.gcd m n * n' := by exact_mod_cast hn'
      have g1 : ((Nat.gcd m n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast g0.ne'
      rw [eT, a, b, mul_div_mul_left _ _ g1]
    rw [eT'] at D ⊢
    exact (Only hPQ axT Φ hμ hf huv m1 g'.1 cop D).2 g'

/-- **"Et nonnisi" fails for one irrational tang² z: seven triangles make a circle** (§43).  In every plane of S there is a
circle with a radius uv such that seven right triangles with both legs equal to the radius have together its area.  The third
corner w is constructed from u and v, so ruler and compass square this circle; but its area is T · □ with an irrational
T = tang² z.  By the theorem of Gelfond and Schneider T is transcendental.

For a small radius the seven triangles are greater than the circle, since 7 : 2 > π; for a large one the circle is greater, since
the triangles are less than 7 · □; between them they are equal. -/
theorem bolyai_43_seven (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∃ T : ℝ, 0 < T ∧ Irrational T ∧ (GelfondSchneider → Transcendental ℚ T) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame),
        ∃ u v w : {X : P // G.Cong X P0 X Q0}, u ≠ v ∧ RC (G.planeG P0 Q0) {u, v} w ∧ ¬ (G.planeG P0 Q0).Col v u w ∧
          (G.planeG P0 Q0).Per v u w ∧ (G.planeG P0 Q0).Cong u v u w ∧
          ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ},
            IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
            7 * μ v u w = T * (Real.pi * i ^ 2) ∧
            DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
              ((L.amFrame ax).len ax u.1 v.1) (7 * μ v u w) ∧
            ∀ {n b a}, (G.planeG P0 Q0).Corr u n v b → IsFoot (G.planeG P0 Q0) v b a u →
              Real.tan (Real.pi / 2 * (1 - ang axT Φ a u n)) ^ 2 = T := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨T, T0, T1, e⟩ := seven_root
  have irr := seven_irrational T0 T1 e
  refine ⟨i, hi, hX, T, T0, irr, fun gs alg => ?_, fun {P0 Q0} hPQ axT Φ => ?_⟩
  · -- cos (πT : 7) is algebraic, so (−1)ᵀ is
    have x1 : ANum (T / (4 + T)) := ANum.div alg ((ANum.two.add ANum.two |> fun q => by
      rwa [show (2:ℝ) + 2 = 4 by norm_num] at q : ANum 4).add alg)
    have x2 : ANum (Real.cos (Real.pi * T / 7)) := by
      rw [(seven_double T0 e).1, pow_two]
      exact (ANum.one.sub (x1.mul x1)).div (ANum.one.add (x1.mul x1))
    have z := (alg_cis x2).pow 7
    have : cis (Real.pi * T / 7) ^ 7 = cis (T * Real.pi) := by
      have a := cis_int (Real.pi * T / 7) 7
      rw [show ((7 : ℤ) : ℝ) * (Real.pi * T / 7) = T * Real.pi by push_cast; ring] at a
      rw [a]; exact (zpow_natCast _ 7).symm
    rw [this] at z
    obtain ⟨q, hq⟩ := rational_of_gs gs alg z
    exact irr ⟨q, hq⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  -- the radius r with cosh r = 1 + ½T
  obtain ⟨r, r0, hr⟩ : ∃ r, 0 < r ∧ Real.cosh r = 1 + T / 2 := by
    obtain ⟨r, r0, h⟩ := sinh_surj_pos (Real.sqrt_pos.2 (show 0 < (1 + T / 2) ^ 2 - 1 by nlinarith))
    refine ⟨r, r0, (sq_eq_sq₀ (Real.cosh_pos r).le (by linarith)).1 ?_⟩
    rw [Real.cosh_sq, h, Real.sq_sqrt (by nlinarith)]; ring
  have hOE : Φ.O ≠ Φ.E0 := (ncne axT Φ.nE).2.1
  obtain ⟨v, ov, lv⟩ := t.lay hOE r0
  have huv : Φ.O ≠ v := ov.1.symm
  have ru : RC (G.planeG P0 Q0) {Φ.O, v} Φ.O := .given (by simp)
  have rv : RC (G.planeG P0 Q0) {Φ.O, v} v := .given (by simp)
  obtain ⟨w0, r1, n0, p0⟩ := rc_perp axT h9 ru rv huv
  have h0 := (ncne axT n0).2.1
  obtain ⟨w, rw', ow, cw⟩ := rc_ray axT ru r1 ru rv h0 huv
  have co := col_of_out axT.h3 axT.h4 axT.h6 axT.h7 ow
  have nw : ¬ (G.planeG P0 Q0).Col v Φ.O w := fun k => n0 (by
    have := c3 axT ow.1.symm (cll axT _ _) co (by cp axT k)
    cp axT this)
  have pw : (G.planeG P0 Q0).Per v Φ.O w := per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7
    (per_col axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7
      (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p0) h0.symm (by cp axT co))
  have cv : (G.planeG P0 Q0).Cong Φ.O v Φ.O w := cong_symm axT.h1 axT.h2 cw
  refine ⟨Φ.O, v, w, huv, rw', nw, pw, cv, fun {μ} hμ hf => ?_⟩
  have ar := area_unit axT h9 Φ hi t hT hμ hf
  have sd := seven_defect axT h9 Φ t hT T0 T1 e nw pw cv (by rw [lv]; exact hr)
  have a7 : 7 * μ v Φ.O w = T * (Real.pi * i ^ 2) := by rw [ar]; linear_combination i ^ 2 * sd
  have D : DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
      ((L.amFrame ax).len ax Φ.O.1 v.1) (7 * μ v Φ.O w) := by
    refine (disc_area axT h9 Φ hi t ar hT ((L.amFrame ax).len_pos ax fun k => huv (Subtype.ext k)) _).2 ?_
    rw [a7, lv]
    have := Real.cosh_eq r
    rw [hr] at this
    linear_combination (2 * (Real.pi * i ^ 2)) * this
  refine ⟨a7, D, fun {n b a} c f => ?_⟩
  have k0 : 0 < Real.pi * i ^ 2 := by positivity
  rw [a7] at D
  exact (mul_right_cancel₀ k0.ne' ((disc_tan axT h9 Φ t hT hi al ar c f huv _).1 D)).symm

end LFrame

end Tarski
end Bolyai.Absolute
