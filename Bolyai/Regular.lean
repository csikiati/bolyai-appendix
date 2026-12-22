import Bolyai.Gauss

/-!
# Regular polygons equal to a given figure (§43): not for n = 3

"Et potest quaevis figura rectilinea in polygonum regulare n laterum geometrice converti,
siquidem n sub formam GAUSSianam cadat."  For n = 3 this is not so.

* `tower`, `cos_forty`: cos 40° is not given by square roots;
* `solve3`, `rc_coord`: ruler and compass in the plane of S do not lead out of the coordinates
  given by square roots;
* `no_forty`, `equi_forty`: the triangle with the angles R, ⅙R, ⅙R and the equilateral one of
  the same area, whose angles are 40°;
* `LFrame.bolyai_43_regular`: the counterexample.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### 40° is not given by square roots -/

section Tower

/-- A set of real numbers closed under the four operations. -/
structure IsField (F : ℝ → Prop) : Prop where
  one : F 1
  sub : ∀ {x y}, F x → F y → F (x - y)
  mul : ∀ {x y}, F x → F y → F (x * y)
  inv : ∀ {x}, F x → F x⁻¹

namespace IsField

variable {F : ℝ → Prop} (h : IsField F)
include h

theorem zero : F 0 := by have := h.sub h.one h.one; rwa [sub_self] at this

theorem neg {x : ℝ} (a : F x) : F (-x) := by have := h.sub h.zero a; rwa [zero_sub] at this

theorem add {x y : ℝ} (a : F x) (b : F y) : F (x + y) := by
  have := h.sub a (h.neg b); rwa [sub_neg_eq_add] at this

/-- **With one square root more.** -/
theorem adjoin {w : ℝ} (hw : F (w ^ 2)) (n : ¬ F w) : IsField fun x => ∃ u v, F u ∧ F v ∧ x = u + v * w := by
  refine ⟨⟨1, 0, h.one, h.zero, by ring⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a - c, b - d, h.sub ha hc, h.sub hb hd, by ring⟩
  · rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a * c + b * d * w ^ 2, a * d + b * c, h.add (h.mul ha hc) (h.mul (h.mul hb hd) hw),
      h.add (h.mul ha hd) (h.mul hb hc), by ring⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    by_cases z : a = 0 ∧ b = 0
    · exact ⟨0, 0, h.zero, h.zero, by rw [z.1, z.2]; simp⟩
    -- the norm is not 0
    have k : a ^ 2 - b ^ 2 * w ^ 2 ≠ 0 := fun e => by
      have b0 : b ≠ 0 := fun b0 => z ⟨by rw [b0] at e; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith), b0⟩
      have e2 : (a - b * w) * (a + b * w) = 0 := by linear_combination e
      have q := h.mul ha (h.inv hb)
      rcases mul_eq_zero.1 e2 with e3 | e3
      · refine n ?_
        rwa [show a * b⁻¹ = w by rw [← div_eq_mul_inv, div_eq_iff b0]; linarith] at q
      · refine n ?_
        have q' := h.neg q
        rwa [show -(a * b⁻¹) = w by
          rw [← div_eq_mul_inv, ← neg_div, div_eq_iff b0]; linarith] at q'
    have fk : F (a ^ 2 - b ^ 2 * w ^ 2) := by
      rw [sq a, sq b]; exact h.sub (h.mul ha ha) (h.mul (h.mul hb hb) hw)
    have s : a + b * w ≠ 0 := fun e => k (by linear_combination (a - b * w) * e)
    refine ⟨a * (a ^ 2 - b ^ 2 * w ^ 2)⁻¹, -(b * (a ^ 2 - b ^ 2 * w ^ 2)⁻¹), h.mul ha (h.inv fk),
      h.neg (h.mul hb (h.inv fk)), ?_⟩
    field_simp; ring

end IsField

/-- The equation y³ − 3y + 1 = 0 of 2 cos 40° has no root in F. -/
def NoRoot (F : ℝ → Prop) : Prop := ∀ y, F y → y ^ 3 - 3 * y + 1 ≠ 0

/-- **A square root does not help to solve this equation of the third degree**: with u + vw also u − vw
would be a root, and then −2u. -/
theorem noRoot_adjoin {F : ℝ → Prop} (h : IsField F) (r : NoRoot F) {w : ℝ} (hw : F (w ^ 2)) (n : ¬ F w) :
    NoRoot fun x => ∃ u v, F u ∧ F v ∧ x = u + v * w := by
  rintro _ ⟨u, v, hu, hv, rfl⟩ e
  -- the parts with and without w
  have three : F 3 := by
    have := h.add (h.add h.one h.one) h.one; norm_num at this; exact this
  obtain ⟨p, hp⟩ : ∃ p, p = u ^ 3 + 3 * u * v ^ 2 * w ^ 2 - 3 * u + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 3 * u ^ 2 * v + v ^ 3 * w ^ 2 - 3 * v := ⟨_, rfl⟩
  have e1 : p + q * w = 0 := by rw [hp, hq]; linear_combination e
  have v2 := h.mul hv hv
  have u2 := h.mul hu hu
  have fp : F p := by
    have := h.add (h.sub (h.add (h.mul u2 hu) (h.mul (h.mul (h.mul three hu) v2) hw)) (h.mul three hu)) h.one
    rw [hp]; convert this using 1; ring
  have fq : F q := by
    have := h.sub (h.add (h.mul (h.mul three u2) hv) (h.mul (h.mul v2 hv) hw)) (h.mul three hv)
    rw [hq]; convert this using 1; ring
  have q0 : q = 0 := by
    by_contra k
    refine n ?_
    have := h.neg (h.mul fp (h.inv fq))
    rwa [show -(p * q⁻¹) = w by
      rw [← div_eq_mul_inv, ← neg_div, div_eq_iff k]; linarith] at this
  have p0 : p = 0 := by rw [q0] at e1; linarith
  by_cases v0 : v = 0
  · refine r u hu ?_
    rw [hp, v0] at p0; linarith
  · have g : 3 * u ^ 2 + v ^ 2 * w ^ 2 - 3 = 0 := by
      refine (mul_eq_zero.1 (show v * (3 * u ^ 2 + v ^ 2 * w ^ 2 - 3) = 0 by rw [← q0, hq]; ring)).resolve_left v0
    refine r (-2 * u) ?_ ?_
    · have := h.neg (h.add hu hu); rwa [show -(u + u) = -2 * u by ring] at this
    · rw [hp] at p0; linear_combination p0 - 3 * u * g

/-- The rational numbers. -/
theorem rat_field : IsField fun x => ∃ q : ℚ, (q : ℝ) = x := by
  refine ⟨⟨1, by simp⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a - b, by push_cast; ring⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by push_cast; ring⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by push_cast; ring⟩

theorem rat_noRoot : NoRoot fun x => ∃ q : ℚ, (q : ℝ) = x := by
  rintro _ ⟨q, rfl⟩ e
  have e' : q ^ 3 - 3 * q + 1 = 0 := by exact_mod_cast e
  have hq : q = q.num / q.den := (Rat.num_div_den q).symm
  have e2 : (q.num : ℚ) ^ 3 - 3 * q.num * q.den ^ 2 + q.den ^ 3 = 0 := by
    rw [hq] at e'; field_simp at e'; linarith
  have e3 : q.num ^ 3 - 3 * q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by exact_mod_cast e2
  have co : IsCoprime q.num (q.den : ℤ) := Rat.isCoprime_num_den q
  have d1 : IsUnit (q.den : ℤ) := (co.pow_left (m := 3)).symm.isUnit_of_dvd' (dvd_refl _)
    ⟨3 * q.num * q.den - (q.den : ℤ) ^ 2, by linear_combination e3⟩
  have n1 : IsUnit q.num := (co.pow_right (n := 3)).isUnit_of_dvd' (dvd_refl _)
    ⟨3 * (q.den : ℤ) ^ 2 - q.num ^ 2, by linear_combination e3⟩
  rcases Int.isUnit_iff.1 d1 with a | a <;> rcases Int.isUnit_iff.1 n1 with b | b <;>
    rw [a, b] at e3 <;> norm_num at e3

/-- Every number given by square roots lies in a field without a root. -/
theorem tower {x : ℝ} (hx : QNum x) : ∀ F : ℝ → Prop, IsField F → NoRoot F →
    ∃ F' : ℝ → Prop, IsField F' ∧ NoRoot F' ∧ (∀ y, F y → F' y) ∧ F' x := by
  induction hx with
  | one => exact fun F h r => ⟨F, h, r, fun _ => id, h.one⟩
  | sub _ _ a b =>
    intro F h r
    obtain ⟨F1, h1, r1, s1, m1⟩ := a F h r
    obtain ⟨F2, h2, r2, s2, m2⟩ := b F1 h1 r1
    exact ⟨F2, h2, r2, fun y hy => s2 y (s1 y hy), h2.sub (s2 _ m1) m2⟩
  | mul _ _ a b =>
    intro F h r
    obtain ⟨F1, h1, r1, s1, m1⟩ := a F h r
    obtain ⟨F2, h2, r2, s2, m2⟩ := b F1 h1 r1
    exact ⟨F2, h2, r2, fun y hy => s2 y (s1 y hy), h2.mul (s2 _ m1) m2⟩
  | inv _ a =>
    intro F h r
    obtain ⟨F1, h1, r1, s1, m1⟩ := a F h r
    exact ⟨F1, h1, r1, s1, h1.inv m1⟩
  | @sqrt x x0 _ a =>
    intro F h r
    obtain ⟨F1, h1, r1, s1, m1⟩ := a F h r
    by_cases k : F1 √x
    · exact ⟨F1, h1, r1, s1, k⟩
    · have hw : F1 (√x ^ 2) := by rwa [Real.sq_sqrt x0]
      exact ⟨_, h1.adjoin hw k, noRoot_adjoin h1 r1 hw k, fun y hy => ⟨y, 0, s1 y hy, h1.zero, by ring⟩,
        ⟨0, 1, h1.zero, h1.one, by ring⟩⟩

/-- **cos 40° is not given by square roots** (40° = 4/9 R). -/
theorem cos_forty : ¬ QNum (Real.cos (Real.pi / 2 * (4 / 9))) := fun h => by
  obtain ⟨F, hF, r, -, m⟩ := tower (h.add h) _ rat_field rat_noRoot
  refine r _ m ?_
  have e := Real.cos_three_mul (Real.pi / 2 * (4 / 9))
  rw [show 3 * (Real.pi / 2 * (4 / 9)) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at e
  linear_combination -2 * e

end Tower

/-! ### Ruler and compass in coordinates -/

section Coordinates

/-- Three coordinates given by square roots. -/
def VNum (v : ℝ × ℝ × ℝ) : Prop := QNum v.1 ∧ QNum v.2.1 ∧ QNum v.2.2

theorem VNum.crs {u v : ℝ × ℝ × ℝ} (h : VNum u) (k : VNum v) : VNum (crs u v) :=
  ⟨(h.2.1.mul k.2.2).sub (h.2.2.mul k.2.1), (h.2.2.mul k.1).sub (h.1.mul k.2.2),
    (h.1.mul k.2.1).sub (h.2.1.mul k.1)⟩

theorem VNum.dot {u v : ℝ × ℝ × ℝ} (h : VNum u) (k : VNum v) : QNum (dot u v) :=
  ((h.1.mul k.1).add (h.2.1.mul k.2.1)).add (h.2.2.mul k.2.2)

theorem VNum.fm {u v : ℝ × ℝ × ℝ} (h : VNum u) (k : VNum v) : QNum (fm u v) :=
  ((h.1.mul k.1).sub (h.2.1.mul k.2.1)).sub (h.2.2.mul k.2.2)

/-- (o₁, −o₂, −o₃), so that the ordinary product with it is the product of the model. -/
def refl3 (o : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (o.1, -o.2.1, -o.2.2)

theorem dot_refl3 (o x : ℝ × ℝ × ℝ) : dot (refl3 o) x = fm o x := by simp only [dot, refl3, fm]; ring

theorem VNum.refl3 {o : ℝ × ℝ × ℝ} (h : VNum o) : VNum (refl3 o) := ⟨h.1, h.2.1.neg, h.2.2.neg⟩

theorem qnum_sq {x : ℝ} (h : QNum (x ^ 2)) : QNum x := by
  have := QNum.sqrt (sq_nonneg x) h
  rw [Real.sqrt_sq_eq_abs] at this
  rcases abs_choice x with e | e <;> rw [e] at this
  · exact this
  · have := this.neg; rwa [neg_neg] at this

theorem dot_pos {w : ℝ × ℝ × ℝ} (h : w ≠ 0) : 0 < dot w w := by
  have a := mul_self_nonneg w.1
  have b := mul_self_nonneg w.2.1
  have c := mul_self_nonneg w.2.2
  by_contra k
  simp only [dot] at k
  refine h ?_
  ext
  · exact mul_self_eq_zero.1 (by linarith)
  · exact mul_self_eq_zero.1 (by linarith)
  · exact mul_self_eq_zero.1 (by linarith)

/-- **Two planes and the surface ww = 1**: their common points have coordinates given by square roots. -/
theorem solve3 {n1 n2 x : ℝ × ℝ × ℝ} {k1 k2 : ℝ} (h1 : VNum n1) (h2 : VNum n2) (q1 : QNum k1) (q2 : QNum k2)
    (e1 : dot n1 x = k1) (e2 : dot n2 x = k2) (n : crs n1 n2 ≠ 0) (hx : fm x x = 1) : VNum x := by
  obtain ⟨w, hw⟩ : ∃ w, w = crs n1 n2 := ⟨_, rfl⟩
  have vw : VNum w := by rw [hw]; exact h1.crs h2
  rw [← hw] at n
  have m0 := dot_pos n
  obtain ⟨m, hm⟩ : ∃ m, m = dot w w := ⟨_, rfl⟩
  rw [← hm] at m0
  have qm : QNum m := by rw [hm]; exact vw.dot vw
  obtain ⟨s, hs⟩ : ∃ s, s = dot w x / m := ⟨_, rfl⟩
  have u1 := h2.crs vw
  have u2 := vw.crs h1
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ × ℝ, p = ((k1 * (crs n2 w).1 + k2 * (crs w n1).1) / m,
    (k1 * (crs n2 w).2.1 + k2 * (crs w n1).2.1) / m, (k1 * (crs n2 w).2.2 + k2 * (crs w n1).2.2) / m) := ⟨_, rfl⟩
  have vp : VNum p := by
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
  have qa : QNum a := by rw [ha]; exact vw.fm vw
  have qb : QNum b := by rw [hb]; exact QNum.two.mul (vp.fm vw)
  have qc : QNum c := by rw [hc]; exact (vp.fm vp).sub QNum.one
  have eq : a * s ^ 2 + b * s + c = 0 := by
    rw [ha, hb, hc]
    simp only [fm] at hx ⊢
    rw [x1, x2, x3] at hx
    linear_combination hx
  have qs : QNum s := by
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
    · have r : QNum (2 * a * s + b) := qnum_sq (by
        have := (qb.mul qb).sub (((QNum.two.mul QNum.two).mul qa).mul qc)
        rwa [show b * b - 2 * 2 * a * c = (2 * a * s + b) ^ 2 by linear_combination (-4 * a) * eq] at this)
      have := (r.sub qb).div (QNum.two.mul qa)
      rwa [show (2 * a * s + b - b) / (2 * a) = s by field_simp; ring] at this
  exact ⟨by rw [x1]; exact vp.1.add (qs.mul vw.1), by rw [x2]; exact vp.2.1.add (qs.mul vw.2.1),
    by rw [x3]; exact vp.2.2.add (qs.mul vw.2.2)⟩

/-- If the cross product is 0, what is on the one plane through 0 is on the other. -/
theorem crs_zero {a b : ℝ × ℝ × ℝ} (h : crs a b = 0) (x : ℝ × ℝ × ℝ) :
    dot a x * dot b b = dot a b * dot b x := by
  have h1 : (crs a b).1 = 0 := by rw [h]; rfl
  have h2 : (crs a b).2.1 = 0 := by rw [h]; rfl
  have h3 : (crs a b).2.2 = 0 := by rw [h]; rfl
  simp only [crs] at h1 h2 h3
  simp only [dot]
  linear_combination (x.2.1 * b.2.2 - x.2.2 * b.2.1) * h1 + (x.2.2 * b.1 - x.1 * b.2.2) * h2 +
    (x.1 * b.2.1 - x.2.1 * b.1) * h3

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar) {A0 B0 N0 : P} {V : P → ℝ × ℝ × ℝ} (M : Model G d A0 B0 N0 V)
include ax h9 t hS M

/-- **Three points are on a line exactly when their determinant is 0.** -/
theorem col_iff_dt (A B X : P) : G.Col A B X ↔ dt (V A) (V B) (V X) = 0 := by
  have cm := dcomm ax Φ t
  have gr : dt (V A) (V B) (V X) ^ 2 = 1 + 2 * Real.cosh (d A B) * Real.cosh (d B X) * Real.cosh (d A X) -
      Real.cosh (d A B) ^ 2 - Real.cosh (d B X) ^ 2 - Real.cosh (d A X) ^ 2 := by
    rw [dt_sq, M.one, M.one, M.one, ← M.dist, ← M.dist, ← M.dist]; ring
  constructor
  · intro k
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    rw [gr]
    have flat : ∀ {p q : ℝ}, 1 + 2 * Real.cosh p * Real.cosh q * Real.cosh (p + q) - Real.cosh p ^ 2 -
        Real.cosh q ^ 2 - Real.cosh (p + q) ^ 2 = 0 := fun {p q} => by
      rw [Real.cosh_add]
      have a := Real.cosh_sq p
      have b := Real.cosh_sq q
      linear_combination (Real.sinh q ^ 2) * a + (Real.cosh p ^ 2 - 1) * b
    rcases k with b | b | b
    · rw [t.add b]; exact flat
    · have := flat (p := d B X) (q := d X A)
      rw [← t.add b, cm X A, cm B A] at this; linarith
    · have := flat (p := d X A) (q := d A B)
      rw [← t.add b, cm X A, cm X B] at this; linarith
  · intro k
    by_contra n
    rw [k] at gr
    have l := law_cos ax h9 Φ t hS n
    obtain ⟨h1, h2, -⟩ := ncne ax n
    have s1 := LFrame.sinh_pos_of_pos (t.pos h1)
    have s2 := LFrame.sinh_pos_of_pos (t.pos h2)
    have a1 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := X) n
    have a2 := Φ.ameas_lt_two ax h9 (A := B) (B := A) (C := X) n
    have pi0 := half_pos Real.pi_pos
    have s3 := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 a1) (by linarith [mul_lt_mul_of_pos_left a2 pi0])
    have c1 := Real.cosh_sq (d A B)
    have c2 := Real.cosh_sq (d A X)
    have e := Real.sin_sq_add_cos_sq (Real.pi / 2 * ang ax Φ B A X)
    have z : (Real.sinh (d A B) * Real.sinh (d A X) * Real.sin (Real.pi / 2 * ang ax Φ B A X)) ^ 2 = 0 := by
      rw [l] at gr
      linear_combination -gr + (Real.sinh (d A B) * Real.sinh (d A X)) ^ 2 * e -
        (Real.cosh (d A X) ^ 2 - 1) * c1 - Real.sinh (d A B) ^ 2 * c2
    have := mul_pos (mul_pos s1 s2) s3
    exact (pow_pos this 2).ne' z

omit h9 hS in
theorem model_inj {X Y : P} (h : V X = V Y) : X = Y := by
  by_contra k
  have e := M.dist X Y
  rw [h, M.one] at e
  have := one_lt_cosh (t.pos k)
  linarith

/-- **Ruler and compass do not lead out of the numbers given by square roots.** -/
theorem rc_coord {S : Set P} (hV : ∀ X ∈ S, VNum (V X)) {X : P} (r : RC G S X) : VNum (V X) := by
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
    refine solve3 (a.crs b) (c.crs d') QNum.zero QNum.zero ((dc _ _ _).trans (col.1 k1))
      ((dc _ _ _).trans (col.1 k2)) (fun z => hn ?_) (M.one X)
    have p := dot_pos (ne0 hCD)
    have on : ∀ Y, dt (V C) (V D) (V Y) = 0 → G.Col A B Y := fun Y h => col.2 (by
      have := crs_zero z (V Y)
      rw [dc (V A) (V B) (V Y), dc (V C) (V D) (V Y), h, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right p.ne')
    exact ⟨on C (by simp only [dt, dot, crs]; ring), on D (by simp only [dt, dot, crs]; ring)⟩
  | @lc A B O C D X _ _ _ _ _ hAB k1 e a b o c d' =>
    refine solve3 (a.crs b) o.refl3 QNum.zero (c.fm d') ((dc _ _ _).trans (col.1 k1))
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
    refine solve3 o.refl3 o'.refl3 (c.fm d') (c'.fm d'') (by rw [dot_refl3, ← M.dist, ← M.dist, t.cong e])
      (by rw [dot_refl3, ← M.dist, ← M.dist, t.cong e']) (fun z => ?_) (M.one X)
    refine ne0 hO ?_
    have h1 : (crs (refl3 (V O)) (refl3 (V O'))).1 = 0 := by rw [z]; rfl
    have h2 : (crs (refl3 (V O)) (refl3 (V O'))).2.1 = 0 := by rw [z]; rfl
    have h3 : (crs (refl3 (V O)) (refl3 (V O'))).2.2 = 0 := by rw [z]; rfl
    simp only [crs, refl3] at h1 h2 h3
    ext <;> simp only [crs, Prod.fst_zero, Prod.snd_zero] <;> linarith

/-- The angles between such points have cosines given by square roots. -/
theorem ang_coord {X Y Z : P} (x : VNum (V X)) (y : VNum (V Y)) (z : VNum (V Z)) (n : ¬ G.Col Y X Z) :
    QNum (Real.cos (Real.pi / 2 * ang ax Φ X Y Z)) := by
  have l := law_cos ax h9 Φ t hS n
  obtain ⟨h1, h2, -⟩ := ncne ax n
  have s1 := LFrame.sinh_pos_of_pos (t.pos h1)
  have s2 := LFrame.sinh_pos_of_pos (t.pos h2)
  have q : ∀ {A B}, VNum (V A) → VNum (V B) → QNum (Real.cosh (d A B)) := fun {A B} a b => by
    rw [M.dist]; exact a.fm b
  have sh : ∀ {A B}, VNum (V A) → VNum (V B) → QNum (Real.sinh (d A B)) := fun {A B} a b => qnum_sq (by
    rw [Real.sinh_sq, sq]; exact ((q a b).mul (q a b)).sub QNum.one)
  have := (((q y x).mul (q y z)).sub (q x z)).div ((sh y x).mul (sh y z))
  rwa [show (Real.cosh (d Y X) * Real.cosh (d Y Z) - Real.cosh (d X Z)) / (Real.sinh (d Y X) * Real.sinh (d Y Z)) =
    Real.cos (Real.pi / 2 * ang ax Φ X Y Z) by rw [l]; field_simp; ring] at this

end Coordinates

/-! ### The triangle with the angles R, ⅙R, ⅙R and the equilateral one -/

section Forty

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d) (hS : G.SPar)
include ax h9 t hS

/-- A right triangle with any two angles whose sum is less than R, and its sides. -/
theorem tri_angles {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) : ∃ A B C, ¬ G.Col A C B ∧ G.Per A C B ∧
    ang ax Φ B A C = a ∧ ang ax Φ A B C = b ∧
    Real.cosh (d B C) * Real.sin (Real.pi / 2 * b) = Real.cos (Real.pi / 2 * a) ∧
    Real.cosh (d A C) * Real.sin (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * b) ∧
    Real.cosh (d A B) * (Real.sin (Real.pi / 2 * a) * Real.sin (Real.pi / 2 * b)) =
      Real.cos (Real.pi / 2 * a) * Real.cos (Real.pi / 2 * b) := by
  have pi0 := half_pos Real.pi_pos
  have k := mul_lt_mul_of_pos_left ab pi0
  obtain ⟨A, B, C, n, p, e1, e2⟩ := right_angles ax h9 Φ t hS (a := Real.pi / 2 * a) (g := Real.pi / 2 * (1 - b))
    (mul_pos pi0 a0) (by linarith) (by linarith [mul_pos pi0 b0])
  have ea : ang ax Φ B A C = a := mul_left_cancel₀ pi0.ne' e1
  have ed : a + defect ax Φ A C B = 1 - b := mul_left_cancel₀ pi0.ne' (by rw [mul_add]; exact e2)
  have D := (defect_right ax h9 Φ hS n p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have eb : ang ax Φ A B C = b := by linarith
  have n' : ¬ G.Col B C A := fun k => n (by cp ax k)
  have s1 := trig_sin ax h9 Φ t hS n p
  have c1 := trig_cos ax h9 Φ t hS n p
  have s2 := trig_sin ax h9 Φ t hS n' (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  have c2 := trig_cos ax h9 Φ t hS n' (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  have cd := dcomm ax Φ t B A
  rw [cd] at s2 c2
  rw [ea] at s1 c1
  rw [eb] at s2 c2
  have x0 := LFrame.sinh_pos_of_pos (t.pos (ncne ax n).2.1)
  have f1 : Real.cosh (d B C) * Real.sin (Real.pi / 2 * b) = Real.cos (Real.pi / 2 * a) := by
    refine mul_right_cancel₀ x0.ne' ?_
    rw [c1, s2]; ring
  have f2 : Real.cosh (d A C) * Real.sin (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * b) := by
    refine mul_right_cancel₀ x0.ne' ?_
    rw [c2, s1]; ring
  exact ⟨A, B, C, n, p, ea, eb, f1, f2, by rw [t.pyth n p, ← f1, ← f2]; ring⟩

/-- The equilateral triangle with the angles 40°. -/
theorem equi_forty : ∃ A B C, ¬ G.Col A B C ∧ G.Cong A B B C ∧ G.Cong B C C A ∧ defect ax Φ A B C = 2 / 3 := by
  obtain ⟨A, B, C, n, p, ea, eb, f1, -, f3⟩ := tri_angles ax h9 Φ t hS (a := 2 / 9) (b := 4 / 9) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨Q, mQ⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C B
  have eQ : G.Cong A B A Q := by
    obtain ⟨Z, mZ, eZ⟩ := p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mZ mQ] at eZ; exact eZ
  have m := defect_isArea ax h9 Φ hS
  obtain ⟨nQ, -, e⟩ := iso_of_right ax h9 Φ m n mQ eQ
  have D := (defect_right ax h9 Φ hS n p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have df : defect ax Φ A B Q = 2 / 3 := by rw [e]; linarith
  -- bq = ab
  have bq : d B Q = d B C + d B C := by
    have a1 := t.add mQ.1
    have a2 := t.cong mQ.2
    rw [a1, ← a2]
  have pi0 := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = Real.pi / 2 * (2 / 9) := ⟨_, rfl⟩
  have e2 : Real.pi / 2 * (4 / 9) = 2 * u := by rw [hu]; ring
  rw [← hu, e2] at f1 f3
  have su : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by rw [hu]; positivity) (by rw [hu]; linarith)
  have cu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  rw [Real.sin_two_mul] at f1 f3
  rw [Real.cos_two_mul] at f3
  have g1 : Real.cosh (d B C) * (2 * Real.sin u) = 1 :=
    mul_right_cancel₀ cu.ne' (by linear_combination f1)
  have g2 : Real.cosh (d A B) * (2 * Real.sin u ^ 2) = 2 * Real.cos u ^ 2 - 1 :=
    mul_right_cancel₀ cu.ne' (by linear_combination f3)
  have sc := Real.sin_sq_add_cos_sq u
  have g3 : Real.cosh (d B Q) = Real.cosh (d A B) := by
    rw [bq, ← two_mul, Real.cosh_two_mul, Real.sinh_sq]
    refine mul_right_cancel₀ (show 2 * Real.sin u ^ 2 ≠ 0 by positivity) ?_
    rw [g2]
    linear_combination (Real.cosh (d B C) * (2 * Real.sin u) + 1) * g1 - 2 * sc
  have hAB := (ncne ax n).2.1
  have hBQ : B ≠ Q := (ncne ax nQ).2.1
  have eBQ : d B Q = d A B := cosh_inj (t.pos hBQ) (t.pos hAB) g3
  refine ⟨A, B, Q, fun k => nQ (by cp ax k), t.eq eBQ.symm, t.eq ?_, df⟩
  rw [eBQ, t.cong eQ]; exact dcomm ax Φ t A Q

omit ax h9 t hS in
theorem gauss_three : GaussForm 3 := by
  refine ⟨by norm_num, fun q hq hd => Or.inr ⟨⟨1, ?_⟩, ?_⟩⟩
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hd]; norm_num
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hd]; norm_num

/-- **Bolyai's last sentence on figures fails for n = 3**, in one plane. -/
theorem no_forty : ∃ A B C, ¬ G.Col A C B ∧ ang ax Φ A C B = 1 ∧ ang ax Φ B A C = 1 / 6 ∧ ang ax Φ A B C = 1 / 6 ∧
    defect ax Φ A C B = 2 / 3 ∧
    ∀ X Y Z, RC G {A, B, C} X → RC G {A, B, C} Y → RC G {A, B, C} Z → ¬ G.Col X Y Z → G.Cong X Y Y Z →
      G.Cong Y Z Z X → defect ax Φ X Y Z ≠ 2 / 3 := by
  obtain ⟨A, B, C, n, p, ea, eb, f1, f2, -⟩ := tri_angles ax h9 Φ t hS (a := 1 / 6) (b := 1 / 6) (by norm_num)
    (by norm_num) (by norm_num)
  have D := (defect_right ax h9 Φ hS n p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  refine ⟨A, B, C, n, ang_right ax h9 Φ p (ncne ax n).1 (ncne ax n).2.2.symm, ea, eb, by linarith,
    fun X Y Z x y z nX e1 e2 df => ?_⟩
  -- cos 15° and sin 15° are given by square roots
  have pi0 := Real.pi_pos
  have q1 := gauss_cos gauss_three.two_mul.two_mul.two_mul 1
  rw [show ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 * (2 * (2 * 3)) : ℕ) : ℝ)) = Real.pi / 2 * (1 / 6) by
    push_cast; ring] at q1
  have s0 : 0 < Real.sin (Real.pi / 2 * (1 / 6)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have q2 : QNum (Real.sin (Real.pi / 2 * (1 / 6))) := qnum_sq (by
    rw [Real.sin_sq, sq]; exact QNum.one.sub (q1.mul q1))
  -- the coordinates with the axis ca
  have n0 : ¬ G.Col C A B := fun k => n (by cp ax k)
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n0
  obtain ⟨hAC, hAB, hCB⟩ := ncne ax n
  have ch : ∀ {W}, Real.cosh (d W C) * Real.sin (Real.pi / 2 * (1 / 6)) = Real.cos (Real.pi / 2 * (1 / 6)) →
      QNum (Real.cosh (d W C)) ∧ QNum (Real.sinh (d W C)) := fun {W} h => by
    have a : QNum (Real.cosh (d W C)) := by rw [eq_div_of_mul_eq s0.ne' h]; exact q1.div q2
    exact ⟨a, qnum_sq (by rw [Real.sinh_sq, sq]; exact (a.mul a).sub QNum.one)⟩
  obtain ⟨a1, a2⟩ := ch f2
  obtain ⟨b1, b2⟩ := ch f1
  have cA := dcomm ax Φ t A C
  have cB := dcomm ax Φ t B C
  have triv : ∀ X Y, G.Per X Y Y := fun X Y => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 X Y
  have vC : V C = (1, 0, 0) := by
    have := M.coord (X := C) (ξ := 0) (η := 0) ⟨C, cll ax _ _, fun W _ => triv W C,
      Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t C⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have vA : V A = (Real.cosh (d C A), Real.sinh (d C A), 0) := by
    have := M.coord (X := A) (ξ := d C A) (η := 0) ⟨A, crr ax _ _, fun W _ => triv W A,
      Or.inl ⟨dnn ax Φ t _ _, Or.inr (orefl ax hAC), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have vB : V B = (Real.cosh (d C B), 0, Real.sinh (d C B)) := by
    have := M.coord (X := B) (ξ := 0) (η := d C B) ⟨C, cll ax _ _,
      foot_all ax hAC.symm (cll ax _ _) (crr ax _ _) hAC p, Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t C⟩,
      Or.inr (Or.inl ⟨t.pos hCB, os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n0, rfl⟩)⟩
    simpa using this
  have hV : ∀ X ∈ ({A, B, C} : Set P), VNum (V X) := fun X hX => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with k | k | k
    · rw [k, vA, ← cA]; exact ⟨a1, a2, QNum.zero⟩
    · rw [k, vB, ← cB]; exact ⟨b1, QNum.zero, b2⟩
    · rw [k, vC]; exact ⟨QNum.one, QNum.zero, QNum.zero⟩
  have cx := rc_coord ax h9 Φ t hS M hV x
  have cy := rc_coord ax h9 Φ t hS M hV y
  have cz := rc_coord ax h9 Φ t hS M hV z
  -- the angles are equal, so each is 4/9 R
  have nX' : ¬ G.Col Y X Z := fun k => nX (by cp ax k)
  have i1 : ang ax Φ Y X Z = ang ax Φ Z Y X := ang_cong ax Φ nX (by cg ax e1) (by
    have := cong_trans ax.h1 ax.h2 e1 e2; cg ax this) (by cg ax e2)
  have i2 : ang ax Φ X Y Z = ang ax Φ Y Z X := ang_cong ax Φ nX' (by
    have := e1; cg ax this) (by cg ax e2) (by have := cong_trans ax.h1 ax.h2 e1 e2; cg ax this)
  have r1 := ang_comm ax Φ (X := X) (Y := Y) (Z := Z) nX'
  have r2 := ang_comm ax Φ (X := X) (Y := Z) (Z := Y) (fun k => nX (by cp ax k))
  rw [defect_nc ax Φ nX] at df
  have v : ang ax Φ X Y Z = 4 / 9 := by linarith
  have := ang_coord ax h9 Φ t hS M cx cy cz nX'
  rw [v] at this
  exact cos_forty this

end Forty

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **The last sentence of §43 on figures is not true for n = 3**: "Et potest quaevis figura rectilinea in
polygonum regulare n laterum geometrice converti, siquidem n sub formam GAUSSianam cadat."

In every plane of S there is a triangle abc with the angles R, ⅙R, ⅙R.  There is an equilateral triangle of
the same area, for every area; but ruler and compass do not lead from a, b, c to any such triangle: its
angles would be 4/9 R = 40°, and 40° cannot be constructed from a figure given by square roots.  The number
3 = 2¹ + 1 is of Gauss's form. -/
theorem bolyai_43_regular (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) {o e z : {X : P // G.Cong X P0 X Q0}}
    (nz : ¬ (G.planeG P0 Q0).Col o e z) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame) :
    GaussForm 3 ∧ ∃ a b c, ¬ (G.planeG P0 Q0).Col a c b ∧ Φ.ameas axT a c b = 1 ∧
      Φ.ameas axT b a c = 1 / 6 ∧ Φ.ameas axT a b c = 1 / 6 ∧
      (∃ x y w, ¬ (G.planeG P0 Q0).Col x y w ∧ (G.planeG P0 Q0).Cong x y y w ∧
        (G.planeG P0 Q0).Cong y w w x ∧ ∀ μ, IsArea (G.planeG P0 Q0) μ → μ x y w = μ a c b) ∧
      ∀ x y w, RC (G.planeG P0 Q0) {a, b, c} x → RC (G.planeG P0 Q0) {a, b, c} y →
        RC (G.planeG P0 Q0) {a, b, c} w → ¬ (G.planeG P0 Q0).Col x y w →
        (G.planeG P0 Q0).Cong x y y w → (G.planeG P0 Q0).Cong y w w x →
        ∀ μ, IsArea (G.planeG P0 Q0) μ → μ x y w ≠ μ a c b := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ nz
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ nz
  obtain ⟨i, -, -, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  obtain ⟨a, b, c, n, e1, e2, e3, df, no⟩ := no_forty axT h9 Φ t hT
  obtain ⟨x, y, w, n', c1, c2, d'⟩ := equi_forty axT h9 Φ t hT
  refine ⟨gauss_three, a, b, c, n, e1, e2, e3, ⟨x, y, w, n', c1, c2, fun μ m => ?_⟩,
    fun x y w rx ry rw' nx c1 c2 μ m k => ?_⟩
  · exact ((bolyai_42_iff axT h9 Φ hT m).1 _ _ _ _ _ _).2 (d'.trans df.symm)
  · exact no x y w rx ry rw' nx c1 c2 ((((bolyai_42_iff axT h9 Φ hT m).1 _ _ _ _ _ _).1 k).trans df)

end LFrame

end Tarski
end Bolyai.Absolute
