import Mathlib

/-!
# Bolyai János, Appendix (1832), §29 — the angle of parallelism

§29: "Si bam = R, ab = y, et bn|||am sit; erit in S, Y = cot ½u."
With a right angle at a and ab = y, let bn be the parallel (|||) to am through b, and
u = abn the angle it makes with ba. Then Y = cot ½u, where Y = e^(y/i) (§24, §30).

Checked here in the hyperboloid model of the hyperbolic plane S (curvature −1, i = 1):
points are vectors v of Minkowski space ℝ^(1,2) with ⟨v, v⟩ = −1, v.t > 0, and
cosh d = −⟨p, q⟩. The direction from a point b towards p (a point or an ideal point) is the
tangent vector  p + ⟨p, b⟩·b.

* `a = (1, 0, 0)`; the line am runs along the x-axis to its ideal end `m = (1, 1, 0)`.
* `b y = (cosh y, 0, sinh y)` is at distance y from a (`dist_ab`), and the angle bam is
  right (`right_angle_at_a`).
* bn is the line from b to the SAME ideal end m — this is Bolyai's |||: the limiting line
  through b that does not meet am.
* At b, the direction towards m has length cosh y, the direction towards a has length
  sinh y, and their Minkowski product is sinh² y (`at_b`).
* `sec29`: if u ∈ [0, π] is the angle between them (cos u · |v_m| · |v_a| = ⟨v_m, v_a⟩),
  then cot(u/2) = e^y, written as cos(u/2) = e^y · sin(u/2).

As with §21: this shows the theorem is TRUE in S, not Bolyai's synthetic derivation.

STATUS: compiles (Lean 4 + Mathlib, 2026-12-02) — all theorems proved.
-/

namespace Bolyai.Sec29

/-- A vector of Minkowski space ℝ^(1,2). -/
@[ext] structure P3 where
  t : ℝ
  x : ℝ
  y : ℝ

/-- The Minkowski form ⟨p, q⟩ = −p.t·q.t + p.x·q.x + p.y·q.y. -/
def mf (p q : P3) : ℝ := -(p.t * q.t) + p.x * q.x + p.y * q.y

/-- The direction at the point `b` towards `p`: the tangent vector p + ⟨p, b⟩·b. -/
def toward (b p : P3) : P3 :=
  ⟨p.t + mf p b * b.t, p.x + mf p b * b.x, p.y + mf p b * b.y⟩

/-- Bolyai's point a (the origin). -/
def a : P3 := ⟨1, 0, 0⟩

/-- The ideal end m of the line am (a light-like vector). -/
def m : P3 := ⟨1, 1, 0⟩

/-- Bolyai's point b, at distance y from a along the perpendicular to am. -/
noncomputable def b (y : ℝ) : P3 := ⟨Real.cosh y, 0, Real.sinh y⟩

/-- The direction at b towards a. -/
noncomputable def va (y : ℝ) : P3 := toward (b y) a
/-- The direction at b towards m, i.e. along bn. -/
noncomputable def vm (y : ℝ) : P3 := toward (b y) m

/-! ## The figure -/

theorem a_on_plane : mf a a = -1 := by simp only [mf, a]; ring

theorem m_lightlike : mf m m = 0 := by simp only [mf, m]; ring

theorem b_on_plane (y : ℝ) : mf (b y) (b y) = -1 := by
  simp only [mf, b]; linear_combination (-1 : ℝ) * Real.cosh_sq y

/-- ab = y:  cosh d(a, b) = −⟨a, b⟩ = cosh y. -/
theorem dist_ab (y : ℝ) : -mf a (b y) = Real.cosh y := by
  simp only [mf, a, b]; ring

/-- The angle bam is right: at a, the directions towards b and towards m are orthogonal. -/
theorem right_angle_at_a (y : ℝ) : mf (toward a (b y)) (toward a m) = 0 := by
  simp only [toward, mf, a, m, b]; ring

/-- At b: both directions are tangent to the plane at b, have lengths cosh y (towards m)
and sinh y (towards a), and their Minkowski product is sinh² y. -/
theorem at_b (y : ℝ) :
    mf (vm y) (b y) = 0 ∧ mf (va y) (b y) = 0 ∧
    mf (vm y) (vm y) = Real.cosh y ^ 2 ∧ mf (va y) (va y) = Real.sinh y ^ 2 ∧
    mf (vm y) (va y) = Real.sinh y ^ 2 := by
  have H := Real.cosh_sq y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [vm, va, toward, mf, a, m, b]
  · linear_combination Real.cosh y * H
  · linear_combination Real.cosh y * H
  · linear_combination (-Real.cosh y ^ 2) * H
  · linear_combination (1 - Real.cosh y ^ 2) * H
  · linear_combination (1 - Real.cosh y ^ 2) * H

/-! ## §29: Y = cot ½u -/

/-- **§29.** If u ∈ [0, π] is the angle at b between ba and the parallel bn
(cos u · |v_m| · |v_a| = ⟨v_m, v_a⟩, with |v_m| = cosh y, |v_a| = sinh y), then
cot(u/2) = e^y  — Bolyai's  Y = cot ½u  with i = 1. -/
theorem sec29 (y u : ℝ) (hy : 0 < y) (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi)
    (hangle : Real.cos u * (Real.cosh y * Real.sinh y) = mf (vm y) (va y)) :
    Real.cos (u/2) = Real.exp y * Real.sin (u/2) := by
  have hC : 0 < Real.cosh y := Real.cosh_pos y
  have hS : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hC2 : Real.cosh y ^ 2 = Real.sinh y ^ 2 + 1 := Real.cosh_sq y
  -- cos u = tanh y, written  cos u · Real.cosh y = Real.sinh y
  have e1 : Real.cos u * Real.cosh y = Real.sinh y := by
    have hm := (at_b y).2.2.2.2
    rw [hm] at hangle
    have h0 : (Real.cos u * Real.cosh y - Real.sinh y) * Real.sinh y = 0 := by linear_combination hangle
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hS.ne'
  -- sin u = 1 / cosh y, written  sin u · Real.cosh y = 1
  have e2 : Real.sin u * Real.cosh y = 1 := by
    have hsc := Real.sin_sq_add_cos_sq u
    have hsq : (Real.sin u * Real.cosh y) ^ 2 = 1 := by
      linear_combination Real.cosh y ^ 2 * hsc - (Real.cos u * Real.cosh y + Real.sinh y) * e1 + hC2
    have hnn : 0 ≤ Real.sin u * Real.cosh y :=
      mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 huπ) hC.le
    have h0 : (Real.sin u * Real.cosh y - 1) * (Real.sin u * Real.cosh y + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith
  -- half-angle formulas
  have hcos : Real.cos u = 2 * Real.cos (u/2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hsin : Real.sin u = 2 * Real.sin (u/2) * Real.cos (u/2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hch : Real.cos (u/2) ≠ 0 := by
    intro h0
    have : Real.cos u = -1 := by rw [hcos, h0]; ring
    rw [this] at e1
    linarith
  -- (cos(u/2) − e^y sin(u/2)) · 2cos(u/2) · cosh y = 0
  have key : (Real.cos (u/2) - Real.exp y * Real.sin (u/2)) * (2 * Real.cos (u/2) * Real.cosh y) = 0 := by
    rw [← Real.cosh_add_sinh]
    linear_combination e1 - Real.cosh y * hcos - (Real.cosh y + Real.sinh y) * e2 + (Real.cosh y + Real.sinh y) * Real.cosh y * hsin
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exfalso
    have : 2 * Real.cos (u/2) * Real.cosh y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hch) hC.ne'
    exact this h

end Bolyai.Sec29
