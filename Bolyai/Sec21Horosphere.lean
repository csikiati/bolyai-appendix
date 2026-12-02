import Mathlib

/-!
# Bolyai János, Appendix (1832), §21 — the F-surface is a Euclidean plane (hyperboloid model)

§21: "Patet exhinc Axioma XI. et omnia, quae in Geometria Trigonometriaque (plana)
asseruntur, absolute constare in F, rectarum vices lineis L subeuntibus."
On the parasphere F (horosphere), with the L-lines (horocycles) as straight lines,
Euclid's Axiom XI and all of plane geometry hold.

Bolyai argues synthetically and does not check every axiom on F. Here the claim is
verified in a MODEL of S: hyperbolic 3-space as the upper sheet of the hyperboloid
⟨v, v⟩ = −1 in Minkowski space ℝ^(1,3), with distance d given by cosh d = −⟨a, b⟩
(curvature −1, i.e. Bolyai's constant i = 1).

* `F p q` gives coordinates (p, q) ∈ ℝ² to the horosphere through the origin centred at
  the ideal point w = (1, 1, 0, 0); every point of that horosphere is `F p q` for exactly
  one (p, q)  (`F_onF`, `F_surj`, `F_inj`).
* The Minkowski chord between two points of F has length exactly the Euclidean distance
  of their coordinates (`chord_eq`), and the hyperbolic distance d satisfies
  cosh d = 1 + ρ²/2, i.e. 2·sinh(d/2) = ρ  (`mform_F`, `sinh_half_dist`).
  So distances on F depend only on Euclidean distance in (p, q): every Euclidean motion of
  the (p, q)-plane is a motion of F  (`dist_depends_only_on_euclidean`).
* The coordinate tangent vectors are orthonormal (`tangent_orthonormal`): the metric
  F inherits is dp² + dq², the Euclidean plane.

The model shows that §21 is TRUE in S; it does not retrace Bolyai's synthetic route.

STATUS: compiles (Lean 4 + Mathlib, 2026-12-02) — all theorems proved.
-/

namespace Bolyai.Hyperboloid

/-- A vector of Minkowski space ℝ^(1,3): time coordinate `t`, space coordinates `x y z`. -/
@[ext] structure MVec where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

/-- The Minkowski form ⟨a, b⟩ = −a.t·b.t + a.x·b.x + a.y·b.y + a.z·b.z. -/
def mform (a b : MVec) : ℝ := -(a.t * b.t) + a.x * b.x + a.y * b.y + a.z * b.z

/-- Componentwise difference. -/
def diff (a b : MVec) : MVec := ⟨a.t - b.t, a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Points of hyperbolic 3-space: the upper sheet of the hyperboloid ⟨v, v⟩ = −1. -/
def IsPoint (v : MVec) : Prop := mform v v = -1 ∧ 0 < v.t

/-- The origin. -/
def o : MVec := ⟨1, 0, 0, 0⟩

/-- The ideal point (a light-like vector) at the end of the x-axis — the common end of
the axes of F. -/
def w : MVec := ⟨1, 1, 0, 0⟩

/-- Bolyai's F: the horosphere centred at `w` through the origin. -/
def OnF (v : MVec) : Prop := IsPoint v ∧ mform v w = -1

/-- Horospherical coordinates on F. -/
noncomputable def F (p q : ℝ) : MVec := ⟨1 + (p^2 + q^2)/2, (p^2 + q^2)/2, p, q⟩

theorem w_lightlike : mform w w = 0 := by
  simp only [mform, w]; ring

theorem o_onF : OnF o := by
  unfold OnF IsPoint
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mform, o]; ring
  · simp only [o]; norm_num
  · simp only [mform, o, w]; ring

theorem F_zero : F 0 0 = o := by
  ext <;> simp [F, o]

/-! ## F is parametrized by the plane -/

theorem F_onF (p q : ℝ) : OnF (F p q) := by
  unfold OnF IsPoint
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mform, F]; ring
  · simp only [F]; positivity
  · simp only [mform, F, w]; ring

/-- Every point of F has horospherical coordinates (its y and z). -/
theorem F_surj (v : MVec) (h : OnF v) : F v.y v.z = v := by
  unfold OnF IsPoint at h
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  simp only [mform, w] at h1 h2
  have hx : v.x = v.t - 1 := by linear_combination h2
  have ht : v.t = 1 + (v.y^2 + v.z^2)/2 := by
    linear_combination (-1/2 : ℝ) * h1 + ((v.x + v.t - 1)/2) * hx
  ext <;> simp only [F] <;> linarith

theorem F_inj {p q p' q' : ℝ} (h : F p q = F p' q') : p = p' ∧ q = q' := by
  have hy := congrArg MVec.y h
  have hz := congrArg MVec.z h
  simp only [F] at hy hz
  exact ⟨hy, hz⟩

/-! ## Distances on F are Euclidean distances in (p, q) -/

/-- The Minkowski chord between two points of F has squared length exactly the squared
Euclidean distance of their coordinates. -/
theorem chord_eq (p q p' q' : ℝ) :
    mform (diff (F p q) (F p' q')) (diff (F p q) (F p' q')) = (p - p')^2 + (q - q')^2 := by
  simp only [mform, diff, F]; ring

/-- ⟨F p q, F p' q'⟩ = −1 − ρ²/2, with ρ the Euclidean distance of the coordinates. -/
theorem mform_F (p q p' q' : ℝ) :
    mform (F p q) (F p' q') = -1 - ((p - p')^2 + (q - q')^2)/2 := by
  simp only [mform, F]; ring

/-- If d is the hyperbolic distance (cosh d = −⟨a, b⟩) between two points of F, then
2·sinh(d/2) = ρ, written as 4·sinh²(d/2) = ρ². -/
theorem sinh_half_dist (p q p' q' d : ℝ)
    (h : Real.cosh d = -mform (F p q) (F p' q')) :
    4 * Real.sinh (d/2)^2 = (p - p')^2 + (q - q')^2 := by
  have e1 : Real.cosh d = Real.cosh (d/2)^2 + Real.sinh (d/2)^2 := by
    rw [← Real.cosh_two_mul]; congr 1; ring
  have e2 := Real.cosh_sq (d/2)
  have hm := mform_F p q p' q'
  linear_combination (-2) * e1 + (-2) * e2 + 2 * h - 2 * hm

/-- Pairs of points of F at the same Euclidean distance in (p, q) are at the same
hyperbolic distance: every Euclidean motion of the (p, q)-plane is a motion of F. -/
theorem dist_depends_only_on_euclidean (p q p' q' r s r' s' : ℝ)
    (h : (p - p')^2 + (q - q')^2 = (r - r')^2 + (s - s')^2) :
    mform (F p q) (F p' q') = mform (F r s) (F r' s') := by
  rw [mform_F, mform_F, h]

/-! ## The metric F inherits is dp² + dq² -/

/-- ∂F/∂p — the derivative of `F p q` in p, componentwise. -/
def Fp (p : ℝ) : MVec := ⟨p, p, 1, 0⟩
/-- ∂F/∂q. -/
def Fq (q : ℝ) : MVec := ⟨q, q, 0, 1⟩

/-- `Fp` really is the derivative of `F` in p (each component). -/
theorem Fp_deriv (p q : ℝ) :
    HasDerivAt (fun s => (F s q).t) (Fp p).t p ∧ HasDerivAt (fun s => (F s q).x) (Fp p).x p ∧
    HasDerivAt (fun s => (F s q).y) (Fp p).y p ∧ HasDerivAt (fun s => (F s q).z) (Fp p).z p := by
  have hsq : HasDerivAt (fun s : ℝ => (s^2 + q^2)/2) p p := by
    have := ((hasDerivAt_pow 2 p).add_const (q^2)).div_const 2
    convert this using 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [F, Fp] using hsq.const_add 1
  · simpa [F, Fp] using hsq
  · simp only [F, Fp]; exact hasDerivAt_id' p
  · simpa [F, Fp] using hasDerivAt_const p q

/-- The coordinate tangent vectors are orthonormal for the Minkowski form:
the first fundamental form of F is dp² + dq² — the Euclidean plane. -/
theorem tangent_orthonormal (p q : ℝ) :
    mform (Fp p) (Fp p) = 1 ∧ mform (Fp p) (Fq q) = 0 ∧ mform (Fq q) (Fq q) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mform, Fp, Fq] <;> ring

end Bolyai.Hyperboloid
