import Bolyai.HyperbolicCurves

/-!
# Hyperbolic space, ready for use

The third file of the layer.  `HypSpace P` is a hyperbolic space with the points P: a Tarski
geometry of space, of the kind S, with a frame for the lengths and with Bolyai's i.  `S.d` is the
distance in the unit i (curvature −1).

* `exists_of`, `exists_hypSpace`: every space S gives one, and there is one;
* `metric`: the points are a `MetricSpace` of Mathlib;
* `plane`: every plane of it is a `HypPlane` with the same distance; `in_plane`: so is the plane of
  a triangle, with the same angles;
* `cos_law`, `sin_law`, `cos_law_angles`, `angle_sum_lt`: the triangle in space;
* `sheet`, `isometric`: it is the hyperboloid in ℝ⁴; any two hyperbolic spaces are isometric;
* `horo`: coordinates by a horosphere (F) and its axes;
* `horosphere_iff`, `horosphere_euclid`: the points of a horosphere, and that its geometry is
  Euclid's;
* `HypPlane.sphere_area`, `HypPlane.ball_volume`, `HypPlane.tube_area`, `HypPlane.tube_volume`:
  what a figure of the plane describes when it is turned about a line.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai

open Absolute Absolute.Tarski

/-! ### Turning a figure of the plane about a line -/

namespace HypPlane

variable {P : Type*} (H : HypPlane P)

/-- The circle that x describes about h: 2π sinh hx (see `circumference`). -/
noncomputable def circ (X Y : P) : ℝ := 2 * Real.pi * Real.sinh (H.d X Y)

theorem circ_eq (X Y : P) : H.circ X Y = 2 * Real.pi * 1 * Real.sinh (H.d X Y / 1) := by
  simp only [circ, mul_one, div_one]

/-- **The points of a horocycle**, by the distances from a and b on its axis. -/
theorem horocycle_iff {A B : P} (hAB : A ≠ B) (X : P) : H.Horocycle A B X ↔
    Real.cosh (H.d B X) = Real.exp (-H.d A B) * Real.cosh (H.d A X) + Real.sinh (H.d A B) := by
  obtain ⟨pt, hd, sj, hA, hB, hF, -, -⟩ := H.horo hAB
  have b0 := Real.sinh_pos_iff.2 (H.d_pos hAB)
  obtain ⟨b, hb⟩ : ∃ b, b = H.d A B := ⟨_, rfl⟩
  rw [← hb] at hB b0 ⊢
  have val : ∀ x k, Real.cosh (H.d B (pt x k)) -
      (Real.exp (-b) * Real.cosh (H.d A (pt x k)) + Real.sinh b) = Real.sinh b * (Real.exp (-k) - 1) := fun x k => by
    have e1 := hd 0 0 x k
    have e2 := hd 0 b x k
    rw [hA, neg_zero, Real.exp_zero, one_mul, zero_sub k, Real.cosh_neg] at e1
    rw [hB, Real.cosh_sub] at e2
    rw [e1, e2, ← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]; ring
  rw [hF X]
  constructor
  · rintro ⟨x, h⟩
    have v := val x 0
    rw [h, neg_zero, Real.exp_zero, sub_self, mul_zero] at v
    linarith
  · intro e
    obtain ⟨x, k, h⟩ := sj X
    have v := val x k
    rw [h, e, sub_self] at v
    have z := (mul_eq_zero.1 v.symm).resolve_left b0.ne'
    have k0 : k = 0 := by
      have := (Real.exp_eq_one_iff _).1 (show Real.exp (-k) = 1 by linarith)
      linarith
    rw [k0] at h
    exact ⟨x, h⟩

section Turning

variable {A U N : P}

/-- **The area of the sphere** of radius r: 4π sinh² r.  The half circle about a turns about the line au;
the areas of its zones add up, and a narrow zone is nearly its width times the circle it runs along
(`SphereArea`).  There is one such area, and the whole sphere has this value. -/
theorem sphere_area (n : H.Tri A U N) {r : ℝ} (r0 : 0 ≤ r) :
    (∃ B, SphereArea H.G (ang H.ax H.Φ) H.d H.circ A U N r B) ∧
      ∀ {B}, SphereArea H.G (ang H.ax H.Φ) H.d H.circ A U N r B → B 0 Real.pi = 4 * Real.pi * Real.sinh r ^ 2 := by
  have hAU := (ncne H.ax n).1
  have b0 := sphere_band H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.s H.circ_eq (N := N) hAU r0
  refine ⟨⟨_, b0⟩, fun {B} b => ?_⟩
  rw [band_unique H.ax (fun h0 h1 => pol_exists H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one n r0 h0 h1) b b0
    Real.pi_pos le_rfl, Real.cos_zero, Real.cos_pi, div_one]
  ring

/-- **The volume of the ball** of radius r: π sinh 2r − 2πr.  The half circle turns about the line au; the
volumes of the rings between two spheres and two cones add up, and a thin ring is nearly its cross-section
times the circle it runs along (`BallVol`). -/
theorem ball_volume (n : H.Tri A U N) {r : ℝ} (r0 : 0 < r) :
    (∃ R, BallVol H.G (ang H.ax H.Φ) H.d H.circ A U N r R) ∧
      ∀ {R}, BallVol H.G (ang H.ax H.Φ) H.d H.circ A U N r R →
        R 0 r 0 Real.pi = Real.pi * Real.sinh (2 * r) - 2 * Real.pi * r := by
  have hAU := (ncne H.ax n).1
  have b0 := sphere_ring H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.s H.circ_eq (N := N) hAU r0.le
  refine ⟨⟨_, b0⟩, fun {R} b => ?_⟩
  rw [ring_unique H.ax (fun h0 _ h2 h3 => pol_exists H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one n h0 h2 h3) b b0
    r0 le_rfl Real.pi_pos le_rfl, Real.cos_zero, Real.cos_pi, solidF_zero, solidF, div_one]
  ring

/-- **The tube**: the line at the distance q from au, over a piece of au of the length p, describes about au the
area π p sinh 2q. -/
theorem tube_area (n : H.Tri A U N) {p q : ℝ} (p0 : 0 < p) (q0 : 0 ≤ q) :
    (∃ B, TubeArea H.G H.d H.circ A U N p q B) ∧
      ∀ {B}, TubeArea H.G H.d H.circ A U N p q B → B 0 p = Real.pi * p * Real.sinh (2 * q) := by
  have hAU := (ncne H.ax n).1
  have b0 := tube_band H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.circ_eq (N := N) (p := p) hAU q0
  refine ⟨⟨_, b0⟩, fun {B} b => ?_⟩
  rw [band_unique H.ax (fun h0 _ => tube_exists H.ax H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one n q0 h0) b b0
    p0 le_rfl, div_one, Real.sinh_two_mul]
  ring

/-- **The solid tube** of radius q about a piece of au of the length p: π p sinh² q. -/
theorem tube_volume (n : H.Tri A U N) {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) :
    (∃ R, TubeVol H.G H.d H.circ A U N p q R) ∧
      ∀ {R}, TubeVol H.G H.d H.circ A U N p q R → R 0 q 0 p = Real.pi * p * Real.sinh q ^ 2 := by
  have hAU := (ncne H.ax n).1
  have b0 := tube_ring H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.circ_eq (N := N) (q := q) (p := p) hAU
  refine ⟨⟨_, b0⟩, fun {R} b => ?_⟩
  rw [ring_unique H.ax (fun h0 _ h2 _ => tube_exists H.ax H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one n h0 h2) b b0
    q0 le_rfl p0 le_rfl, zero_div, Real.sinh_zero, div_one]
  ring

end Turning

end HypPlane

/-! ### Hyperbolic space -/

universe u

/-- **A hyperbolic space.** -/
structure HypSpace (P : Type u) where
  /-- "between" and "equally far" -/
  G : Tarski P
  ax : G.Abs
  up : G.Upper3
  nor : G.Normal3
  /-- the frame with which lengths are measured -/
  F : G.Frame
  /-- Bolyai's i -/
  i : ℝ
  i_pos : 0 < i
  planes : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame),
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar

namespace HypSpace

/-- **Every space S is a hyperbolic space.** -/
theorem exists_of {P : Type u} {G : Tarski P} (h : G.IsAbsolute3) (hS : G.SPar) : ∃ S : HypSpace P, S.G = G := by
  have ax : G.Abs := IsAbsolute3.abs h
  have hn := h.normal3
  have hup := h.upper3
  obtain ⟨A, B, N, n1, n2, n3⟩ := ax.h8
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B N
  have n : ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ n
  obtain ⟨i, hi, -, K⟩ := L.s_plane ax hup hn hS
  exact ⟨⟨G, ax, hup, hn, L.amFrame ax, i, hi, fun h axT h9 Φ => ⟨(K h axT h9 Φ).1, (K h axT h9 Φ).2.1⟩⟩, rfl⟩

/-- **There is a hyperbolic space.** -/
theorem exists_hypSpace : Nonempty (HypSpace HP3) := by
  obtain ⟨S, -⟩ := exists_of hyper3_absolute3 hyper3_S
  exact ⟨S⟩

variable {P : Type u} (S : HypSpace P)

/-- The distance, in the unit i. -/
noncomputable def d (X Y : P) : ℝ := S.F.len S.ax X Y / S.i

/-- The three points are the corners of a proper triangle. -/
abbrev Tri (A B C : P) : Prop := ¬ S.G.Col A B C

/-- The angle xyz at y, in radians, by the three distances. -/
noncomputable def angle (X Y Z : P) : ℝ :=
  Real.arccos ((Real.cosh (S.d Y X) * Real.cosh (S.d Y Z) - Real.cosh (S.d X Z)) /
    (Real.sinh (S.d Y X) * Real.sinh (S.d Y Z)))

/-! ### The distance -/

theorem d_self (X : P) : S.d X X = 0 := by
  unfold d
  rw [S.F.len_self S.ax, zero_div]

theorem d_comm (X Y : P) : S.d X Y = S.d Y X := by
  unfold d
  rw [S.F.len_cong S.ax (S.ax.h1 X Y)]

theorem d_pos {X Y : P} (h : X ≠ Y) : 0 < S.d X Y := div_pos (S.F.len_pos S.ax h) S.i_pos

theorem d_nonneg (X Y : P) : 0 ≤ S.d X Y := div_nonneg (S.F.len_nonneg S.ax X Y) S.i_pos.le

theorem d_eq_zero {X Y : P} : S.d X Y = 0 ↔ X = Y :=
  ⟨fun h => by by_contra n; exact (S.d_pos n).ne' h, fun h => by rw [h, S.d_self]⟩

theorem cong_iff {A B C D : P} : S.G.Cong A B C D ↔ S.d A B = S.d C D := by
  unfold d
  rw [div_left_inj₀ S.i_pos.ne']
  exact S.F.cong_iff_len_eq S.ax

theorem d_triangle (A B C : P) : S.d A C ≤ S.d A B + S.d B C := by
  unfold d
  rw [← add_div]
  exact div_le_div_of_nonneg_right (LFrame.len_tri S.ax S.up S.nor S.F A B C) S.i_pos.le

/-- **The points as a metric space of Mathlib.** -/
noncomputable abbrev metric : MetricSpace P where
  dist := S.d
  dist_self := S.d_self
  dist_comm := S.d_comm
  dist_triangle := S.d_triangle
  eq_of_dist_eq_zero := fun h => S.d_eq_zero.1 h

/-- The length of the curve γ from s to t. -/
noncomputable def length (γ : ℝ → P) (s t : ℝ) : ENNReal :=
  letI := S.metric
  eVariationOn γ (Set.Icc s t)

/-! ### Planes and triangles -/

/-- **Every plane is a hyperbolic plane**, with the same distance.  The plane is given by two points
P0, Q0 that lie mirrored in it. -/
theorem plane {P0 Q0 A B C : P} (hPQ : P0 ≠ Q0) (hA : S.G.Cong A P0 A Q0) (hB : S.G.Cong B P0 B Q0)
    (hC : S.G.Cong C P0 C Q0) (n : S.Tri A B C) :
    ∃ H : HypPlane {X : P // S.G.Cong X P0 X Q0}, H.G = S.G.planeG P0 Q0 ∧
      ∀ X Y : {X : P // S.G.Cong X P0 X Q0}, H.d X Y = S.d X.1 Y.1 := by
  obtain ⟨axT, h9⟩ := LFrame.plane_abs S.ax S.up hPQ (u := ⟨A, hA⟩) (v := ⟨B, hB⟩) (w := ⟨C, hC⟩) fun k => n k
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨t, hT⟩ := S.planes hPQ axT h9 Φ
  exact ⟨⟨S.G.planeG P0 Q0, axT, h9, hT, Φ, _, t⟩, rfl, fun _ _ => rfl⟩

/-- **A triangle of space lies in a hyperbolic plane**, with the same sides and angles.  So every theorem on
triangles in `HypPlane` holds in space. -/
theorem in_plane {A B C : P} (n : S.Tri A B C) : ∃ (Q : Type u) (H : HypPlane Q) (a b c : Q), H.Tri a b c ∧
    H.d a b = S.d A B ∧ H.d a c = S.d A C ∧ H.d b c = S.d B C ∧
    H.angle b a c = S.angle B A C ∧ H.angle a b c = S.angle A B C ∧ H.angle a c b = S.angle A C B := by
  obtain ⟨P0, Q0, hPQ, hA, hB, hC⟩ := plane_through S.ax.h1 S.ax.h2 S.ax.h3 S.ax.h4 S.ax.h5 S.ax.h6 S.nor A B C
  obtain ⟨H, HG, Hd⟩ := S.plane hPQ hA hB hC n
  have t : H.Tri ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ := fun k => by
    rw [HG] at k
    exact n k
  have ag : ∀ {X Y Z : {X : P // S.G.Cong X P0 X Q0}}, H.Tri X Y Z → H.angle X Y Z = S.angle X.1 Y.1 Z.1 :=
    fun {X Y Z} m => by
      obtain ⟨h1, -, h2⟩ := ncne H.ax m
      have k := H.cos_law m.swap
      have q := mul_pos (Real.sinh_pos_iff.2 (H.d_pos h1.symm)) (Real.sinh_pos_iff.2 (H.d_pos h2))
      have e : (Real.cosh (H.d Y X) * Real.cosh (H.d Y Z) - Real.cosh (H.d X Z)) /
          (Real.sinh (H.d Y X) * Real.sinh (H.d Y Z)) = Real.cos (H.angle X Y Z) := by
        rw [div_eq_iff q.ne', k]; ring
      unfold angle
      rw [← Hd Y X, ← Hd Y Z, ← Hd X Z, e, Real.arccos_cos (H.angle_pos m).le (H.angle_lt_pi m).le]
  exact ⟨_, H, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, t, Hd _ _, Hd _ _, Hd _ _, ag t.swap, ag t, ag t.flip⟩

section Triangle

variable {A B C : P}

/-- **The law of cosines.** -/
theorem cos_law (n : S.Tri A B C) : Real.cosh (S.d B C) = Real.cosh (S.d A B) * Real.cosh (S.d A C) -
    Real.sinh (S.d A B) * Real.sinh (S.d A C) * Real.cos (S.angle B A C) := by
  obtain ⟨_, H, _, _, _, t, e1, e2, e3, a1, -, -⟩ := S.in_plane n
  have k := H.cos_law t
  rwa [e1, e2, e3, a1] at k

/-- **The law of sines.** -/
theorem sin_law (n : S.Tri A B C) : Real.sinh (S.d B C) * Real.sin (S.angle A B C) =
    Real.sinh (S.d A C) * Real.sin (S.angle B A C) := by
  obtain ⟨_, H, a, _, c, t, -, e2, e3, a1, a2, -⟩ := S.in_plane n
  have k := H.sin_law t
  rwa [H.d_comm c a, e2, e3, a1, a2] at k

/-- **The second law of cosines.** -/
theorem cos_law_angles (n : S.Tri A B C) : Real.cos (S.angle B A C) =
    -(Real.cos (S.angle A B C) * Real.cos (S.angle A C B)) +
      Real.sin (S.angle A B C) * Real.sin (S.angle A C B) * Real.cosh (S.d B C) := by
  obtain ⟨_, H, _, _, _, t, -, -, e3, a1, a2, a3⟩ := S.in_plane n
  have k := H.cos_law_angles t
  rwa [e3, a1, a2, a3] at k

/-- **The angle sum of a triangle is less than π.** -/
theorem angle_sum_lt (n : S.Tri A B C) : S.angle B A C + S.angle A B C + S.angle A C B < Real.pi := by
  obtain ⟨_, H, _, _, _, t, -, -, -, a1, a2, a3⟩ := S.in_plane n
  have k := H.angle_sum_lt t
  rwa [a1, a2, a3] at k

end Triangle

/-! ### The hyperboloid -/

/-- **Hyperbolic space is the hyperboloid** −t² + x² + y² + z² = −1, t > 0, in ℝ⁴; cosh of the distance is minus the
product. -/
theorem sheet : ∃ φ : P ≃ HP3, ∀ X Y, Real.cosh (S.d X Y) = -mq (φ X).1 (φ Y).1 := by
  obtain ⟨φ, -, -, h⟩ := sheet_iso S.ax S.up S.nor S.F S.i_pos S.planes
  exact ⟨φ, h⟩

/-- **Any two hyperbolic spaces are isometric.** -/
theorem isometric {Q : Type*} (K : HypSpace Q) : ∃ φ : P ≃ Q, ∀ X Y, K.d (φ X) (φ Y) = S.d X Y := by
  obtain ⟨f, hf⟩ := S.sheet
  obtain ⟨g, hg⟩ := K.sheet
  refine ⟨f.trans g.symm, fun X Y => HypPlane.cosh_inj_nonneg (K.d_nonneg _ _) (S.d_nonneg _ _) ?_⟩
  rw [hg, hf]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

theorem exists_off {A B : P} (hAB : A ≠ B) : ∃ N, S.Tri A B N := by
  by_contra k
  obtain ⟨X, Y, Z, n1, n2, n3⟩ := S.ax.h8
  have k1 : ∀ W, S.G.Col A B W := fun W => by
    by_contra m
    exact k ⟨W, m⟩
  rcases c3 S.ax hAB (k1 X) (k1 Y) (k1 Z) with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

/-- The hyperboloid, with a at its lowest point and b over the first axis. -/
theorem sheet_at {A B : P} (hAB : A ≠ B) : ∃ ψ : P → HP3, Function.Surjective ψ ∧
    (∀ X Y, Real.cosh (S.d X Y) = -mq (ψ X).1 (ψ Y).1) ∧ (ψ A).1 = (1, 0, 0, 0) ∧
    (ψ B).1 = (Real.cosh (S.d A B), Real.sinh (S.d A B), 0, 0) := by
  have ax := S.ax
  have hi := S.i_pos
  obtain ⟨N, n⟩ := S.exists_off hAB
  obtain ⟨P0, Q0, hPQ, hA, hB, hN⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 S.nor A B N
  have n' : ¬ (S.G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ := fun k => n k
  have nN : ¬ S.G.Cong P0 P0 P0 Q0 := fun k => hPQ (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k))
  obtain ⟨axT, -⟩ := LFrame.plane_abs ax S.up hPQ n'
  obtain ⟨c1, c2⟩ := coord3_all ax S.up S.nor S.F hi S.planes hPQ n' nN
  choose x y z hc using c1
  -- the point of the hyperboloid with given coordinates
  have pts : ∀ a b c : ℝ, ∃ p : HP3, p.1 = (Real.cosh c * (Real.cosh b * Real.cosh a),
      Real.cosh c * (Real.cosh b * Real.sinh a), Real.cosh c * Real.sinh b, Real.sinh c) := fun a b c =>
    ⟨⟨(Real.cosh c * (Real.cosh b * Real.cosh a), Real.cosh c * (Real.cosh b * Real.sinh a),
      Real.cosh c * Real.sinh b, Real.sinh c), by
      simp only [mq]
      linear_combination -(Real.cosh c ^ 2 * Real.cosh b ^ 2) * Real.cosh_sq a - Real.cosh c ^ 2 * Real.cosh_sq b -
        Real.cosh_sq c, mul_pos (Real.cosh_pos c) (mul_pos (Real.cosh_pos b) (Real.cosh_pos a))⟩, rfl⟩
  choose w hw using pts
  obtain ⟨ψ, hψ⟩ : ∃ ψ : P → HP3, ∀ X, ψ X = w (x X / S.i) (y X / S.i) (z X / S.i) := ⟨_, fun _ => rfl⟩
  have dist : ∀ X Y, Real.cosh (S.d X Y) = -mq (ψ X).1 (ψ Y).1 := fun X Y => by
    have k := coord3_dist ax S.up S.nor S.F hi S.planes hPQ n' nN (hc X) (hc Y)
    change Real.cosh (S.F.len ax X Y / S.i) = _
    rw [k, hψ X, hψ Y, hw, hw, Real.cosh_sub]
    simp only [mq]; ring
  -- a point has one place on it
  have uniq : ∀ {X p q r}, HasCoord3 S.G P0 Q0 P0 (S.F.len ax) ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ X p q r →
      ψ X = w (p / S.i) (q / S.i) (r / S.i) := fun {X p q r} hX => by
    have k := coord3_dist ax S.up S.nor S.F hi S.planes hPQ n' nN (hc X) hX
    rw [S.F.len_self ax, zero_div, Real.cosh_zero, Real.cosh_sub] at k
    refine (one_le_mq _ _).2 ?_
    rw [hψ, hw, hw]
    simp only [mq]
    linear_combination k
  -- the coordinates of a point of the plane that lies on the line ab
  have height : ∀ {X : P}, S.G.Cong X P0 X Q0 → HasHeight S.G P0 Q0 P0 (S.F.len ax) X X 0 := fun {X} hX =>
    ⟨hX, fun W _ => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
      (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X), Or.inl ⟨rfl, rfl⟩⟩
  have cA : HasCoord3 S.G P0 Q0 P0 (S.F.len ax) ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ A 0 0 0 :=
    ⟨⟨A, hA⟩, ⟨⟨A, hA⟩, cll axT _ _, fun W _ => per_trivial axT.h1 axT.h2 axT.h3 axT.h4 W _,
      Or.inl ⟨le_rfl, Or.inl rfl, S.F.len_self ax A⟩, Or.inl ⟨rfl, rfl⟩⟩, height hA⟩
  have cB : HasCoord3 S.G P0 Q0 P0 (S.F.len ax) ⟨A, hA⟩ ⟨B, hB⟩ ⟨N, hN⟩ B (S.F.len ax A B) 0 0 :=
    ⟨⟨B, hB⟩, ⟨⟨B, hB⟩, crr axT _ _, fun W _ => per_trivial axT.h1 axT.h2 axT.h3 axT.h4 W _,
      Or.inl ⟨S.F.len_nonneg ax A B, Or.inr (orefl axT fun e => hAB (congrArg Subtype.val e).symm), rfl⟩,
      Or.inl ⟨rfl, rfl⟩⟩, height hB⟩
  refine ⟨ψ, fun p => ?_, dist, ?_, ?_⟩
  · obtain ⟨c, ec⟩ := sinh_onto p.1.2.2.2
    obtain ⟨b, eb⟩ := sinh_onto (p.1.2.2.1 / Real.cosh c)
    obtain ⟨a, ea⟩ := sinh_onto (p.1.2.1 / (Real.cosh c * Real.cosh b))
    have c0 := Real.cosh_pos c
    have b0 := Real.cosh_pos b
    have a0 := Real.cosh_pos a
    rw [eq_div_iff c0.ne'] at eb
    rw [eq_div_iff (mul_pos c0 b0).ne'] at ea
    have ew : w a b c = p := by
      have k := p.2.1
      have o := (w a b c).2.1
      rw [hw] at o
      simp only [mq] at k o
      have e2 : Real.cosh c * (Real.cosh b * Real.sinh a) = p.1.2.1 := by linarith
      have e3 : Real.cosh c * Real.sinh b = p.1.2.2.1 := by linarith
      have e1 : Real.cosh c * (Real.cosh b * Real.cosh a) = p.1.1 := by
        refine HypPlane.sq_inj (mul_pos c0 (mul_pos b0 a0)).le p.2.2.le ?_
        rw [e2, e3, ec] at o
        linear_combination k - o
      exact Subtype.ext ((hw a b c).trans (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 ec))))
    obtain ⟨X, hX, -⟩ := c2 (S.i * a) (S.i * b) (S.i * c)
    refine ⟨X, ?_⟩
    rw [uniq hX, mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hi.ne']
    exact ew
  · rw [uniq cA, hw]; simp
  · rw [uniq cB, hw]; simp [d]

/-! ### Horospheres -/

/-- The horosphere through a with the axis ab, Bolyai's F: the points x with a parallel xn to ab, so that the
angles nxa and bax are equal; and a itself. -/
abbrev Horosphere (A B X : P) : Prop := S.G.FSurf A B X

/-- A plane through ab cuts the horosphere in the horocycle. -/
theorem horosphere_plane {P0 Q0 A B X : P} (hPQ : P0 ≠ Q0) (hA : S.G.Cong A P0 A Q0) (hB : S.G.Cong B P0 B Q0)
    (hX : S.G.Cong X P0 X Q0) : S.Horosphere A B X ↔ (S.G.planeG P0 Q0).FSurf ⟨A, hA⟩ ⟨B, hB⟩ ⟨X, hX⟩ := by
  have ax := S.ax
  constructor
  · rintro (e | ⟨N, c⟩)
    · exact Or.inl (Subtype.ext e)
    · have hN : S.G.Cong N P0 N Q0 := isAxis_in ax S.up S.nor hPQ (Or.inl ⟨hA, hB⟩) hX (Or.inr c)
      exact Or.inr ⟨⟨N, hN⟩, par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c.1,
        (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c.2⟩
  · rintro (e | ⟨N, c⟩)
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr ⟨N.1, par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 S.up hPQ c.1,
        (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 c.2⟩

/-- **The points of a horosphere**, by the distances from a and b on its axis. -/
theorem horosphere_iff {A B : P} (hAB : A ≠ B) (X : P) : S.Horosphere A B X ↔
    Real.cosh (S.d B X) = Real.exp (-S.d A B) * Real.cosh (S.d A X) + Real.sinh (S.d A B) := by
  have ax := S.ax
  -- a plane through a, b and x
  obtain ⟨P0, Q0, C, hPQ, hA, hB, hC, hX, n⟩ : ∃ P0 Q0 C, P0 ≠ Q0 ∧ S.G.Cong A P0 A Q0 ∧ S.G.Cong B P0 B Q0 ∧
      S.G.Cong C P0 C Q0 ∧ S.G.Cong X P0 X Q0 ∧ S.Tri A B C := by
    by_cases n : S.G.Col A B X
    · obtain ⟨C, m⟩ := S.exists_off hAB
      obtain ⟨P0, Q0, hPQ, hA, hB, hC⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 S.nor A B C
      exact ⟨P0, Q0, C, hPQ, hA, hB, hC,
        plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 n hAB hA hB, m⟩
    · obtain ⟨P0, Q0, hPQ, hA, hB, hX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 S.nor A B X
      exact ⟨P0, Q0, X, hPQ, hA, hB, hX, hX, n⟩
  obtain ⟨H, HG, Hd⟩ := S.plane hPQ hA hB hC n
  have k := H.horocycle_iff (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (fun e => hAB (congrArg Subtype.val e)) ⟨X, hX⟩
  change H.G.FSurf _ _ _ ↔ _ at k
  rw [HG, Hd, Hd, Hd] at k
  exact (S.horosphere_plane hPQ hA hB hX).trans k

/-- **The geometry of a horosphere is Euclid's** (§21): with its horocycles as lines and its chords as distances it
satisfies Tarski's axioms of the plane, with the axiom of parallels. -/
theorem horosphere_euclid {A B : P} (hAB : A ≠ B) : (geomF S.G A B).IsSigma :=
  bolyai_21_F S.ax S.up S.nor hAB

/-- **Coordinates by a horosphere.**  The surfaces k = const are horospheres, at the distance k from the first one;
the curves x = const, y = const are their axes.  On the horosphere k = 0 the numbers x, y are the coordinates of
Euclid: the straight line from (x, y) in the direction (u, v) is as long as in Euclid's plane; on the others it is
shorter by the factor e^(−k). -/
theorem horo {A B : P} (hAB : A ≠ B) : ∃ pt : ℝ → ℝ → ℝ → P,
    (∀ x y k x' y' k', Real.cosh (S.d (pt x y k) (pt x' y' k')) =
      Real.cosh (k - k') + ((x - x') ^ 2 + (y - y') ^ 2) * (Real.exp (-k) * Real.exp (-k')) / 2) ∧
    (∀ X, ∃ x y k, pt x y k = X) ∧ pt 0 0 0 = A ∧ pt 0 0 (S.d A B) = B ∧
    (∀ X, S.Horosphere A B X ↔ ∃ x y, pt x y 0 = X) ∧
    (∀ x y k k', S.d (pt x y k) (pt x y k') = |k - k'|) ∧
    ∀ x y u v k s t, s ≤ t → S.length (fun τ => pt (x + τ * u) (y + τ * v) k) s t =
      ENNReal.ofReal (Real.exp (-k) * √(u ^ 2 + v ^ 2) * (t - s)) := by
  obtain ⟨φ, sur, dist, vA, vB⟩ := S.sheet_at hAB
  have inj : ∀ X Y, (φ X).1 = (φ Y).1 → X = Y := fun X Y h => S.d_eq_zero.1
    (HypPlane.cosh_inj_nonneg (S.d_nonneg X Y) le_rfl (by
      rw [dist, h, (φ Y).2.1, Real.cosh_zero, neg_neg]))
  have ex : ∀ x y k : ℝ, ∃ X, (φ X).1 = (Real.cosh k + (x ^ 2 + y ^ 2) * Real.exp (-k) / 2,
      Real.sinh k + (x ^ 2 + y ^ 2) * Real.exp (-k) / 2, x * Real.exp (-k), y * Real.exp (-k)) := fun x y k => by
    obtain ⟨X, hX⟩ := sur ⟨(Real.cosh k + (x ^ 2 + y ^ 2) * Real.exp (-k) / 2,
      Real.sinh k + (x ^ 2 + y ^ 2) * Real.exp (-k) / 2, x * Real.exp (-k), y * Real.exp (-k)), by
        simp only [mq]
        rw [← Real.cosh_sub_sinh]
        linear_combination -Real.cosh_sq k, add_pos_of_pos_of_nonneg (Real.cosh_pos k)
          (div_nonneg (mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (Real.exp_pos _).le) two_pos.le)⟩
    exact ⟨X, congrArg Subtype.val hX⟩
  choose pt hpt using ex
  have hd : ∀ x y k x' y' k', Real.cosh (S.d (pt x y k) (pt x' y' k')) =
      Real.cosh (k - k') + ((x - x') ^ 2 + (y - y') ^ 2) * (Real.exp (-k) * Real.exp (-k')) / 2 :=
    fun x y k x' y' k' => by
      rw [dist, hpt x y k, hpt x' y' k', Real.cosh_sub, ← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]
      simp only [mq]; ring
  have sj : ∀ X, ∃ x y k, pt x y k = X := fun X => by
    obtain ⟨⟨a, b, c, e⟩, hV⟩ : ∃ V : V4, V = (φ X).1 := ⟨_, rfl⟩
    have o := (φ X).2.1
    have a0 := (φ X).2.2
    rw [← hV] at o a0
    simp only [mq] at o
    change 0 < a at a0
    have u0 : 0 < a - b := by
      by_contra k
      have h := mul_self_le_mul_self a0.le (show a ≤ b by linarith)
      linarith [mul_self_nonneg c, mul_self_nonneg e]
    obtain ⟨k, hk⟩ : ∃ k, Real.exp (-k) = a - b := ⟨-Real.log (a - b), by rw [neg_neg, Real.exp_log u0]⟩
    have g : Real.exp k * (a - b) = 1 := by rw [← hk, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine ⟨c * Real.exp k, e * Real.exp k, k, inj _ _ (((hpt _ _ _).trans ?_).trans hV)⟩
    rw [hk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change Real.cosh k + ((c * Real.exp k) ^ 2 + (e * Real.exp k) ^ 2) * (a - b) / 2 = a
      rw [Real.cosh_eq, hk]
      linear_combination ((c ^ 2 + e ^ 2) * Real.exp k / 2 + (a + b) / 2) * g + Real.exp k / 2 * o
    · change Real.sinh k + ((c * Real.exp k) ^ 2 + (e * Real.exp k) ^ 2) * (a - b) / 2 = b
      rw [Real.sinh_eq, hk]
      linear_combination ((c ^ 2 + e ^ 2) * Real.exp k / 2 + (a + b) / 2) * g + Real.exp k / 2 * o
    · change c * Real.exp k * (a - b) = c
      linear_combination c * g
    · change e * Real.exp k * (a - b) = e
      linear_combination e * g
  have hA : pt 0 0 0 = A := inj _ _ (by rw [hpt, vA]; simp)
  have hB : pt 0 0 (S.d A B) = B := inj _ _ (by rw [hpt, vB]; simp)
  refine ⟨pt, hd, sj, hA, hB, fun X => ?_, fun x y k k' => ?_, fun x y u v k s t st => ?_⟩
  · have b0 := Real.sinh_pos_iff.2 (S.d_pos hAB)
    obtain ⟨b, hb⟩ : ∃ b, b = S.d A B := ⟨_, rfl⟩
    rw [S.horosphere_iff hAB X]
    rw [← hb] at hB b0 ⊢
    have val : ∀ x y k, Real.cosh (S.d B (pt x y k)) -
        (Real.exp (-b) * Real.cosh (S.d A (pt x y k)) + Real.sinh b) = Real.sinh b * (Real.exp (-k) - 1) :=
      fun x y k => by
        have e1 := hd 0 0 0 x y k
        have e2 := hd 0 0 b x y k
        rw [hA, neg_zero, Real.exp_zero, one_mul, zero_sub k, Real.cosh_neg] at e1
        rw [hB, Real.cosh_sub] at e2
        rw [e1, e2, ← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]; ring
    constructor
    · intro e
      obtain ⟨x, y, k, h⟩ := sj X
      have v := val x y k
      rw [h, e, sub_self] at v
      have z := (mul_eq_zero.1 v.symm).resolve_left b0.ne'
      have k0 : k = 0 := by
        have := (Real.exp_eq_one_iff _).1 (show Real.exp (-k) = 1 by linarith)
        linarith
      rw [k0] at h
      exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      have v := val x y 0
      rw [h, neg_zero, Real.exp_zero, sub_self, mul_zero] at v
      linarith
  · refine HypPlane.cosh_inj_nonneg (S.d_nonneg _ _) (abs_nonneg _) ?_
    rw [hd, Real.cosh_abs]; ring
  · have r2 : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))
    refine @arc_of_chord P S.metric _ _ (fun h => h / 2) (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (by simp) ((hasDerivAt_id (0 : ℝ)).div_const 2) (fun h h0 _ => by linarith)
      (fun p q _ _ => ?_) s t st
    change Real.cosh (S.d (pt (x + p * u) (y + p * v) k) (pt (x + q * u) (y + q * v) k)) =
      1 + 2 * (Real.exp (-k) * √(u ^ 2 + v ^ 2) * ((q - p) / 2)) ^ 2
    rw [hd, sub_self, Real.cosh_zero]
    linear_combination -(Real.exp (-k) ^ 2 * (q - p) ^ 2 / 2) * r2

end HypSpace
end Bolyai
