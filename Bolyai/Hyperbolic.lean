import Bolyai.Quodnam

/-!
# The hyperbolic plane, ready for use

The other files follow the sections of Bolyai's *Appendix*.  This one does not: it gathers what
they prove into one object and states it in the usual language, for work that has nothing to do
with the *Appendix*.

`HypPlane P` is a hyperbolic plane with the points P: a Tarski geometry of the kind S, with its
unit of length chosen so that Bolyai's i is 1 (curvature −1).  It has

* `H.d X Y`, the distance, and `H.angle X Y Z`, the angle at Y in radians;
* `H.Tri A B C`: the three points are not on one line;
* `H.area A B C`, the area of a triangle.

What is here:

* **metric**: `d_triangle`, `metric` (P as a `MetricSpace` of Mathlib), `bet_iff` ("between" by
  the distance);
* **points**: `polar` (polar coordinates around any point), `exists_on_side`, `stewart`;
* **trigonometry**: `cos_law`, `cos_law_conv`, `sin_law`, `cos_law_angles` (the second law of
  cosines), `side_of_angles`, and for right triangles `pyth`, `right_sin`, `right_cos`,
  `right_cot`;
* **congruence**: `aaa`: the angles determine the sides, also for triangles in two different
  planes;
* **angles and area**: `angle_sum_lt`, `area_eq`, `area_add`, `area_lt_pi`, `area_unique`;
* **models**: `upperHalfPlane`: H is isometric to the upper half-plane of Mathlib; `isometric`:
  any two hyperbolic planes are isometric;
* **existence**: `planes_of_space`: every plane of a space S is one; `exists_hypPlane`: there is
  one.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai

open Absolute Absolute.Tarski

/-- **A hyperbolic plane**, with the unit of length for which i = 1. -/
structure HypPlane (P : Type*) where
  /-- "between" and "equally far" -/
  G : Tarski P
  ax : G.Abs
  a9 : G.A9
  s : G.SPar
  /-- the right angle with which angles are measured -/
  Φ : G.AFrame
  /-- the distance -/
  d : P → P → ℝ
  trig : Trig G (ang ax Φ) d

namespace HypPlane

/-! ### Two facts on real numbers -/

section Reals

theorem cosh_inj_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : Real.cosh x = Real.cosh y) : x = y :=
  Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) e

/-- From the law of cosines at the three corners, and the law of sines, to the second law of cosines. -/
theorem dual_alg {x y z sa sb sc cA cB cC SA SB SC : ℝ} (ha : sa ≠ 0) (hb : sb ≠ 0) (hc : sc ≠ 0)
    (xa : x ^ 2 = sa ^ 2 + 1) (yb : y ^ 2 = sb ^ 2 + 1) (zc : z ^ 2 = sc ^ 2 + 1)
    (c1 : x = z * y - sc * sb * cA) (c2 : y = z * x - sc * sa * cB) (c3 : z = y * x - sb * sa * cC)
    (e1 : sa * SB = sb * SA) (e2 : sa * SC = sc * SA) (p : SA ^ 2 + cA ^ 2 = 1) :
    cA = -(cB * cC) + SB * SC * x := by
  have k : sa ^ 2 * (sb * sc) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (mul_ne_zero hb hc)
  have q1 : sb * sc * cA = y * z - x := by linear_combination c1
  have q2 : sa * sc * cB = x * z - y := by linear_combination c2
  have q3 : sa * sb * cC = x * y - z := by linear_combination c3
  have q4 : SB * SC * sa ^ 2 = SA ^ 2 * (sb * sc) := by linear_combination sa * SC * e1 + sb * SA * e2
  have q5 : (sb * sc) ^ 2 * SA ^ 2 = (y ^ 2 - 1) * (z ^ 2 - 1) - (y * z - x) ^ 2 := by
    have r : (sb * sc) ^ 2 * SA ^ 2 = sb ^ 2 * sc ^ 2 - (sb * sc * cA) ^ 2 := by
      linear_combination (sb * sc) ^ 2 * p
    rw [r, q1, yb, zc]; ring
  refine mul_left_cancel₀ k ?_
  linear_combination sa ^ 2 * q1 + sa * sb * cC * q2 + (x * z - y) * q3 - sb * sc * x * q4 - x * q5
    - (y * z - x) * xa

/-- From the hyperboloid to the upper half-plane: the product of two points, by p = 1 : (t − x). -/
theorem half_alg {t x y t' x' y' p q : ℝ} (o : t * t - x * x - y * y = 1) (o' : t' * t' - x' * x' - y' * y' = 1)
    (hp : p * (t - x) = 1) (hq : q * (t' - x') = 1) (p0 : 0 < p) (q0 : 0 < q) :
    t * t' - x * x' - y * y' = 1 + ((y * p - y' * q) ^ 2 + (p - q) ^ 2) / (2 * p * q) := by
  have a1 : p ^ 2 * (y ^ 2 + 1) = 2 * t * p - 1 := by
    linear_combination -p ^ 2 * o + (2 * t * p - p * (t - x) - 1) * hp
  have a2 : q ^ 2 * (y' ^ 2 + 1) = 2 * t' * q - 1 := by
    linear_combination -q ^ 2 * o' + (2 * t' * q - q * (t' - x') - 1) * hq
  have pq : 2 * p * q ≠ 0 := (mul_pos (mul_pos two_pos p0) q0).ne'
  rw [← sub_eq_iff_eq_add', eq_div_iff pq]
  linear_combination -a1 - a2 + (2 * t * p - 2) * hq + (2 * t' * q - 2 * q * (t' - x')) * hp

/-- The distance of Mathlib's upper half-plane, by the coordinates of the two points. -/
theorem half_dist {a b c e : ℝ} (hb : 0 < b) (he : 0 < e) :
    Real.cosh (dist (UpperHalfPlane.mk ⟨a, b⟩ hb) (UpperHalfPlane.mk ⟨c, e⟩ he)) =
      1 + ((a - c) ^ 2 + (b - e) ^ 2) / (2 * b * e) := by
  have k : dist (⟨a, b⟩ : ℂ) ⟨c, e⟩ ^ 2 = (a - c) ^ 2 + (b - e) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    change (a - c) * (a - c) + (b - e) * (b - e) = _
    ring
  rw [← k]
  exact UpperHalfPlane.cosh_dist _ _

theorem sq_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  have k : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 k with k | k <;> linarith

/-- Every number above 1 is the cosh of a length. -/
theorem exists_cosh {y : ℝ} (h : 1 < y) : ∃ r, 0 < r ∧ Real.cosh r = y := by
  have p : 0 < y ^ 2 - 1 := by nlinarith
  have s := Real.sinh_arsinh (√(y ^ 2 - 1))
  refine ⟨Real.arsinh (√(y ^ 2 - 1)), Real.sinh_pos_iff.1 (by rw [s]; exact Real.sqrt_pos.2 p),
    sq_inj (Real.cosh_pos _).le (by linarith) ?_⟩
  rw [Real.cosh_sq, s, Real.sq_sqrt p.le]; ring

theorem cos_bounds {θ : ℝ} (h : 0 < Real.sin θ) : -1 < Real.cos θ ∧ Real.cos θ < 1 := by
  have e := Real.sin_sq_add_cos_sq θ
  have p : 0 < Real.sin θ ^ 2 := pow_pos h 2
  constructor
  · by_contra k
    nlinarith [mul_self_nonneg (Real.cos θ + 1), not_lt.1 k]
  · by_contra k
    nlinarith [mul_self_nonneg (Real.cos θ - 1), not_lt.1 k]

end Reals

variable {P : Type*} (H : HypPlane P)

/-- The three points are the corners of a proper triangle. -/
abbrev Tri (A B C : P) : Prop := ¬ H.G.Col A B C

/-- The angle xyz at y, in radians. -/
noncomputable def angle (X Y Z : P) : ℝ := Real.pi / 2 * ang H.ax H.Φ X Y Z

/-- The area of a triangle; 0 if the three points are on one line. -/
noncomputable def area (A B C : P) : ℝ := Real.pi / 2 * defect H.ax H.Φ A B C

section Perm

variable {H} {A B C : P}

theorem Tri.rot (n : H.Tri A B C) : H.Tri B C A := fun k => n (by have ax := H.ax; cp ax k)

theorem Tri.swap (n : H.Tri A B C) : H.Tri B A C := fun k => n (by have ax := H.ax; cp ax k)

theorem Tri.flip (n : H.Tri A B C) : H.Tri A C B := fun k => n (by have ax := H.ax; cp ax k)

end Perm

/-- There is a triangle. -/
theorem exists_tri : ∃ A B C, H.Tri A B C := by
  obtain ⟨A, B, C, n1, n2, n3⟩ := H.ax.h8
  refine ⟨A, B, C, fun k => ?_⟩
  rcases k with k | k | k
  · exact n1 k
  · exact n2 k
  · exact n3 k

/-! ### The distance -/

theorem d_self (X : P) : H.d X X = 0 := dself H.ax H.Φ H.trig X

theorem d_comm (X Y : P) : H.d X Y = H.d Y X := dcomm H.ax H.Φ H.trig X Y

theorem d_nonneg (X Y : P) : 0 ≤ H.d X Y := dnn H.ax H.Φ H.trig X Y

theorem d_pos {X Y : P} (h : X ≠ Y) : 0 < H.d X Y := H.trig.pos h

theorem d_eq_zero {X Y : P} : H.d X Y = 0 ↔ X = Y :=
  ⟨fun h => by by_contra n; exact (H.d_pos n).ne' h, fun h => by rw [h, H.d_self]⟩

/-- "Equally far", by the distance. -/
theorem cong_iff {A B C D : P} : H.G.Cong A B C D ↔ H.d A B = H.d C D :=
  ⟨fun h => H.trig.cong h, fun h => H.trig.eq h⟩

theorem d_add {A B C : P} (b : H.G.Bet A B C) : H.d A C = H.d A B + H.d B C := H.trig.add b

/-! ### The laws of cosines and sines -/

section Trigonometry

variable {A B C : P}

/-- **The law of cosines.** -/
theorem cos_law (n : H.Tri A B C) : Real.cosh (H.d B C) =
    Real.cosh (H.d A B) * Real.cosh (H.d A C) -
      Real.sinh (H.d A B) * Real.sinh (H.d A C) * Real.cos (H.angle B A C) :=
  law_cos H.ax H.a9 H.Φ H.trig H.s n

/-- **The law of sines.** -/
theorem sin_law (n : H.Tri A B C) : Real.sinh (H.d B C) * Real.sin (H.angle A B C) =
    Real.sinh (H.d C A) * Real.sin (H.angle B A C) :=
  sine_law H.ax H.a9 H.Φ (f := fun X Y => Real.sinh (H.d X Y)) (fun X Y => congrArg Real.sinh (H.d_comm X Y))
    (fun n p => trig_sin H.ax H.a9 H.Φ H.trig H.s n p) n

theorem angle_comm (n : H.Tri A B C) : H.angle A B C = H.angle C B A :=
  congrArg (fun r => Real.pi / 2 * r) (ang_comm H.ax H.Φ n.swap)

theorem angle_pos (n : H.Tri A B C) : 0 < H.angle A B C :=
  mul_pos (half_pos Real.pi_pos) (H.Φ.ameas_pos H.ax H.a9 (A := A) (B := B) (C := C) n.swap)

theorem angle_lt_pi (n : H.Tri A B C) : H.angle A B C < Real.pi := by
  have h := mul_lt_mul_of_pos_left (H.Φ.ameas_lt_two H.ax H.a9 (A := A) (B := B) (C := C) n.swap)
    (half_pos Real.pi_pos)
  have e : Real.pi / 2 * 2 = Real.pi := by ring
  rw [e] at h
  exact h

theorem sin_angle_pos (n : H.Tri A B C) : 0 < Real.sin (H.angle A B C) :=
  Real.sin_pos_of_pos_of_lt_pi (H.angle_pos n) (H.angle_lt_pi n)

/-- **The second law of cosines**: the angles determine the sides. -/
theorem cos_law_angles (n : H.Tri A B C) : Real.cos (H.angle B A C) =
    -(Real.cos (H.angle A B C) * Real.cos (H.angle A C B)) +
      Real.sin (H.angle A B C) * Real.sin (H.angle A C B) * Real.cosh (H.d B C) := by
  obtain ⟨hAB, hAC, hBC⟩ := ncne H.ax n
  have c1 := H.cos_law n
  have c2 := H.cos_law n.swap
  have c3 := H.cos_law n.rot.rot
  have s1 := H.sin_law n
  have s2 := H.sin_law n.flip
  rw [H.d_comm B A] at c2
  rw [H.d_comm C A, H.d_comm C B] at c3
  rw [H.d_comm C A] at s1
  rw [H.d_comm C B, H.d_comm B A, H.angle_comm n.rot.rot] at s2
  exact dual_alg (Real.sinh_pos_iff.2 (H.d_pos hBC)).ne' (Real.sinh_pos_iff.2 (H.d_pos hAC)).ne'
    (Real.sinh_pos_iff.2 (H.d_pos hAB)).ne' (Real.cosh_sq _) (Real.cosh_sq _) (Real.cosh_sq _) c1 c2 c3 s1 s2
    (Real.sin_sq_add_cos_sq _)

/-- A side, from the three angles. -/
theorem side_of_angles (n : H.Tri A B C) : Real.cosh (H.d B C) =
    (Real.cos (H.angle B A C) + Real.cos (H.angle A B C) * Real.cos (H.angle A C B)) /
      (Real.sin (H.angle A B C) * Real.sin (H.angle A C B)) := by
  rw [eq_div_iff (mul_pos (H.sin_angle_pos n) (H.sin_angle_pos n.flip)).ne']
  linear_combination -H.cos_law_angles n

/-! ### Right triangles, with the right angle at c -/

theorem right_angle (n : H.Tri A C B) (p : H.G.Per A C B) : H.angle A C B = Real.pi / 2 := by
  obtain ⟨h1, -, h2⟩ := ncne H.ax n
  exact (congrArg (fun r => Real.pi / 2 * r) (ang_right H.ax H.a9 H.Φ p h1 h2.symm)).trans (mul_one _)

/-- Pythagoras: cosh c = cosh a · cosh b. -/
theorem pyth (n : H.Tri A C B) (p : H.G.Per A C B) :
    Real.cosh (H.d A B) = Real.cosh (H.d B C) * Real.cosh (H.d A C) := H.trig.pyth n p

/-- sinh a = sin α · sinh c. -/
theorem right_sin (n : H.Tri A C B) (p : H.G.Per A C B) :
    Real.sinh (H.d B C) = Real.sin (H.angle B A C) * Real.sinh (H.d A B) :=
  trig_sin H.ax H.a9 H.Φ H.trig H.s n p

/-- cos α = cosh a · sin β. -/
theorem right_cos (n : H.Tri A C B) (p : H.G.Per A C B) :
    Real.cos (H.angle B A C) = Real.cosh (H.d B C) * Real.sin (H.angle A B C) := by
  have k := H.cos_law_angles n.flip
  rw [H.right_angle n p, Real.cos_pi_div_two, Real.sin_pi_div_two] at k
  linear_combination k

/-- cosh c · sin α · sin β = cos α · cos β, that is cosh c = cot α · cot β. -/
theorem right_cot (n : H.Tri A C B) (p : H.G.Per A C B) :
    Real.cosh (H.d A B) * (Real.sin (H.angle B A C) * Real.sin (H.angle A B C)) =
      Real.cos (H.angle B A C) * Real.cos (H.angle A B C) := by
  have k := H.cos_law_angles n.swap
  rw [H.right_angle n p, Real.cos_pi_div_two, H.angle_comm n.swap, H.angle_comm n.rot] at k
  linear_combination -k

end Trigonometry

/-! ### The plane as a metric space -/

/-- **The triangle inequality.** -/
theorem d_triangle (A B C : P) : H.d A C ≤ H.d A B + H.d B C := by
  have h1 := H.d_nonneg A B
  have h2 := H.d_nonneg B C
  have h3 := H.d_nonneg A C
  by_cases n : H.G.Col A B C
  · rcases n with b | b | b
    · exact (H.d_add b).le
    · have e := H.d_add b
      rw [H.d_comm B A, H.d_comm C A] at e
      linarith
    · have e := H.d_add b
      rw [H.d_comm C B, H.d_comm C A] at e
      linarith
  have n' : H.Tri A B C := n
  have c := H.cos_law n'.swap
  rw [H.d_comm B A] at c
  have q := mul_nonneg (mul_nonneg (Real.sinh_nonneg_iff.2 h1) (Real.sinh_nonneg_iff.2 h2))
    (show 0 ≤ 1 + Real.cos (H.angle A B C) by linarith [Real.neg_one_le_cos (H.angle A B C)])
  have l : Real.cosh (H.d A C) ≤ Real.cosh (H.d A B + H.d B C) := by
    rw [c, Real.cosh_add]; linarith
  have r := Real.cosh_le_cosh.1 l
  rwa [abs_of_nonneg h3, abs_of_nonneg (add_nonneg h1 h2)] at r

/-- **The points as a metric space of Mathlib.** -/
noncomputable abbrev metric : MetricSpace P where
  dist := H.d
  dist_self := H.d_self
  dist_comm := H.d_comm
  dist_triangle := H.d_triangle
  eq_of_dist_eq_zero := fun h => H.d_eq_zero.1 h

/-! ### Lengths and points -/

section Points

variable {A B C : P}

theorem ne_of_d_pos (h : 0 < H.d A B) : A ≠ B := fun e => by
  rw [e, H.d_self] at h; exact lt_irrefl _ h

/-- In a proper triangle the triangle inequality is strict. -/
theorem d_triangle_lt (n : H.Tri A B C) : H.d A C < H.d A B + H.d B C := by
  obtain ⟨hAB, -, hBC⟩ := ncne H.ax n
  have h1 := H.d_pos hAB
  have h2 := H.d_pos hBC
  have c := H.cos_law n.swap
  rw [H.d_comm B A] at c
  have q := mul_pos (mul_pos (Real.sinh_pos_iff.2 h1) (Real.sinh_pos_iff.2 h2))
    (show 0 < 1 + Real.cos (H.angle A B C) by linarith [(cos_bounds (H.sin_angle_pos n)).1])
  have l : Real.cosh (H.d A C) < Real.cosh (H.d A B + H.d B C) := by
    rw [c, Real.cosh_add]; linarith
  have r := Real.cosh_lt_cosh.1 l
  rwa [abs_of_nonneg (H.d_nonneg A C), abs_of_nonneg (add_pos h1 h2).le] at r

/-- **"Between", by the distance.** -/
theorem bet_iff : H.G.Bet A B C ↔ H.d A C = H.d A B + H.d B C := by
  refine ⟨fun b => H.d_add b, fun e => ?_⟩
  by_cases n : H.G.Col A B C
  · rcases n with b | b | b
    · exact b
    · have k := H.d_add b
      rw [H.d_comm B A, H.d_comm C A] at k
      have z : B = C := H.d_eq_zero.1 (by linarith)
      rw [z]
      exact betr H.ax A C
    · have k := H.d_add b
      rw [H.d_comm C B, H.d_comm C A] at k
      have z : A = B := H.d_eq_zero.1 (by linarith)
      rw [z]
      exact betl H.ax B C
  · exact absurd e (H.d_triangle_lt n).ne

/-- Every point is a corner of a triangle. -/
theorem exists_tri_at (O : P) : ∃ B N, H.Tri O B N := by
  obtain ⟨A, B, C, n⟩ := H.exists_tri
  by_contra k
  have k1 : ∀ X Y, H.G.Col O X Y := fun X Y => by
    by_contra m
    exact k ⟨X, Y, m⟩
  by_cases h : O = A
  · rw [h] at k1
    exact n (k1 B C)
  · exact n (c3 H.ax h (k1 A A) (k1 A B) (k1 A C))

/-- **Polar coordinates** around any point O: `pt r θ` is the point at the distance r in the direction θ. -/
theorem polar (O : P) : ∃ pt : ℝ → ℝ → P, (∀ r θ, 0 ≤ r → H.d O (pt r θ) = r) ∧
    (∀ r θ r' θ', Real.cosh (H.d (pt r θ) (pt r' θ')) =
      Real.cosh r * Real.cosh r' - Real.sinh r * Real.sinh r' * Real.cos (θ - θ')) ∧
    ∀ X, ∃ θ, pt (H.d O X) θ = X := by
  obtain ⟨B, N, n⟩ := H.exists_tri_at O
  obtain ⟨V, M⟩ := model_exists H.ax H.a9 H.Φ H.trig H.s n
  have vO : V O = (1, 0, 0) := by
    have := M.coord (X := O) (ξ := 0) (η := 0) ⟨O, cll H.ax _ _,
      fun W _ => per_trivial H.ax.h1 H.ax.h2 H.ax.h3 H.ax.h4 W O,
      Or.inl ⟨le_rfl, Or.inl rfl, H.d_self O⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have inj : ∀ X Y, V X = V Y → X = Y := fun X Y h => H.d_eq_zero.1
    (cosh_inj_nonneg (H.d_nonneg X Y) le_rfl (by rw [M.dist, h, M.one, Real.cosh_zero]))
  have ex : ∀ r θ : ℝ, ∃ X, V X = (Real.cosh r, Real.sinh r * Real.cos θ, Real.sinh r * Real.sin θ) :=
    fun r θ => M.surj _ (by
      simp only [fm]
      linear_combination Real.cosh_sq r - Real.sinh r ^ 2 * Real.sin_sq_add_cos_sq θ) (Real.cosh_pos r)
  choose pt hpt using ex
  have h0 : ∀ θ, pt 0 θ = O := fun θ => inj _ _ (by rw [hpt, vO]; simp)
  have hd : ∀ r θ r' θ', Real.cosh (H.d (pt r θ) (pt r' θ')) =
      Real.cosh r * Real.cosh r' - Real.sinh r * Real.sinh r' * Real.cos (θ - θ') := fun r θ r' θ' => by
    rw [M.dist, hpt r θ, hpt r' θ']
    simp only [fm]
    rw [Real.cos_sub]; ring
  refine ⟨pt, fun r θ hr => ?_, hd, fun X => ?_⟩
  · have e := hd 0 θ r θ
    rw [h0, Real.cosh_zero, Real.sinh_zero, zero_mul, zero_mul, sub_zero, one_mul] at e
    exact cosh_inj_nonneg (H.d_nonneg _ _) hr e
  · have e1 : (V X).1 = Real.cosh (H.d O X) := by
      rw [M.dist, vO]; simp only [fm]; ring
    have o := M.one X
    simp only [fm] at o
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨(V X).2.1, (V X).2.2⟩ := ⟨_, rfl⟩
    have zr : z.re = (V X).2.1 := congrArg Complex.re hz
    have zi : z.im = (V X).2.2 := congrArg Complex.im hz
    have nz : ‖z‖ = Real.sinh (H.d O X) := by
      refine sq_inj (norm_nonneg z) (Real.sinh_nonneg_iff.2 (H.d_nonneg O X)) ?_
      rw [Complex.sq_norm, Complex.normSq_apply, zr, zi]
      rw [e1] at o
      linear_combination Real.cosh_sq (H.d O X) - o
    refine ⟨Complex.arg z, inj _ _ ?_⟩
    refine (hpt _ _).trans (Prod.ext e1.symm (Prod.ext ?_ ?_))
    · change Real.sinh (H.d O X) * Real.cos (Complex.arg z) = (V X).2.1
      rw [← nz, Complex.norm_mul_cos_arg]
      exact zr
    · change Real.sinh (H.d O X) * Real.sin (Complex.arg z) = (V X).2.2
      rw [← nz, Complex.norm_mul_sin_arg]
      exact zi

/-- **The converse of the law of cosines**: it recognises a triangle and its angle by the three sides. -/
theorem cos_law_conv {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi) (hB : 0 < H.d A B) (hC : 0 < H.d A C)
    (e : Real.cosh (H.d B C) = Real.cosh (H.d A B) * Real.cosh (H.d A C) -
      Real.sinh (H.d A B) * Real.sinh (H.d A C) * Real.cos α) : H.Tri A B C ∧ H.angle B A C = α := by
  have q := mul_pos (Real.sinh_pos_iff.2 hB) (Real.sinh_pos_iff.2 hC)
  obtain ⟨l1, l2⟩ := cos_bounds (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  have p1 := mul_pos q (show 0 < 1 - Real.cos α by linarith)
  have p2 := mul_pos q (show 0 < 1 + Real.cos α by linarith)
  have n : H.Tri A B C := fun k => by
    rcases k with b | b | b
    · have k := H.d_add b
      have k' : H.d B C = H.d A C - H.d A B := by linarith
      rw [k', Real.cosh_sub] at e
      linarith
    · have k := H.d_add b
      rw [H.d_comm B A, H.d_comm C A] at k
      have k' : H.d B C = H.d A B - H.d A C := by linarith
      rw [k', Real.cosh_sub] at e
      linarith
    · have k := H.d_add b
      rw [H.d_comm C B, H.d_comm C A] at k
      have k' : H.d B C = H.d A B + H.d A C := by linarith
      rw [k', Real.cosh_add] at e
      linarith
  refine ⟨n, ?_⟩
  have c := H.cos_law n
  have c' : Real.cos (H.angle B A C) = Real.cos α := mul_left_cancel₀ q.ne' (by linarith)
  exact Real.injOn_cos ⟨(H.angle_pos n.swap).le, (H.angle_lt_pi n.swap).le⟩ ⟨h0.le, h1.le⟩ c'

/-- On the side bc there is a point at every distance from b. -/
theorem exists_on_side {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : H.d B C = y + z) :
    ∃ D, H.G.Bet B D C ∧ H.d B D = y ∧ H.d D C = z := by
  obtain ⟨pt, hr, hd, hs⟩ := H.polar B
  obtain ⟨θ, hC⟩ := hs C
  have e := hd y θ (H.d B C) θ
  rw [hC, h, sub_self, Real.cos_zero, mul_one, ← Real.cosh_sub] at e
  have e' : H.d (pt y θ) C = z := cosh_inj_nonneg (H.d_nonneg _ _) hz (by
    rw [e, ← Real.cosh_neg]; congr 1; ring)
  exact ⟨pt y θ, H.bet_iff.2 (by rw [hr y θ hy, e', h]), hr y θ hy, e'⟩

/-- **Stewart's theorem**: the distance from any point x to a point d of the side bc. -/
theorem stewart {D : P} (X : P) (b : H.G.Bet B D C) : Real.cosh (H.d X D) * Real.sinh (H.d B C) =
    Real.cosh (H.d X B) * Real.sinh (H.d D C) + Real.cosh (H.d X C) * Real.sinh (H.d B D) := by
  have a := H.d_add b
  obtain ⟨pt, -, hd, hs⟩ := H.polar B
  obtain ⟨θ, hC⟩ := hs C
  obtain ⟨θ', hD⟩ := hs D
  obtain ⟨φ, hX⟩ := hs X
  have y0 := Real.sinh_nonneg_iff.2 (H.d_nonneg B D)
  have z0 := Real.sinh_nonneg_iff.2 (H.d_nonneg D C)
  have k := hd (H.d B D) θ' (H.d B C) θ
  rw [hD, hC, a, Real.cosh_add, Real.sinh_add] at k
  have zero : Real.sinh (H.d B D) * (Real.sinh (H.d B D) * Real.cosh (H.d D C) +
      Real.cosh (H.d B D) * Real.sinh (H.d D C)) * (1 - Real.cos (θ' - θ)) = 0 := by
    linear_combination -k - Real.cosh (H.d D C) * Real.cosh_sq (H.d B D)
  have w : Real.sinh (H.d B D) * Real.sinh (H.d B D) * (1 - Real.cos (θ' - θ)) = 0 := by
    rcases mul_eq_zero.1 zero with h | h
    · have s0 : Real.sinh (H.d B D) = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · have h1 := mul_nonneg (Real.cosh_pos (H.d B D)).le z0
          have h2 : Real.sinh (H.d B D) * Real.cosh (H.d D C) = 0 :=
            le_antisymm (by linarith) (mul_nonneg y0 (Real.cosh_pos _).le)
          exact (mul_eq_zero.1 h2).resolve_right (Real.cosh_pos _).ne'
      rw [s0, mul_zero, zero_mul]
    · rw [h, mul_zero]
  have g := hd (H.d B D) θ' (H.d B D) θ
  rw [hD] at g
  have D0 : D = pt (H.d B D) θ := H.d_eq_zero.1 (cosh_inj_nonneg (H.d_nonneg _ _) le_rfl (by
    rw [Real.cosh_zero]; linear_combination g + Real.cosh_sq (H.d B D) + w))
  have D' : pt (H.d B D) θ = D := D0.symm
  have e1 := hd (H.d B X) φ (H.d B D) θ
  rw [hX, D'] at e1
  have e2 := hd (H.d B X) φ (H.d B C) θ
  rw [hX, hC, a, Real.cosh_add, Real.sinh_add] at e2
  rw [e1, e2, H.d_comm X B, a, Real.sinh_add]
  linear_combination Real.cosh (H.d B X) * Real.sinh (H.d D C) * Real.cosh_sq (H.d B D)

end Points

/-! ### Angle sum and area -/

section Area

variable {A B C : P}

/-- The area is what the angle sum lacks to π. -/
theorem area_eq (n : H.Tri A B C) :
    H.area A B C = Real.pi - H.angle B A C - H.angle A B C - H.angle A C B := by
  have e := defect_nc H.ax H.Φ n
  unfold area angle
  rw [e]; ring

theorem area_pos (n : H.Tri A B C) : 0 < H.area A B C :=
  mul_pos (half_pos Real.pi_pos) (defect_pos H.ax H.a9 H.Φ H.s n)

/-- **The angle sum of a triangle is less than π.** -/
theorem angle_sum_lt (n : H.Tri A B C) : H.angle B A C + H.angle A B C + H.angle A C B < Real.pi := by
  have h := H.area_pos n
  rw [H.area_eq n] at h
  linarith

/-- **No triangle has the area π.** -/
theorem area_lt_pi (n : H.Tri A B C) : H.area A B C < Real.pi := by
  rw [H.area_eq n]
  linarith [H.angle_pos n, H.angle_pos n.swap, H.angle_pos n.flip]

/-- A line from a corner cuts the area into two. -/
theorem area_add {D : P} (n : H.Tri A B C) (b : H.G.Bet B D C) (hB : D ≠ B) (hC : D ≠ C) :
    H.area A B C = H.area A B D + H.area A D C := by
  have e := defect_add H.ax H.a9 H.Φ n b hB hC
  unfold area
  rw [e]; ring

/-- The trigonometry again, with the unit written out. -/
theorem trig_one : Trig H.G (ang H.ax H.Φ) (fun X Y => H.d X Y / 1) := by
  have e : (fun X Y => H.d X Y / 1) = H.d := by funext X Y; exact div_one _
  rw [e]; exact H.trig

/-- `H.area` is an area, and small right triangles have nearly half the product of the legs. -/
theorem area_isArea : IsArea H.G H.area ∧ FlatSmall H.G H.area H.d := by
  have h := area_flat H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.s
  have e : (fun A B C => (1 : ℝ) ^ 2 * (Real.pi / 2 * defect H.ax H.Φ A B C)) = H.area := by
    funext A B C; simp only [area, one_pow, one_mul]
  rwa [e] at h

/-- **There is no other area**: if μ is an area and small triangles are nearly flat for it, it is this one. -/
theorem area_unique {μ : P → P → P → ℝ} (m : IsArea H.G μ) (f : FlatSmall H.G μ H.d) (A B C : P) :
    μ A B C = H.area A B C :=
  (area_unit H.ax H.a9 H.Φ (one_pos : (0 : ℝ) < 1) H.trig_one H.s m f A B C).trans
    (by simp only [area, one_pow, one_mul])

end Area

/-! ### The angles determine the triangle -/

section AAA

variable {Q : Type*} (K : HypPlane Q) {A B C : P} {A' B' C' : Q}

theorem aaa_side (n : H.Tri A B C) (n' : K.Tri A' B' C') (a : H.angle B A C = K.angle B' A' C')
    (b : H.angle A B C = K.angle A' B' C') (c : H.angle A C B = K.angle A' C' B') : H.d B C = K.d B' C' :=
  cosh_inj_nonneg (H.d_nonneg _ _) (K.d_nonneg _ _) (by rw [H.side_of_angles n, K.side_of_angles n', a, b, c])

/-- **Triangles with equal angles are congruent**, also if they lie in two different planes. -/
theorem aaa (n : H.Tri A B C) (n' : K.Tri A' B' C') (a : H.angle B A C = K.angle B' A' C')
    (b : H.angle A B C = K.angle A' B' C') (c : H.angle A C B = K.angle A' C' B') :
    H.d B C = K.d B' C' ∧ H.d A C = K.d A' C' ∧ H.d A B = K.d A' B' := by
  have a' : H.angle C A B = K.angle C' A' B' := by rw [H.angle_comm n.rot.rot, K.angle_comm n'.rot.rot, a]
  have b' : H.angle C B A = K.angle C' B' A' := by rw [← H.angle_comm n, ← K.angle_comm n', b]
  have c' : H.angle B C A = K.angle B' C' A' := by rw [H.angle_comm n.rot, K.angle_comm n'.rot, c]
  exact ⟨H.aaa_side K n n' a b c, H.aaa_side K n.swap n'.swap b a c', H.aaa_side K n.rot.rot n'.rot.rot c a' b'⟩

end AAA

/-! ### The upper half-plane -/

/-- **H is the upper half-plane of Mathlib**: there is a one-to-one map onto it that keeps the distance. -/
theorem upperHalfPlane : ∃ φ : P ≃ UpperHalfPlane, ∀ X Y, dist (φ X) (φ Y) = H.d X Y := by
  obtain ⟨A, B, N, n⟩ := H.exists_tri
  obtain ⟨V, M⟩ := model_exists H.ax H.a9 H.Φ H.trig H.s n
  have one : ∀ X, (V X).1 * (V X).1 - (V X).2.1 * (V X).2.1 - (V X).2.2 * (V X).2.2 = 1 := M.one
  have u0 : ∀ X, 0 < (V X).1 - (V X).2.1 := fun X => by
    by_contra k
    have h := mul_self_le_mul_self (M.pos X).le (show (V X).1 ≤ (V X).2.1 by linarith)
    linarith [one X, mul_self_nonneg (V X).2.2]
  obtain ⟨p, hp, p0⟩ : ∃ p : P → ℝ, (∀ X, p X * ((V X).1 - (V X).2.1) = 1) ∧ ∀ X, 0 < p X :=
    ⟨fun X => ((V X).1 - (V X).2.1)⁻¹, fun X => inv_mul_cancel₀ (u0 X).ne', fun X => inv_pos.2 (u0 X)⟩
  obtain ⟨f, hf⟩ : ∃ f : P → UpperHalfPlane, ∀ X, f X = UpperHalfPlane.mk ⟨(V X).2.2 * p X, p X⟩ (p0 X) :=
    ⟨_, fun _ => rfl⟩
  have D : ∀ X Y, dist (f X) (f Y) = H.d X Y := fun X Y => by
    refine cosh_inj_nonneg dist_nonneg (H.d_nonneg X Y) ?_
    rw [hf, hf, half_dist, M.dist]
    exact (half_alg (one X) (one Y) (hp X) (hp Y) (p0 X) (p0 Y)).symm
  have inj : Function.Injective f := fun X Y h => H.d_eq_zero.1 (by rw [← D, h, dist_self])
  have sur : Function.Surjective f := fun z => by
    have m0 : 0 < z.im := z.im_pos
    obtain ⟨u, hu, hu0⟩ : ∃ u, u * z.im = 1 ∧ 0 < u := ⟨z.im⁻¹, inv_mul_cancel₀ m0.ne', inv_pos.2 m0⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (1 + (z.re * u) ^ 2) * z.im := ⟨_, rfl⟩
    have hv0 : 0 < v := by rw [hv]; positivity
    obtain ⟨X, hX⟩ := M.surj ((u + v) / 2, (v - u) / 2, z.re * u)
      (by simp only [fm]; rw [hv]; linear_combination (1 + (z.re * u) ^ 2) * hu)
      (show 0 < (u + v) / 2 by linarith)
    have e := hp X
    rw [hX] at e
    change p X * ((u + v) / 2 - (v - u) / 2) = 1 at e
    have e' : p X * u = 1 := by linear_combination e
    have ep : p X = z.im := mul_right_cancel₀ hu0.ne' (show p X * u = z.im * u by linear_combination e' - hu)
    refine ⟨X, ?_⟩
    rw [hf]
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · change (V X).2.2 * p X = z.re
      rw [hX]
      change z.re * u * p X = z.re
      linear_combination z.re * e'
    · change p X = z.im
      exact ep
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, D⟩

/-- **Any two hyperbolic planes are isometric.** -/
theorem isometric {Q : Type*} (K : HypPlane Q) : ∃ φ : P ≃ Q, ∀ X Y, K.d (φ X) (φ Y) = H.d X Y := by
  obtain ⟨f, hf⟩ := H.upperHalfPlane
  obtain ⟨g, hg⟩ := K.upperHalfPlane
  refine ⟨f.trans g.symm, fun X Y => ?_⟩
  rw [← hg, ← hf]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

end HypPlane

/-! ### Where hyperbolic planes come from -/

/-- **The planes of a space S.**  There is one distance D for the whole space, and with it the plane through any
three points not on a line is a hyperbolic plane. -/
theorem planes_of_space {P : Type*} {G : Tarski P} (h : G.IsAbsolute3) (hS : G.SPar) :
    ∃ D : P → P → ℝ, (∀ A B C E, G.Cong A B C E ↔ D A B = D C E) ∧
      ∀ {A B C : P}, ¬ G.Col A B C → ∃ P0 Q0, P0 ≠ Q0 ∧ G.Cong A P0 A Q0 ∧ G.Cong B P0 B Q0 ∧ G.Cong C P0 C Q0 ∧
        ∃ H : HypPlane {X : P // G.Cong X P0 X Q0}, H.G = G.planeG P0 Q0 ∧
          ∀ X Y : {X : P // G.Cong X P0 X Q0}, H.d X Y = D X.1 Y.1 := by
  have ax : G.Abs := IsAbsolute3.abs h
  have hn := h.normal3
  have hup := h.upper3
  have pl : ∀ {A B C : P}, ¬ G.Col A B C → ∃ P0 Q0, P0 ≠ Q0 ∧ ∃ (hA : G.Cong A P0 A Q0) (hB : G.Cong B P0 B Q0)
      (hC : G.Cong C P0 C Q0), ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ := fun {A B C} n => by
    obtain ⟨P0, Q0, hPQ, hA, hB, hC⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B C
    exact ⟨P0, Q0, hPQ, hA, hB, hC, fun k => n k⟩
  obtain ⟨A, B, N, n1, n2, n3⟩ := ax.h8
  have n : ¬ G.Col A B N := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  obtain ⟨P0, Q0, hPQ, hA, hB, hN, n'⟩ := pl n
  obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ n'
  obtain ⟨i, hi, -, K⟩ := L.s_plane ax hup hn hS
  refine ⟨fun X Y => (L.amFrame ax).len ax X Y / i, fun A B C E => ?_, fun {A B C} m => ?_⟩
  · change _ ↔ (L.amFrame ax).len ax A B / i = (L.amFrame ax).len ax C E / i
    rw [div_left_inj₀ hi.ne']
    exact (L.amFrame ax).cong_iff_len_eq ax
  · obtain ⟨P1, Q1, h1, hA1, hB1, hC1, m'⟩ := pl m
    obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup h1 m'
    obtain ⟨Φ⟩ := aframe_exists axT
    obtain ⟨t, hT, -⟩ := K h1 axT h9 Φ
    exact ⟨P1, Q1, h1, hA1, hB1, hC1, ⟨G.planeG P1 Q1, axT, h9, hT, Φ, _, t⟩, rfl, fun _ _ => rfl⟩

/-- **There is a hyperbolic plane**: any plane of the hyperboloid model of space. -/
theorem exists_hypPlane : ∃ P : Type, Nonempty (HypPlane P) := by
  obtain ⟨A, B, N, n1, n2, n3⟩ := (IsAbsolute3.abs hyper3_absolute3).h8
  have n : ¬ hyper3.Col A B N := fun k => by
    rcases k with k | k | k
    · exact n1 k
    · exact n2 k
    · exact n3 k
  obtain ⟨_, -, pl⟩ := planes_of_space hyper3_absolute3 hyper3_S
  obtain ⟨_, _, -, -, -, -, H, -⟩ := pl n
  exact ⟨_, ⟨H⟩⟩

end Bolyai
