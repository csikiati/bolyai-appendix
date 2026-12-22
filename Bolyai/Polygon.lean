import Bolyai.Only

/-!
# Regular polygons equal to a given figure (§43): for which n

"Et potest quaevis figura rectilinea in polygonum regulare n laterum geometrice converti,
siquidem n sub formam GAUSSianam cadat."  This is true for n = 2ᵐ, and for no other n.

* `IsRegular`, `regular_sides`, `regular_angle`: regular polygons round a centre;
* `regular_exists`, `regular_from_half`: they exist, and are constructed from a right triangle;
* `rc_two_angles`: the right triangle with two constructed angles;
* `rang_pow`: halving divides the angle of a figure into 2ᵐ parts;
* `bad_defect`, `no_convert`: the figure that is not converted, if n is not a power of 2;
* `LFrame.bolyai_43_polygon`, `LFrame.bolyai_43_which`: the theorems.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Regular polygons round a centre -/

/-- **A regular polygon** of n corners p₀, p₁, … with the centre o: the corners are on a circle round o, neighbouring corners are
seen from o under the angle 4R : n, always turning to the same side, and pₙ is p₀ again. -/
structure IsRegular (T : Tarski P) (α : P → P → P → ℝ) (n : ℕ) (o : P) (p : ℕ → P) : Prop where
  per : ∀ k, p (k + n) = p k
  rad : ∀ k, T.Cong o (p k) o (p 0)
  ncol : ∀ k, ¬ T.Col o (p k) (p (k + 1))
  ang : ∀ k, α (p k) o (p (k + 1)) = 4 / n
  turn : ∀ k, T.TS o (p (k + 1)) (p k) (p (k + 2))

section Polygon

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
  (hS : G.SPar)
include ax h9 t hS

omit h9 t hS in
/-- cos is one-to-one between 0 and 2R. -/
theorem ang_of_cos (h9 : G.A9) {X O Y : P} (n : ¬ G.Col O X Y) {a : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2)
    (e : Real.cos (Real.pi / 2 * ang ax Φ X O Y) = Real.cos (Real.pi / 2 * a)) : ang ax Φ X O Y = a := by
  have pi0 := half_pos Real.pi_pos
  have h1 := Φ.ameas_pos ax h9 n
  have h2 := Φ.ameas_lt_two ax h9 n
  have m : ∀ {x : ℝ}, 0 ≤ x → x ≤ 2 → Real.pi / 2 * x ∈ Set.Icc 0 Real.pi := fun {x} x0 x2 =>
    ⟨mul_nonneg pi0.le x0, by have := mul_le_mul_of_nonneg_left x2 pi0.le; linarith⟩
  exact mul_left_cancel₀ pi0.ne' (Real.injOn_cos (m h1.le h2.le) (m a0 a2) e)

/-- Two triangles with two equal sides and the angle between them: the third sides. -/
theorem sas_side {O A B O' A' B' : P} (n : ¬ G.Col O A B) (n' : ¬ G.Col O' A' B') (e1 : G.Cong O A O' A') (e2 : G.Cong O B O' B')
    (e : ang ax Φ A O B = ang ax Φ A' O' B') : G.Cong A B A' B' := by
  have l1 := law_cos ax h9 Φ t hS n
  have l2 := law_cos ax h9 Φ t hS n'
  have a1 := t.cong e1
  have a2 := t.cong e2
  beta_reduce at l1 l2 a1 a2
  rw [a1, a2, e, ← l2] at l1
  exact t.eq (cosh_inj (t.pos (ncne ax n).2.2) (t.pos (ncne ax n').2.2) l1)

/-- **There is a regular polygon of n corners with a given centre and a given corner.** -/
theorem regular_exists {n : ℕ} (hn : 3 ≤ n) {o e : P} (hoe : o ≠ e) : ∃ p, IsRegular G (ang ax Φ) n o p ∧ p 0 = e := by
  have pi0 := Real.pi_pos
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨N, nN⟩ : ∃ N, ¬ G.Col o e N := by
    by_contra k; push Not at k
    exact Φ.nE (c3 ax hoe (k _) (k _) (k _))
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS nN
  have triv : ∀ X Y, G.Per X Y Y := fun X Y => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 X Y
  set ρ := l o e / i with hρ
  have ρ0 : 0 < ρ := t.pos hoe
  have s0 := LFrame.sinh_pos_of_pos ρ0
  have vo : V o = (1, 0, 0) := by
    have := M.coord (X := o) (ξ := 0) (η := 0) ⟨o, cll ax _ _, fun W _ => triv W o,
      Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t o⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have ve : V e = (Real.cosh ρ, Real.sinh ρ, 0) := by
    have := M.coord (X := e) (ξ := ρ) (η := 0) ⟨e, crr ax _ _, fun W _ => triv W e,
      Or.inl ⟨ρ0.le, Or.inr (orefl ax hoe.symm), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  set θ := 2 * Real.pi / n with hθ
  have n0 : (0:ℝ) < n := by linarith
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < Real.pi := by rw [hθ, div_lt_iff₀ n0]; nlinarith
  let W : ℕ → ℝ × ℝ × ℝ := fun k => (Real.cosh ρ, Real.sinh ρ * Real.cos (k * θ), Real.sinh ρ * Real.sin (k * θ))
  have hW : ∀ k, ∃ X, V X = W k := fun k => M.surj _ (by
    have a := Real.sin_sq_add_cos_sq (k * θ)
    have b := Real.cosh_sq ρ
    simp only [W, fm]
    linear_combination b - Real.sinh ρ ^ 2 * a) (Real.cosh_pos ρ)
  choose p hp using hW
  have ch := Real.cosh_sq ρ
  have dW : ∀ j k, Real.cosh (l (p j) (p k) / i) = Real.cosh ρ ^ 2 - Real.sinh ρ ^ 2 * Real.cos (k * θ - j * θ) := fun j k => by
    rw [M.dist, hp, hp, Real.cos_sub]; simp only [W, fm]; ring
  have dO : ∀ k, Real.cosh (l o (p k) / i) = Real.cosh ρ := fun k => by
    rw [M.dist, vo, hp]; simp only [W, fm]; ring
  have ne : ∀ k, o ≠ p k := fun k q => by
    have := dO k
    rw [← q, dself ax Φ t (d := fun X Y => l X Y / i) o, Real.cosh_zero] at this
    linarith [one_lt_cosh ρ0]
  have eO : ∀ k, l o (p k) / i = ρ := fun k => cosh_inj (t.pos (ne k)) ρ0 (dO k)
  have st : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * θ - k * θ = θ := fun k => by push_cast; ring
  have sθ := Real.sin_pos_of_pos_of_lt_pi θ0 θ1
  have nc : ∀ k, ¬ G.Col o (p k) (p (k + 1)) := fun k q => by
    rw [col_iff_dt ax h9 Φ t hS M, vo, hp, hp] at q
    have a : Real.sin (((k + 1 : ℕ) : ℝ) * θ - k * θ) = Real.sin θ := by rw [st]
    rw [Real.sin_sub] at a
    simp only [W, dt, dot, crs] at q
    have : Real.sinh ρ ^ 2 * Real.sin θ = 0 := by linear_combination q - Real.sinh ρ ^ 2 * a
    exact (mul_pos (pow_pos s0 2) sθ).ne' this
  have p0 : p 0 = e := model_inj ax Φ t M (by rw [hp, ve]; simp [W])
  have rad : ∀ j k, G.Cong o (p j) o (p k) := fun j k => t.eq ((eO j).trans (eO k).symm)
  refine ⟨p, ⟨fun k => model_inj ax Φ t M ?_, fun k => rad k 0, nc, fun k => ?_, fun k => ⟨fun w => nc k (by cp ax w), fun w => nc (k + 1) (by cp ax w), ?_⟩⟩, p0⟩
  · rw [hp, hp]
    have a : ((k + n : ℕ) : ℝ) * θ = k * θ + 2 * Real.pi := by rw [hθ]; push_cast; field_simp
    simp only [W, a, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ang_of_cos ax Φ h9 (nc k) (by positivity) (by rw [div_le_iff₀ n0]; linarith) ?_
    have q := law_cos ax h9 Φ t hS (nc k)
    beta_reduce at q
    rw [dW, eO, eO, st] at q
    rw [show Real.pi / 2 * (4 / n) = θ by rw [hθ]; ring]
    refine mul_left_cancel₀ (pow_pos s0 2).ne' ?_
    linear_combination q
  · obtain ⟨X, mX⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (p k) (p (k + 2))
    have hkk : p k ≠ p (k + 2) := fun q => by
      have a := dW k (k + 2)
      rw [← q, dself ax Φ t (d := fun X Y => l X Y / i), Real.cosh_zero, ch,
        show ((k + 2 : ℕ) : ℝ) * θ - k * θ = 2 * θ by push_cast; ring, Real.cos_two_mul] at a
      have b := Real.sin_sq_add_cos_sq θ
      have : Real.sinh ρ ^ 2 * (2 * Real.sin θ ^ 2) = 0 := by linear_combination -a + 2 * Real.sinh ρ ^ 2 * b
      exact (mul_pos (pow_pos s0 2) (by positivity)).ne' this
    have e2 : G.Cong (p (k + 1)) (p k) (p (k + 1)) (p (k + 2)) := by
      refine t.eq (cosh_inj (t.pos (fun q => (ncne ax (nc k)).2.2 q.symm)) (t.pos (ncne ax (nc (k + 1))).2.2) ?_)
      have a := dW k (k + 1)
      have b := dW (k + 1) (k + 2)
      rw [st] at a
      rw [show ((k + 2 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ = θ by push_cast; ring, ← a] at b
      have c : l (p (k + 1)) (p k) / i = l (p k) (p (k + 1)) / i := t.cong (ax.h1 _ _)
      rw [c, b]
    exact ⟨X, h9 _ _ _ _ _ hkk (rad k (k + 2)) e2 (by have := mX.2; cg ax this), mX.1⟩

/-- **The sides and the triangles round the centre are equal.** -/
theorem regular_sides {n : ℕ} {o : P} {p : ℕ → P} (h : IsRegular G (ang ax Φ) n o p) (k : ℕ) :
    G.Cong (p k) (p (k + 1)) (p 0) (p 1) ∧ defect ax Φ o (p k) (p (k + 1)) = defect ax Φ o (p 0) (p 1) := by
  have e := sas_side ax h9 Φ t hS (h.ncol k) (h.ncol 0) (h.rad k) (by
    have a := h.rad (k + 1)
    have b := h.rad 1
    exact cong_trans ax.h1 ax.h2 a (by cg ax b)) (by rw [h.ang, h.ang])
  refine ⟨e, (defect_isArea ax h9 Φ hS).congr (h.ncol k) (h.rad k) ?_ e⟩
  have a := h.rad (k + 1)
  have b := h.rad 1
  exact cong_trans ax.h1 ax.h2 a (by cg ax b)

/-- **The angles of a regular polygon**: each is 2R − 4R : n − δ, where δ is the defect of one of the n triangles. -/
theorem regular_angle {n : ℕ} {o : P} {p : ℕ → P} (h : IsRegular G (ang ax Φ) n o p) (k : ℕ) :
    ¬ G.Col (p (k + 1)) (p k) (p (k + 2)) ∧
      ang ax Φ (p k) (p (k + 1)) (p (k + 2)) = 2 - 4 / n - defect ax Φ o (p 0) (p 1) := by
  have n1 := h.ncol k
  have n2 : ¬ G.Col o (p (k + 1)) (p (k + 2)) := h.ncol (k + 1)
  obtain ⟨-, -, X, cX, bX⟩ := h.turn k
  have hv : p (k + 1) ≠ o := (ncne ax n2).1.symm
  -- the angles at the base
  have base : ∀ {a b : P}, ¬ G.Col o a b → G.Cong o a o b → ang ax Φ o a b = ang ax Φ o b a := fun {a b} n e =>
    ang_cong ax Φ (X := o) (Y := a) (Z := b) (X' := o) (Y' := b) (Z' := a) (fun k => n (by cp ax k)) (by cg ax e) (ax.h1 _ _) (by cg ax e)
  have rr : ∀ j m, G.Cong o (p j) o (p m) := fun j m => by
    have a := h.rad j
    have b := h.rad m
    exact cong_trans ax.h1 ax.h2 a (by cg ax b)
  have b1 := base n1 (rr k (k + 1))
  have b2 := base n2 (rr (k + 1) (k + 2))
  have d1 := (regular_sides ax h9 Φ t hS h k).2
  have d2 := (regular_sides ax h9 Φ t hS h (k + 1)).2
  rw [show k + 1 + 1 = k + 2 from rfl] at d2
  have a1 := h.ang k
  have a2 : ang ax Φ (p (k + 1)) o (p (k + 2)) = 4 / n := h.ang (k + 1)
  have D1 := defect_nc ax Φ n1
  have D2 := defect_nc ax Φ n2
  have q0 : 0 < (4:ℝ) / n := by rw [← a1]; exact Φ.ameas_pos ax h9 n1
  have δ0 := defect_pos ax h9 Φ hS (h.ncol 0)
  have c1 := ang_comm ax Φ (X := p k) (Y := p (k + 1)) (Z := o) (fun k => n1 (by cp ax k))
  set β := ang ax Φ o (p (k + 1)) (p k) with hβ
  have nv : ¬ G.Col (p (k + 1)) (p k) o := fun k => n1 (by cp ax k)
  have hX : X ≠ p (k + 1) := fun q => by
    rw [q] at bX
    have s := Φ.ameas_supp ax h9 (A := p k) (B := p (k + 1)) (C := o) (D := p (k + 2)) nv bX (ncne ax n2).2.2.symm
    simp only [ang] at *
    linarith
  have hXk : X ≠ p k := fun q => n1 (by rw [← q]; cp ax cX)
  have hXk' : X ≠ p (k + 2) := fun q => n2 (by rw [← q]; exact cX)
  have n3 : ¬ G.Col (p (k + 1)) (p k) (p (k + 2)) := fun q => by
    have hkk := (fun q => hXk (by rw [q] at bX ⊢; exact (ax.h6 _ _ bX).symm) : p k ≠ p (k + 2))
    have w : G.Col (p (k + 1)) X (p k) := c3 ax hkk (by cp ax q) (by cb ax bX) (cll ax _ _)
    exact n1 (by have := c3 ax hX.symm (by cp ax cX : G.Col (p (k + 1)) X o) w (cll ax _ _)
                 cp ax this)
  refine ⟨n3, ?_⟩
  have sp := ang_split ax h9 Φ n3 bX hXk hXk'
  have n4 : ¬ G.Col (p (k + 1)) (p k) X := fun q => n1 (by
    have := c3 ax hX.symm (by cp ax cX : G.Col (p (k + 1)) X o) (by cp ax q) (cll ax _ _)
    cp ax this)
  have n5 : ¬ G.Col (p (k + 1)) X (p (k + 2)) := fun q => n2 (by
    have := c3 ax hX.symm (by cp ax cX : G.Col (p (k + 1)) X o) (cll ax _ _) q
    cp ax this)
  by_cases o1 : G.Bet X (p (k + 1)) o
  · -- then the angle would be greater than 2R
    exfalso
    have s1 := Φ.ameas_supp ax h9 (A := X) (B := p (k + 1)) (C := p k) (D := o) (fun q => n4 (by cp ax q)) o1 hv.symm
    have s2 := Φ.ameas_supp ax h9 (A := X) (B := p (k + 1)) (C := p (k + 2)) (D := o) n5 o1 hv.symm
    have c4 := ang_comm ax Φ (X := p k) (Y := p (k + 1)) (Z := X) n4
    have c5 := ang_comm ax Φ (X := o) (Y := p (k + 1)) (Z := p (k + 2)) (fun q => n2 (by cp ax q))
    have lt := Φ.ameas_lt_two ax h9 n3
    simp only [ang] at *
    linarith
  · have ou : G.Out (p (k + 1)) X o := out_of_col ax.h3 ax.h4 ax.h6 ax.h7 hX hv.symm (by cp ax cX) o1
    have e1 := ang_out ax Φ n4 (orefl ax (ncne ax n4).1.symm) (out_symm ou)
    have e2 := ang_out ax Φ n5 (out_symm ou) (orefl ax (ncne ax n5).2.1.symm)
    linarith

/-- The n triangles together, for every area. -/
theorem regular_total {n : ℕ} {o : P} {p : ℕ → P} (h : IsRegular G (ang ax Φ) n o p) :
    ∑ k ∈ Finset.range n, defect ax Φ o (p k) (p (k + 1)) = n * defect ax Φ o (p 0) (p 1) := by
  rw [Finset.sum_congr rfl fun k _ => (regular_sides ax h9 Φ t hS h k).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The regular polygon from the half of one of its triangles**: the triangle acb is right at c and has the angle 2R : n at a.
If its corners are constructed, so are all corners of the polygon. -/
theorem regular_from_half {n : ℕ} (hn : 3 ≤ n) {A B C : P} (nc : ¬ G.Col A C B) (pc : G.Per A C B)
    (ea : ang ax Φ B A C = 2 / n) : ∃ p, IsRegular G (ang ax Φ) n A p ∧
      defect ax Φ A (p 0) (p 1) = 2 * defect ax Φ A C B ∧
      ∀ {S : Set P}, RC G S A → RC G S B → RC G S C → ∀ k, RC G S (p k) := by
  obtain ⟨hAC, hAB, hCB⟩ := ncne ax nc
  obtain ⟨p, h, p0⟩ := regular_exists ax h9 Φ t hS hn hAB
  obtain ⟨Q, mQ, eQ⟩ := pc
  have m := defect_isArea ax h9 Φ hS
  obtain ⟨nQ, a1, a2⟩ := iso_of_right ax h9 Φ m nc mQ eQ
  have nQ' : ¬ G.Col A B Q := fun k => nQ (by cp ax k)
  have n0 := h.ncol 0
  have r0 : G.Cong A (p 0) A B := by rw [p0]; exact cong_refl ax.h1 ax.h2 _ _
  have r1 : G.Cong A (p 1) A Q := cong_trans ax.h1 ax.h2 (h.rad 1) (cong_trans ax.h1 ax.h2 r0 eQ)
  have e := sas_side ax h9 Φ t hS n0 nQ' r0 r1 (by rw [h.ang, a1, ea]; ring)
  refine ⟨p, h, by rw [m.congr n0 r0 r1 e, a2], fun {S} ra rb rc k => ?_⟩
  have rq := rc_reflect ax rb rc mQ
  have rp0 : RC G S (p 0) := by rw [p0]; exact rb
  have rp1 : RC G S (p 1) := .cc ra ra rq rp0 rb rq (ncne ax n0).1 r1 e
  have two : ∀ k, RC G S (p k) ∧ RC G S (p (k + 1)) := fun k => by
    induction k with
    | zero => exact ⟨rp0, rp1⟩
    | succ k ih =>
      refine ⟨ih.2, .cc ra ra rp0 ih.2 ih.1 ih.2 (ncne ax (h.ncol (k + 1))).1 (h.rad _) ?_⟩
      have a := (regular_sides ax h9 Φ t hS h k).1
      have b := (regular_sides ax h9 Φ t hS h (k + 1)).1
      exact cong_trans ax.h1 ax.h2 b (by cg ax a)
  exact (two k).1

/-- **A right triangle with two constructed angles** whose sum is less than R, by ruler and compass (§35 twice, and a right
triangle from its hypotenuse and a leg). -/
theorem rc_two_angles
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q) {S : Set P} {a b : ℝ}
    (ha : RAng ax Φ S a) (hb : RAng ax Φ S b) (ab : a + b < 1) : ∃ A B C, RC G S A ∧ RC G S B ∧ RC G S C ∧ ¬ G.Col A C B ∧
      G.Per A C B ∧ ang ax Φ B A C = a ∧ ang ax Φ A B C = b := by
  have pi0 := half_pos Real.pi_pos
  have a0 := (rang_range ax h9 Φ ha).1
  have b0 := (rang_range ax h9 Φ hb).1
  obtain ⟨O, E, rO, rE, hOE⟩ : ∃ O E, RC G S O ∧ RC G S E ∧ O ≠ E := by
    obtain ⟨X, O, _, x, o, -, n, -⟩ := ha
    exact ⟨O, X, o, x, (ncne ax n).1⟩
  -- u with cosh u sin b = 1, v with cosh v cos a = 1
  have hc : RAng ax Φ S (1 - a) := rang_sub ax h9 Φ hS (rang_one ax h9 Φ rO rE hOE) ha (by linarith) (by linarith)
  obtain ⟨X1, Y1, F1, x1, y1, f1, m1, q1, e1⟩ := rang_tri ax h9 Φ hS hc (by linarith)
  obtain ⟨X2, Y2, F2, x2, y2, f2, m2, q2, e2⟩ := rang_tri ax h9 Φ hS hb (by linarith)
  obtain ⟨X, Y, x, y, hXY, ev⟩ := rc_par_len ax h9 Φ t hS h10 x1 y1 f1 m1 q1
  obtain ⟨U, V, u, v, hUV, eu⟩ := rc_par_len ax h9 Φ t hS h10 x2 y2 f2 m2 q2
  rw [e1] at ev
  rw [e2] at eu
  have ka := mul_pos pi0 a0
  have kb := mul_pos pi0 b0
  have kab := mul_lt_mul_of_pos_left ab pi0
  rw [mul_add] at kab
  have sb := Real.sin_pos_of_pos_of_lt_pi kb (by linarith)
  have sab : Real.sin (Real.pi / 2 * b) < Real.sin (Real.pi / 2 * (1 - a)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have cX := Real.cosh_pos (l X Y / i)
  have lt : l X Y / i < l U V / i := by
    by_contra h
    have k := LFrame.cosh_mono_pos (t.pos hUV).le (not_lt.1 h)
    have k1 := mul_le_mul_of_nonneg_right k sb.le
    have k2 := mul_lt_mul_of_pos_left sab cX
    linarith
  obtain ⟨K, Z, k, z, nK, pK, eK, eZ⟩ := rc_hyp_leg ax h9 Φ t rO rE u v x y hOE hXY lt
  have py := t.pyth nK pK
  have l1 : l K Z / i = l U V / i := t.cong eZ
  have l2 : l K O / i = l X Y / i := t.cong (by cg ax eK)
  simp only [l1, l2] at py
  have side : Real.cosh (l Z O / i) * Real.sin (Real.pi / 2 * b) = Real.sin (Real.pi / 2 * (1 - a)) := by
    apply mul_left_cancel₀ cX.ne'
    rw [ev]
    rw [py] at eu
    linarith [eu]
  -- the triangle exists, and its side is oz
  obtain ⟨A0, B0, C0, n0, p0, ea, eb, f1', -, -⟩ := tri_angles ax h9 Φ t hS a0 b0 ab
  have hZO := (ncne ax nK).2.2.symm
  have cZ : G.Cong Z O B0 C0 := t.eq (cosh_inj (t.pos hZO) (t.pos (ncne ax n0).2.2.symm) (mul_right_cancel₀ sb.ne' (by
    rw [side, f1', ← Real.sin_pi_div_two_sub]; congr 1; ring)))
  have hOK := (ncne ax nK).1.symm
  obtain ⟨M, m, oM, aM⟩ := rc_copy ax h9 Φ x2 y2 f2 m2 q2 z rO (N := K) (fun k => nK (by cp ax k))
  obtain ⟨A, oA, eA⟩ := LFrame.ray_pt ax hOK.symm (ncne ax n0).1.symm
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have nA : ¬ G.Col A O Z := fun k => nK (c3 ax oA.1.symm cA (cll ax _ _) (by cp ax k))
  have pA : G.Per A O Z := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK hOK.symm (by cp ax cA)
  have eAZ := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pA p0 (by cg ax eA) (by cg ax cZ)
  have a3 := ang_cong ax Φ (X := A) (Y := Z) (Z := O) (X' := A0) (Y' := B0) (Z' := C0)
    (fun k => nA (by cp ax k)) (by cg ax eAZ) cZ (by cg ax eA)
  have a4 := ang_cong ax Φ (X := Z) (Y := A) (Z := O) (X' := B0) (Y' := A0) (Z' := C0)
    (fun k => nA (by cp ax k)) eAZ (by cg ax eA) cZ
  have oAK : G.OS Z O K A := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nK (by cp ax k))) (crr ax _ _) (out_symm oA)
  have os1 : G.OS Z O A M := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oAK) (os_symm oM)
  have nM : ¬ G.Col Z O M := by obtain ⟨_, u, -⟩ := oM; exact u.1
  have oo := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ((Φ.conga_iff_ameas_eq ax h9 (fun k => nA (by cp ax k)) nM).2 (by
    have e1 := ang_comm ax Φ (X := O) (Y := Z) (Z := A) (fun k => nA (by cp ax k))
    have e2 := ang_comm ax Φ (X := O) (Y := Z) (Z := M) nM
    simp only [ang] at *
    linarith)) os1
  have rA : RC G S A := .ll z m rO k (ncne ax nM).2.1 hOK (fun k => nM (by have := k.1; cp ax this))
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oo; cp ax this) (by cp ax cA)
  exact ⟨A, Z, O, rA, z, rO, nA, pA, a4.trans ea, a3.trans eb⟩

end Polygon

/-! ### Which n -/

section Numbers

/-- If an angle 2π · s : m has its cosine and sine given by square roots, then m : (a common divisor of s and m) is of Gauss's
form. -/
theorem gauss_frac {s m : ℕ} (m0 : 0 < m) (h : CNum (cis (2 * Real.pi * s / m))) :
    ∃ g m', m = g * m' ∧ g ∣ s ∧ GaussForm m' := by
  have g0 : 0 < Nat.gcd s m := Nat.gcd_pos_of_pos_right _ m0
  obtain ⟨m', hm⟩ := Nat.gcd_dvd_right s m
  obtain ⟨s', hs⟩ := Nat.gcd_dvd_left s m
  have m1 : 0 < m' := Nat.pos_of_ne_zero fun k => by rw [k, mul_zero] at hm; omega
  have co : Nat.Coprime s' m' := by
    refine Nat.eq_of_mul_eq_mul_left g0 ?_
    rw [← Nat.gcd_mul_left, ← hs, ← hm, mul_one]
  refine ⟨_, m', hm, Nat.gcd_dvd_left s m, gauss_only m1 ?_⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, (s' : ℤ) * x + m' * y = 1 := by
    have := Int.gcd_eq_gcd_ab s' m'
    rw [Int.gcd_natCast_natCast, co] at this
    exact ⟨_, _, this.symm⟩
  have hr : (s' : ℝ) * x + m' * y = 1 := by exact_mod_cast hxy
  have g1 : (0:ℝ) < Nat.gcd s m := by exact_mod_cast g0
  have e : (2 * Real.pi * s / m : ℝ) = 2 * Real.pi * s' / m' := by
    have a : (s:ℝ) = Nat.gcd s m * s' := by exact_mod_cast hs
    have b : (m:ℝ) = Nat.gcd s m * m' := by exact_mod_cast hm
    rw [a, b]
    generalize ((Nat.gcd s m : ℕ) : ℝ) = g at *
    field_simp
  rw [e] at h
  have : cis (2 * Real.pi / m') = cis (2 * Real.pi * s' / m') ^ x := by
    have p := cis_two_pi y
    rw [← cis_int, ← mul_one (cis ((x : ℝ) * _)), ← p, ← cis_add]; congr 1; field_simp
    linear_combination -hr
  rw [this]; exact h.zpow _

/-- **n is a power of 2, or some figure cannot be converted**: with a prime q > 2 in n take the defect z = 2R : q if q is a prime
of Gauss, else z = ½R.  Then the angle (4R + z) : n is not given by square roots. -/
theorem bad_defect {n : ℕ} (n3 : 3 ≤ n) (h : ¬ ∃ m, n = 2 ^ m) : ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ 1 / 6 ≤ a ∧
    QNum (Real.cos (Real.pi / 2 * a)) ∧ ¬ CNum (cis (Real.pi / 2 * ((4 + (1 - 2 * a)) / n))) := by
  obtain ⟨q, hq, qn, qo⟩ : ∃ q, q.Prime ∧ q ∣ n ∧ Odd q := (Nat.eq_two_pow_or_exists_odd_prime_and_dvd n).resolve_left h
  have q3 : 3 ≤ q := by have := hq.two_le; obtain ⟨j, hj⟩ := qo; omega
  have qr : (3:ℝ) ≤ q := by exact_mod_cast q3
  by_cases g : GaussForm q
  · refine ⟨1 / 2 - 1 / q, ?_, ?_, ?_, ?_, fun c => ?_⟩
    · have : (1:ℝ) / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) qr
      linarith
    · have : (0:ℝ) < 1 / q := by positivity
      linarith
    · have : (1:ℝ) / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) qr
      linarith
    · have c := gauss_cos g.two_mul.two_mul.two_mul (q - 2)
      rwa [show ((q - 2 : ℕ) : ℝ) * (2 * Real.pi / ((2 * (2 * (2 * q)) : ℕ) : ℝ)) = Real.pi / 2 * (1 / 2 - 1 / q) by
        push_cast [Nat.cast_sub (show 2 ≤ q by omega)]; field_simp] at c
    · have e : Real.pi / 2 * ((4 + (1 - 2 * (1 / 2 - 1 / (q:ℝ)))) / n) = 2 * Real.pi * ((2 * q + 1 : ℕ) : ℝ) / ((2 * q * n : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e] at c
      obtain ⟨k, m', hm, hk, G'⟩ := gauss_frac (by positivity) c
      have qk : ¬ q ∣ k := fun d => by
        have d1 := (Nat.dvd_add_right (Dvd.intro_left 2 rfl)).1 (_root_.dvd_trans d hk)
        exact hq.one_lt.ne' (Nat.dvd_one.1 d1)
      have co : Nat.Coprime (q ^ 2) k := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 qk)
      have d2 : q ^ 2 ∣ k * m' := by
        rw [← hm, pow_two, mul_assoc]
        exact _root_.dvd_trans (mul_dvd_mul_left q qn) (Dvd.intro_left 2 rfl)
      have d3 := co.dvd_of_dvd_mul_left d2
      rcases G'.2 q hq (_root_.dvd_trans (Dvd.intro_left q (pow_two q).symm) d3) with r | r
      · omega
      · exact r.2 d3
  · refine ⟨1 / 4, by norm_num, by norm_num, by norm_num, ?_, fun c => ?_⟩
    · have g1 : GaussForm 1 := ⟨one_pos, fun p hp d => absurd (Nat.dvd_one.1 d) hp.one_lt.ne'⟩
      have c := gauss_cos g1.two_mul.two_mul.two_mul.two_mul 1
      rwa [show ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 * (2 * (2 * (2 * 1))) : ℕ) : ℝ)) = Real.pi / 2 * (1 / 4) by
        push_cast; ring] at c
    · have e : Real.pi / 2 * ((4 + (1 - 2 * (1 / 4 : ℝ))) / n) = 2 * Real.pi * ((9 : ℕ) : ℝ) / ((8 * n : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e] at c
      obtain ⟨k, m', hm, hk, G'⟩ := gauss_frac (by omega) c
      have qk : ¬ q ∣ k := fun d => by
        have d1 : q ∣ 3 ^ 2 := _root_.dvd_trans d hk
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow d1)
        rw [this] at g; exact g gauss_three
      have d2 : q ∣ m' := ((Nat.Prime.dvd_mul hq).1 (by rw [← hm]; exact _root_.dvd_trans qn (Dvd.intro_left 8 rfl))).resolve_left qk
      rcases G'.2 q hq d2 with r | ⟨r, -⟩
      · omega
      · refine g ⟨by omega, fun p hp d => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 d]
        refine Or.inr ⟨r, fun sq => ?_⟩
        have := Nat.le_of_dvd (by omega) sq
        nlinarith

end Numbers

section Convert

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
  (hS : G.SPar) {S : Set P}
include ax h9 hS

/-- Half the defect of a constructed triangle is a constructed angle. -/
theorem rang_defect {A B C : P} (a : RC G S A) (b : RC G S B) (c : RC G S C) (n : ¬ G.Col A B C) :
    RAng ax Φ S (defect ax Φ A B C / 2) := by
  have n1 : ¬ G.Col B A C := fun k => n (by cp ax k)
  have n2 : ¬ G.Col C A B := fun k => n (by cp ax k)
  have r1 : RAng ax Φ S (ang ax Φ B A C) := ⟨B, A, C, b, a, c, n, rfl⟩
  have r2 : RAng ax Φ S (ang ax Φ A B C) := ⟨A, B, C, a, b, c, n1, rfl⟩
  have r3 : RAng ax Φ S (ang ax Φ A C B) := ⟨A, C, B, a, c, b, n2, rfl⟩
  have D := defect_nc ax Φ n
  have D0 := defect_pos ax h9 Φ hS n
  have h2 := rang_range ax h9 Φ r2
  have h3 := rang_range ax h9 Φ r3
  have s1 := rang_sub ax h9 Φ hS (rang_half ax h9 Φ hS (rang_supp ax h9 Φ r1)) (rang_half ax h9 Φ hS r2) (by linarith) (by linarith)
  have s2 := rang_sub ax h9 Φ hS s1 (rang_half ax h9 Φ hS r3) (by linarith) (by linarith)
  rwa [show defect ax Φ A B C / 2 = (2 - ang ax Φ B A C) / 2 - ang ax Φ A B C / 2 - ang ax Φ A C B / 2 by rw [D]; ring]

/-- For n = 2ᵐ the angle of a figure is divided into 2n parts by halving. -/
theorem rang_pow {N : ℕ} {a b c : ℕ → P} (m : ℕ)
    (h : ∀ k < N + 1, RC G S (a k) ∧ RC G S (b k) ∧ RC G S (c k) ∧ ¬ G.Col (a k) (b k) (c k))
    (z1 : (∑ k ∈ Finset.range (N + 1), defect ax Φ (a k) (b k) (c k)) / 2 / 2 ^ m < 1) :
    RAng ax Φ S ((∑ k ∈ Finset.range (N + 1), defect ax Φ (a k) (b k) (c k)) / 2 / 2 ^ m) := by
  have one : ∀ k < N + 1, RAng ax Φ S (defect ax Φ (a k) (b k) (c k) / 2 / 2 ^ m) := fun k hk => by
    obtain ⟨x, y, z, n⟩ := h k hk
    have r := rang_defect ax h9 Φ hS x y z n
    clear z1
    induction m with
    | zero => simpa using r
    | succ m ih => rw [pow_succ, ← div_div]; exact rang_half ax h9 Φ hS ih
  clear h
  induction N with
  | zero => simpa using one 0 (by omega)
  | succ N ih =>
    rw [Finset.sum_range_succ, add_div, add_div] at z1 ⊢
    have r := one (N + 1) (by omega)
    have r0 := (rang_range ax h9 Φ r).1
    have i1 := ih (by linarith) (fun k hk => one k (by omega))
    have i0 := (rang_range ax h9 Φ i1).1
    exact rang_add ax h9 Φ hS i1 r (by linarith) (by linarith)

include t

/-- **There is a regular polygon of n corners with the defect z, if 0 < z < 2(n − 2)R.** -/
theorem regular_of_total {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (z0 : 0 < z) (z1 : z < 2 * ((n:ℝ) - 2)) : ∃ o p, IsRegular G (ang ax Φ) n o p ∧
    ∑ k ∈ Finset.range n, defect ax Φ o (p k) (p (k + 1)) = z := by
  have b0 : 0 < 1 - 2 / n - z / (2 * n) := by
    rw [show 1 - 2 / (n:ℝ) - z / (2 * n) = (2 * (n - 2) - z) / (2 * n) by field_simp]
    exact div_pos (by linarith) (by linarith)
  have c0 : 0 < z / (2 * n) := by positivity
  obtain ⟨A, B, C, nc, p, ea, eb, -⟩ := tri_angles ax h9 Φ t hS (a := 2 / n) (by positivity) b0 (by linarith)
  obtain ⟨p', h, d, -⟩ := regular_from_half ax h9 Φ t hS hn nc p ea
  have D := (defect_right ax h9 Φ hS nc p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) nc
  refine ⟨A, p', h, ?_⟩
  rw [regular_total ax h9 Φ t hS h, d, D, cm, ea, eb]; field_simp; ring

/-- **The conversion**: if z : 2n can be constructed, so can the regular polygon. -/
theorem regular_rc (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {n : ℕ} (hn : 3 ≤ n) (g : GaussForm n) {z : ℝ} (z1 : z < 2 * ((n:ℝ) - 2)) (r : RAng ax Φ S (z / (2 * n))) :
    ∃ o p, IsRegular G (ang ax Φ) n o p ∧ (RC G S o ∧ ∀ k, RC G S (p k)) ∧
      ∑ k ∈ Finset.range n, defect ax Φ o (p k) (p (k + 1)) = z := by
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨O, E, rO, rE, hOE⟩ : ∃ O E, RC G S O ∧ RC G S E ∧ O ≠ E := by
    obtain ⟨X, O, _, x, o, -, n, -⟩ := r
    exact ⟨O, X, o, x, (ncne ax n).1⟩
  have b0 : 0 < 1 - 2 / n - z / (2 * n) := by
    rw [show 1 - 2 / (n:ℝ) - z / (2 * n) = (2 * (n - 2) - z) / (2 * n) by field_simp]
    exact div_pos (by linarith) (by linarith)
  have c0 := (rang_range ax h9 Φ r).1
  have a0 : (0:ℝ) < 2 / n := by positivity
  have ra : RAng ax Φ S (2 / n) := rang_of_cos ax h9 Φ t hS h10 rO rE hOE a0 (by linarith) (by
    have := gauss_cos g.two_mul 1
    rwa [show ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 * n : ℕ) : ℝ)) = Real.pi / 2 * (2 / n) by push_cast; field_simp] at this)
  have r1 := rang_sub ax h9 Φ hS (rang_one ax h9 Φ rO rE hOE) ra (by linarith) (by linarith)
  have rb := rang_sub ax h9 Φ hS r1 r (by linarith) (by linarith)
  obtain ⟨A, B, C, a, b, c, nc, p, ea, eb⟩ := rc_two_angles ax h9 Φ t hS h10 ra rb (by linarith)
  obtain ⟨p', h, d, all⟩ := regular_from_half ax h9 Φ t hS hn nc p ea
  have D := (defect_right ax h9 Φ hS nc p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) nc
  refine ⟨A, p', h, ⟨a, all a b c⟩, ?_⟩
  rw [regular_total ax h9 Φ t hS h, d, D, cm, ea, eb]; field_simp; ring

/-- The defect of a regular polygon is less than 2(n − 2)R. -/
theorem regular_lt {n : ℕ} (hn : 3 ≤ n) {o : P} {p : ℕ → P} (h : IsRegular G (ang ax Φ) n o p) :
    ∑ k ∈ Finset.range n, defect ax Φ o (p k) (p (k + 1)) < 2 * ((n:ℝ) - 2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨nv, e⟩ := regular_angle ax h9 Φ t hS h 0
  have a := Φ.ameas_pos ax h9 nv
  simp only [ang] at e
  rw [e] at a
  have b := mul_pos n0 a
  rw [regular_total ax h9 Φ t hS h]
  have c : (n:ℝ) * (4 / n) = 4 := by field_simp
  change 0 < (n:ℝ) * (2 - 4 / n - defect ax Φ o (p 0) (p 1)) at b
  rw [mul_sub, mul_sub, c] at b
  linarith

/-- **Conversely**: from the constructed polygon the n-th part of the angle z. -/
theorem rang_of_regular (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {n : ℕ} (hn : 3 ≤ n) (g : GaussForm n) {o : P} {p : ℕ → P} (h : IsRegular G (ang ax Φ) n o p) (r : ∀ k, RC G S (p k)) :
    RAng ax Φ S (defect ax Φ o (p 0) (p 1)) := by
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨nv, e⟩ := regular_angle ax h9 Φ t hS h 0
  have w : RAng ax Φ S (2 - 4 / n - defect ax Φ o (p 0) (p 1)) := ⟨p 0, p 1, p 2, r 0, r 1, r 2, nv, e⟩
  have a0 : (0:ℝ) < 2 / n := by positivity
  have a1 : (4:ℝ) / n = 2 * (2 / n) := by ring
  have h01 := (ncne ax (h.ncol 0)).2.2
  have ra : RAng ax Φ S (2 / n) := rang_of_cos ax h9 Φ t hS h10 (r 0) (r 1) h01 a0 (by
      rw [div_lt_iff₀ n0]; linarith) (by
    have := gauss_cos g.two_mul 1
    rwa [show ((1 : ℕ) : ℝ) * (2 * Real.pi / ((2 * n : ℕ) : ℝ)) = Real.pi / 2 * (2 / n) by push_cast; field_simp] at this)
  have D := defect_pos ax h9 Φ hS (h.ncol 0)
  have w0 := (rang_range ax h9 Φ w).1
  have r1 := rang_sub ax h9 Φ hS (rang_one ax h9 Φ (r 0) (r 1) h01) ra (by linarith) (by linarith)
  have r2 := rang_sub ax h9 Φ hS r1 (rang_half ax h9 Φ hS w) (by linarith) (by linarith)
  have r3 := rang_add ax h9 Φ hS r2 r2 (by linarith) (by linarith)
  rwa [show 1 - 2 / (n:ℝ) - (2 - 4 / n - defect ax Φ o (p 0) (p 1)) / 2 + (1 - 2 / n - (2 - 4 / n - defect ax Φ o (p 0) (p 1)) / 2) =
    defect ax Φ o (p 0) (p 1) by rw [a1]; ring] at r3

/-- **The figure that cannot be converted**, for n not a power of 2: a right triangle with two equal angles. -/
theorem no_convert {n : ℕ} (hn : 3 ≤ n) (h2 : ¬ ∃ m, n = 2 ^ m) : ∃ A B C, ¬ G.Col A C B ∧ ang ax Φ A C B = 1 ∧
    ang ax Φ B A C = ang ax Φ A B C ∧ defect ax Φ A C B < 2 * ((n:ℝ) - 2) ∧
    ∀ o p, IsRegular G (ang ax Φ) n o p → (∀ k, RC G {A, B, C} (p k)) →
      ∑ k ∈ Finset.range n, defect ax Φ o (p k) (p (k + 1)) ≠ defect ax Φ A C B := by
  have pi0 := Real.pi_pos
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨a, a0, a1, -, q1, bad⟩ := bad_defect hn h2
  obtain ⟨A, B, C, nc, p, ea, eb, f1, f2, -⟩ := tri_angles ax h9 Φ t hS (a := a) (b := a) a0 a0 (by linarith)
  have D := (defect_right ax h9 Φ hS nc p).1
  have cm := ang_comm ax Φ (X := C) (Y := A) (Z := B) nc
  have df : defect ax Φ A C B = 1 - 2 * a := by linarith
  refine ⟨A, B, C, nc, ang_right ax h9 Φ p (ncne ax nc).1 (ncne ax nc).2.2.symm, ea.trans eb.symm, by linarith, fun o p' h r e => bad ?_⟩
  -- the coordinates with the axis ca
  have s0 : 0 < Real.sin (Real.pi / 2 * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have q2 : QNum (Real.sin (Real.pi / 2 * a)) := qnum_sq (by rw [Real.sin_sq, sq]; exact QNum.one.sub (q1.mul q1))
  have n1 : ¬ G.Col C A B := fun k => nc (by cp ax k)
  obtain ⟨V, M⟩ := model_exists ax h9 Φ t hS n1
  obtain ⟨hAC, hAB, hCB⟩ := ncne ax nc
  have ch : ∀ {W}, Real.cosh (l W C / i) * Real.sin (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * a) →
      QNum (Real.cosh (l W C / i)) ∧ QNum (Real.sinh (l W C / i)) := fun {W} h => by
    have a : QNum (Real.cosh (l W C / i)) := by rw [eq_div_of_mul_eq s0.ne' h]; exact q1.div q2
    exact ⟨a, qnum_sq (by rw [Real.sinh_sq, sq]; exact (a.mul a).sub QNum.one)⟩
  obtain ⟨u1, u2⟩ := ch f2
  obtain ⟨v1, v2⟩ := ch f1
  have cA : l A C / i = l C A / i := t.cong (ax.h1 _ _)
  have cB : l B C / i = l C B / i := t.cong (ax.h1 _ _)
  have triv : ∀ X Y, G.Per X Y Y := fun X Y => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 X Y
  have vC : V C = (1, 0, 0) := by
    have := M.coord (X := C) (ξ := 0) (η := 0) ⟨C, cll ax _ _, fun W _ => triv W C,
      Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t C⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have vA : V A = (Real.cosh (l C A / i), Real.sinh (l C A / i), 0) := by
    have := M.coord (X := A) (ξ := l C A / i) (η := 0) ⟨A, crr ax _ _, fun W _ => triv W A,
      Or.inl ⟨dnn ax Φ t _ _, Or.inr (orefl ax hAC), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    simpa using this
  have vB : V B = (Real.cosh (l C B / i), 0, Real.sinh (l C B / i)) := by
    have := M.coord (X := B) (ξ := 0) (η := l C B / i) ⟨C, cll ax _ _,
      foot_all ax hAC.symm (cll ax _ _) (crr ax _ _) hAC p, Or.inl ⟨le_rfl, Or.inl rfl, dself ax Φ t C⟩,
      Or.inr (Or.inl ⟨t.pos hCB, os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n1, rfl⟩)⟩
    simpa using this
  have hV : ∀ X ∈ ({A, B, C} : Set P), VNum (V X) := fun X hX => by
    rcases hX with k | k | k
    · rw [k, vA, ← cA]; exact ⟨u1, u2, QNum.zero⟩
    · rw [k, vB, ← cB]; exact ⟨v1, QNum.zero, v2⟩
    · rw [k, vC]; exact ⟨QNum.one, QNum.zero, QNum.zero⟩
  have co := fun k => rc_coord ax h9 Φ t hS M hV (r k)
  -- the angle of the polygon
  obtain ⟨nv, ea'⟩ := regular_angle ax h9 Φ t hS h 0
  have w := cis_cnum (ang_coord ax h9 Φ t hS M (co 0) (co 1) (co 2) nv)
  rw [show ang ax Φ (p' 0) (p' 1) (p' 2) = _ from ea'] at w
  rw [regular_total ax h9 Φ t hS h, df] at e
  have dv : defect ax Φ o (p' 0) (p' 1) = (1 - 2 * a) / n := by rw [eq_div_iff n0.ne']; linarith
  have p1 : CNum (cis Real.pi) := cis_cnum (by rw [Real.cos_pi]; exact QNum.one.neg)
  have inv : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by
    have := cis_int x (-1)
    rwa [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  rw [show Real.pi / 2 * ((4 + (1 - 2 * a)) / n) = Real.pi + -(Real.pi / 2 * (2 - 4 / n - defect ax Φ o (p' 0) (p' 1))) by
    rw [dv]; ring, cis_add, inv]
  exact p1.mul w.inv

end Convert

/-- **The figure is converted into a regular polygon** of n corners with ruler and compass: the corners are constructed from
the points of S, and the polygon has, for every area, the area of the N triangles aₖbₖcₖ of the figure. -/
def Converts (T : Tarski P) (α : P → P → P → ℝ) (S : Set P) (n N : ℕ) (a b c : ℕ → P) : Prop :=
  ∃ o p, IsRegular T α n o p ∧ (RC T S o ∧ ∀ k, RC T S (p k)) ∧ ∀ μ, IsArea T μ →
    ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) = ∑ k ∈ Finset.range N, μ (a k) (b k) (c k)

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **Bolyai's last sentence on figures, answered** (§43): "Et potest quaevis figura rectilinea in polygonum regulare n
laterum geometrice converti, siquidem n sub formam GAUSSianam cadat."
In a plane of S let n ≥ 3, and let a rectilinear figure be given: N ≥ 1 triangles, whose corners are constructed from the points
of S.  Let z be the sum of their complements 2R − (angle sum), so that the area is proportional to z (§42).
1. In a regular polygon round a centre the sides are equal and the angles are equal.
2. There is a regular polygon of n corners with the area of the figure exactly if z < 2(n − 2)R.
3. If n is of Gauss's form, ruler and compass convert the figure exactly if also the n-th part of the angle z can be constructed.
4. If n is a power of 2, every figure with z < 2(n − 2)R is converted.
5. If n is not a power of 2, there is a right triangle with two equal angles that is not converted, although a regular
   polygon of n corners and of its area exists; not even the corners alone can be constructed from those of the triangle.
So the sentence is true for n = 2ᵐ, and for no other n; Gauss's form is not enough. -/
theorem bolyai_43_polygon (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
    {n : ℕ} (h3 : 3 ≤ n) :
    (∀ {o p}, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p → ∀ k, (G.planeG P0 Q0).Cong (p k) (p (k + 1)) (p 0) (p 1) ∧
      ¬ (G.planeG P0 Q0).Col (p (k + 1)) (p k) (p (k + 2)) ∧ ang axT Φ (p k) (p (k + 1)) (p (k + 2)) = ang axT Φ (p 0) (p 1) (p 2)) ∧
    (∀ {S : Set {X : P // G.Cong X P0 X Q0}} {N : ℕ} {a b c : ℕ → {X : P // G.Cong X P0 X Q0}}, 0 < N →
      (∀ k < N, RC (G.planeG P0 Q0) S (a k) ∧ RC (G.planeG P0 Q0) S (b k) ∧ RC (G.planeG P0 Q0) S (c k) ∧
        ¬ (G.planeG P0 Q0).Col (a k) (b k) (c k)) → ∀ {z : ℝ}, z = ∑ k ∈ Finset.range N, defect axT Φ (a k) (b k) (c k) →
      ((∃ o p, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p ∧ ∀ μ, IsArea (G.planeG P0 Q0) μ →
        ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) = ∑ k ∈ Finset.range N, μ (a k) (b k) (c k)) ↔ z < 2 * ((n:ℝ) - 2)) ∧
      (GaussForm n → (Converts (G.planeG P0 Q0) (ang axT Φ) S n N a b c ↔ z < 2 * ((n:ℝ) - 2) ∧ RAng axT Φ S (z / n))) ∧
      ((∃ m, n = 2 ^ m) → (Converts (G.planeG P0 Q0) (ang axT Φ) S n N a b c ↔ z < 2 * ((n:ℝ) - 2)))) ∧
    ((¬ ∃ m, n = 2 ^ m) → ∃ a b c, ¬ (G.planeG P0 Q0).Col a c b ∧ ang axT Φ a c b = 1 ∧ ang axT Φ b a c = ang axT Φ a b c ∧
      (∃ o p, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p ∧ ∀ μ, IsArea (G.planeG P0 Q0) μ →
        ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) = μ a c b) ∧
      ∀ o p, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p → (∀ k, RC (G.planeG P0 Q0) {a, b, c} (p k)) →
        ∀ μ, IsArea (G.planeG P0 Q0) μ → ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) ≠ μ a c b) := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ Φ.nE
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨i, -, -, H⟩ := L.s_plane ax hup hn hS
  obtain ⟨t, hT, -⟩ := H hPQ axT h9 Φ
  have h10 : ∀ {A M B N C Q : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      (G.planeG P0 Q0).Corr C Q A M → ¬ (G.planeG P0 Q0).Col B N C →
      (G.planeG P0 Q0).Corr B N C Q := fun h h' k => plane_corr ax hup hn hPQ h h' k
  have dA := defect_isArea axT h9 Φ hT
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- equal sums of defects are equal areas
  have same : ∀ {n N : ℕ} {a b c a' b' c' : ℕ → {X : P // G.Cong X P0 X Q0}},
      ∑ k ∈ Finset.range n, defect axT Φ (a k) (b k) (c k) = ∑ k ∈ Finset.range N, defect axT Φ (a' k) (b' k) (c' k) →
      ∀ μ, IsArea (G.planeG P0 Q0) μ →
        ∑ k ∈ Finset.range n, μ (a k) (b k) (c k) = ∑ k ∈ Finset.range N, μ (a' k) (b' k) (c' k) := fun e μ m => by
    obtain ⟨κ, -, hκ⟩ := bolyai_42 axT h9 Φ hT m
    simp only [hκ, ← Finset.mul_sum, e]
  refine ⟨fun {o p} h k => ?_, fun {S N a b c} N0 h z hz => ?_, fun h2 => ?_⟩
  · obtain ⟨nv, e⟩ := regular_angle axT h9 Φ t hT h k
    exact ⟨(regular_sides axT h9 Φ t hT h k).1, nv, e.trans (regular_angle axT h9 Φ t hT h 0).2.symm⟩
  · have z0 : 0 < z := by
      rw [hz]; exact Finset.sum_pos (fun k hk => defect_pos axT h9 Φ hT (h k (Finset.mem_range.1 hk)).2.2.2)
        ⟨0, Finset.mem_range.2 N0⟩
    have ex : (∃ o p, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p ∧ ∀ μ, IsArea (G.planeG P0 Q0) μ →
        ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) = ∑ k ∈ Finset.range N, μ (a k) (b k) (c k)) ↔ z < 2 * ((n:ℝ) - 2) := by
      constructor
      · rintro ⟨o, p, r, e⟩
        rw [hz, ← e _ dA]; exact regular_lt axT h9 Φ t hT h3 r
      · intro z1
        obtain ⟨o, p, r, e⟩ := regular_of_total axT h9 Φ t hT h3 z0 z1
        exact ⟨o, p, r, same (a := fun _ => o) (b := p) (c := fun k => p (k + 1)) (e.trans hz)⟩
    have mk : GaussForm n → z < 2 * ((n:ℝ) - 2) → RAng axT Φ S (z / (2 * n)) → Converts (G.planeG P0 Q0) (ang axT Φ) S n N a b c :=
      fun g z1 r => by
        obtain ⟨o, p, r, c, e⟩ := regular_rc axT h9 Φ t hT h10 h3 g z1 r
        exact ⟨o, p, r, c, same (a := fun _ => o) (b := p) (c := fun k => p (k + 1)) (e.trans hz)⟩
    refine ⟨ex, fun g => ⟨?_, fun ⟨z1, r⟩ => mk g z1 ?_⟩, fun ⟨m, hm⟩ => ⟨?_, fun z1 => mk ?_ z1 ?_⟩⟩
    · rintro ⟨o, p, r, ⟨-, c⟩, e⟩
      refine ⟨ex.1 ⟨o, p, r, e⟩, ?_⟩
      have := rang_of_regular axT h9 Φ t hT h10 h3 g r c
      rwa [show z / n = defect axT Φ o (p 0) (p 1) by
        rw [hz, ← e _ dA, regular_total axT h9 Φ t hT r, mul_div_cancel_left₀ _ n0.ne']]
    · have := rang_half axT h9 Φ hT r
      rwa [show z / (2 * n) = z / n / 2 by field_simp]
    · rintro ⟨o, p, r, -, e⟩
      exact ex.1 ⟨o, p, r, e⟩
    · refine ⟨by omega, fun q hq d => Or.inl ?_⟩
      rw [hm] at d
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow d)
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hm' : (n:ℝ) = 2 ^ m := by exact_mod_cast hm
      rw [← div_div, hm', hz]
      refine rang_pow axT h9 Φ hT m h ?_
      rw [← hz, ← hm', div_div, div_lt_one (by positivity)]; linarith
  · obtain ⟨a, b, c, nc, e1, e2, lt, no⟩ := no_convert axT h9 Φ t hT h3 h2
    obtain ⟨o, p, r, e⟩ := regular_of_total axT h9 Φ t hT h3 (defect_pos axT h9 Φ hT nc) lt
    refine ⟨a, b, c, nc, e1, e2, ⟨o, p, r, fun μ m => ?_⟩, fun o p r rp μ m k => no o p r rp ?_⟩
    · have := same (n := n) (N := 1) (a := fun _ => o) (b := p) (c := fun k => p (k + 1)) (a' := fun _ => a) (b' := fun _ => c)
        (c' := fun _ => b) (by rw [Finset.sum_range_one]; exact e) μ m
      rwa [Finset.sum_range_one] at this
    · obtain ⟨κ, κ0, hκ⟩ := bolyai_42 axT h9 Φ hT m
      simp only [hκ, ← Finset.mul_sum] at k
      exact mul_left_cancel₀ κ0.ne' k

/-- **For which n is the sentence true?**  Exactly for the powers of 2: in a plane of S, for n ≥ 3, every figure whose area a
regular polygon of n corners can have is converted into one by ruler and compass if and only if n = 2ᵐ. -/
theorem bolyai_43_which (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
    {n : ℕ} (h3 : 3 ≤ n) :
    (∀ (S : Set {X : P // G.Cong X P0 X Q0}) (N : ℕ) (a b c : ℕ → {X : P // G.Cong X P0 X Q0}), 0 < N →
      (∀ k < N, RC (G.planeG P0 Q0) S (a k) ∧ RC (G.planeG P0 Q0) S (b k) ∧ RC (G.planeG P0 Q0) S (c k) ∧
        ¬ (G.planeG P0 Q0).Col (a k) (b k) (c k)) →
      (∃ o p, IsRegular (G.planeG P0 Q0) (ang axT Φ) n o p ∧ ∀ μ, IsArea (G.planeG P0 Q0) μ →
        ∑ k ∈ Finset.range n, μ o (p k) (p (k + 1)) = ∑ k ∈ Finset.range N, μ (a k) (b k) (c k)) →
      Converts (G.planeG P0 Q0) (ang axT Φ) S n N a b c) ↔ ∃ m, n = 2 ^ m := by
  obtain ⟨-, h, no⟩ := bolyai_43_polygon ax hup hn hS hPQ axT Φ h3
  refine ⟨fun all => ?_, fun hm S N a b c N0 k e => ?_⟩
  · by_contra h2
    obtain ⟨a, b, c, nc, -, -, ⟨o, p, r, e⟩, bad⟩ := no h2
    obtain ⟨o', p', r', ⟨-, rp⟩, e'⟩ := all {a, b, c} 1 (fun _ => a) (fun _ => c) (fun _ => b) one_pos
      (fun _ _ => ⟨.given (by simp), .given (by simp), .given (by simp), nc⟩)
      ⟨o, p, r, fun μ m => by rw [Finset.sum_range_one]; exact e μ m⟩
    obtain ⟨L⟩ := lframe_exists ax hup hn hPQ Φ.nE
    obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
    have hT := plane_S ax hup hn hS hPQ Φ.nE
    have m := defect_isArea axT h9 Φ hT
    exact bad o' p' r' rp _ m (by have := e' _ m; rwa [Finset.sum_range_one] at this)
  · obtain ⟨h1, -, h4⟩ := h N0 k rfl
    exact (h4 hm).2 (h1.1 e)

end LFrame

end Tarski
end Bolyai.Absolute
