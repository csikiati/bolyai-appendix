import Bolyai.Uniform

/-!
# The figures of §43

"⊙s = tang² z · □"; the regular quadrilateral of Fig. 23; and
"theoremate §42 facile ad quaelibet polygona extenso".

* `IsConvex`, `polygon_defect`: §42 for convex polygons;
* `quadrilateral`: the regular quadrilateral with the angles ½R, from the triangle R, ½R, ¼R;
* `far_small`, `open_defect`, `fills`: the figure bacn between two parallels and a segment;
* `three_ends`, `rays_between`, `two_parallel`: the figure between three parallels;
* `corr_of_two`, `arc_tan`: any two points on corresponding parallels, and r = i tang z;
* `LFrame.bolyai_43_figures`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Polygons (§42, "facile ad quaelibet polygona extenso") -/

section Polygons

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- The line oq through the crossing point x of oq and bc splits the angle boc. -/
theorem ang_cross {O Q B C X : P} (n : ¬ G.Col O B C) (nB : ¬ G.Col O Q B) (nC : ¬ G.Col O Q C)
    (b1 : G.Bet O X Q) (b2 : G.Bet B X C) : ang ax Φ B O C = ang ax Φ B O Q + ang ax Φ Q O C := by
  have cX : G.Col O Q X := by cb ax b1
  have hXO : X ≠ O := fun e => n (by rw [e] at b2; cb ax b2)
  have hXB : X ≠ B := fun e => nB (by rw [← e]; exact cX)
  have hXC : X ≠ C := fun e => nC (by rw [← e]; exact cX)
  have hQO : Q ≠ O := fun e => nB (by rw [e]; exact caa ax _ _)
  have o : G.Out O Q X := ⟨hQO, hXO, Or.inr b1⟩
  have n1 : ¬ G.Col O B X := fun k => n (c3 ax hXB (by cp ax k) (crr ax _ _) (by cb ax b2))
  have n2 : ¬ G.Col O X C := fun k => n (c3 ax hXC (by cp ax k) (by cb ax b2) (crr ax _ _))
  rw [ang_split ax h9 Φ n b2 hXB hXC, ang_out ax Φ n1 (orefl ax (ncne ax n).1.symm) o,
    ang_out ax Φ n2 o (orefl ax (ncne ax n).2.1.symm)]

/-- **A convex polygon** p₀, p₁, …, pₙ₋₁: no three corners are on a line, and for four corners in their order the
line from the first to the third crosses that from the second to the fourth. -/
def IsConvex (T : Tarski P) (n : ℕ) (p : ℕ → P) : Prop :=
  (∀ i j k, i < j → j < k → k < n → ¬ T.Col (p i) (p j) (p k)) ∧
    ∀ i j k m, i < j → j < k → k < m → m < n → ∃ X, T.Bet (p i) X (p k) ∧ T.Bet (p j) X (p m)

/-- **The defect of a polygon** of n + 3 corners: the triangles from p₀ have together the defect
2(n + 1)R − (sum of the angles of the polygon). -/
theorem polygon_defect {p : ℕ → P} (n : ℕ) (h : IsConvex G (n + 3) p) :
    ∑ k ∈ Finset.range (n + 1), defect ax Φ (p 0) (p (k + 1)) (p (k + 2)) = 2 * (n + 1) -
      (ang ax Φ (p (n + 2)) (p 0) (p 1) + ∑ k ∈ Finset.range (n + 1), ang ax Φ (p k) (p (k + 1)) (p (k + 2)) +
        ang ax Φ (p (n + 1)) (p (n + 2)) (p 0)) := by
  induction n with
  | zero =>
    have c := h.1 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero]
    rw [defect_nc ax Φ c, ang_comm ax Φ (X := p 2) (Y := p 0) (Z := p 1) (fun k => c (by cp ax k)),
      ang_comm ax Φ (X := p 1) (Y := p 2) (Z := p 0) (fun k => c (by cp ax k))]
    ring
  | succ n ih =>
    have h' : IsConvex G (n + 3) p := ⟨fun i j k a b c => h.1 i j k a b (by omega),
      fun i j k m a b c d => h.2 i j k m a b c (by omega)⟩
    have e := ih h'
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => ang ax Φ (p k) (p (k + 1)) (p (k + 2)))]
    have N := h.1
    have a1 := N 0 (n + 2) (n + 3) (by omega) (by omega) (by omega)
    have a2 := N 0 1 (n + 3) (by omega) (by omega) (by omega)
    have a3 := N 0 1 (n + 2) (by omega) (by omega) (by omega)
    have a4 := N (n + 1) (n + 2) (n + 3) (by omega) (by omega) (by omega)
    have a5 := N 0 (n + 1) (n + 2) (by omega) (by omega) (by omega)
    obtain ⟨X, x1, x2⟩ := h.2 0 1 (n + 2) (n + 3) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨Y, y1, y2⟩ := h.2 0 (n + 1) (n + 2) (n + 3) (by omega) (by omega) (by omega) (by omega)
    have s1 := ang_cross ax h9 Φ a2 (fun k => a3 (by cp ax k)) a1 x1 x2
    have s2 := ang_cross ax h9 Φ (O := p (n + 2)) (Q := p 0) (fun k => a4 (by cp ax k)) (fun k => a5 (by cp ax k))
      (fun k => a1 (by cp ax k)) (bs ax y1) y2
    have d := defect_nc ax Φ a1
    have c1 := ang_comm ax Φ (X := p 1) (Y := p 0) (Z := p (n + 3)) a2
    have c2 := ang_comm ax Φ (X := p 1) (Y := p 0) (Z := p (n + 2)) a3
    have c3' := ang_comm ax Φ (X := p 0) (Y := p (n + 3)) (Z := p (n + 2)) (fun k => a1 (by cp ax k))
    push_cast
    rw [e, show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl]
    linarith

end Polygons

/-! ### The regular quadrilateral □ (Fig. 23) -/

section Fig23

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9

/-- An angle of the measure 1 is right. -/
theorem per_of_ang {X Y Z : P} (n : ¬ G.Col Y X Z) (h : ang ax Φ X Y Z = 1) : G.Per X Y Z := by
  obtain ⟨Q, pQ, oQ⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n
  have nQ : ¬ G.Col Y X Q := by obtain ⟨_, -, u⟩ := oQ; exact u.1
  have e := ang_right ax h9 Φ pQ (ncne ax n).1.symm (ncne ax nQ).2.1.symm
  have c := (Φ.conga_iff_ameas_eq ax h9 nQ n).2 (by rw [← ang, ← ang, e, h])
  exact per_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c pQ

include t

omit h9 in
/-- Two right triangles with equal legs. -/
theorem right_twins {A U V W Z : P} (n : ¬ G.Col A U V) (p : G.Per U A V) (n' : ¬ G.Col A W Z) (p' : G.Per W A Z)
    (e1 : G.Cong A U A W) (e2 : G.Cong A V A Z) : G.Cong U V W Z := by
  refine t.eq (d_eq_of_cosh ax Φ t ?_)
  have a := t.pyth (A := U) (B := V) (C := A) (fun k => n (by cp ax k)) p
  have b := t.pyth (A := W) (B := Z) (C := A) (fun k => n' (by cp ax k)) p'
  have cm := dcomm ax Φ t
  have f1 := t.cong e1
  have f2 := t.cong e2
  rw [a, b, cm V A, cm U A, cm Z A, cm W A, f1, f2]

/-- **The regular quadrilateral of Fig. 23**: from a triangle abc with the angles acb = R, bac = ½R, abc = ¼R, by
reflection in c and in a.  Its sides are equal, its angles are ½R, its diagonals halve each other in a. -/
theorem quadrilateral {S : Set P} {A B C : P} (ra : RC G S A) (rb : RC G S B) (rc : RC G S C) (n : ¬ G.Col A C B)
    (p : G.Per A C B) (aA : ang ax Φ B A C = 1 / 2) (aB : ang ax Φ A B C = 1 / 4) :
    ∃ B' D D', (RC G S B' ∧ RC G S D ∧ RC G S D') ∧ (G.Midpoint A B D ∧ G.Midpoint A B' D') ∧
      (¬ G.Col B B' D ∧ ¬ G.Col B D D') ∧
      (G.Cong B B' B' D ∧ G.Cong B B' D D' ∧ G.Cong B B' D' B) ∧
      (ang ax Φ D' B B' = 1 / 2 ∧ ang ax Φ B B' D = 1 / 2 ∧ ang ax Φ B' D D' = 1 / 2 ∧ ang ax Φ D D' B = 1 / 2) ∧
      defect ax Φ B B' D + defect ax Φ B D D' = 2 := by
  obtain ⟨hAC, hAB, hCB⟩ := ncne ax n
  obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C B
  obtain ⟨D, mD⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A B
  obtain ⟨D', mD'⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A B'
  have hCB' : C ≠ B' := fun e => hCB (by have := mB.2; rw [← e] at this; exact (ax.h3 _ _ _ this).symm)
  have cB : G.Col C B B' := by cb ax mB.1
  have eB : G.Cong A B A B' := by
    obtain ⟨B2, m2, e⟩ := p
    have : B2 = B' := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mB
    rw [← this]; exact e
  have hBB : B ≠ B' := fun e => hCB (by rw [← e] at mB; exact (ax.h6 _ _ mB.1).symm)
  have n0 : ¬ G.Col A B B' := fun k => n (c3 ax hBB (by cp ax k) (by cp ax cB) (cll ax _ _))
  -- the angle at a is right
  have tw : ang ax Φ C A B' = 1 / 2 := by
    rw [← aA, ang_comm ax Φ (X := B) (Y := A) (Z := C) (fun k => n (by cp ax k))]
    exact (ang_cong ax Φ n (cong_refl ax.h1 ax.h2 _ _) eB (by have := mB.2; cg ax this)).symm
  have a1 : ang ax Φ B A B' = 1 := by
    rw [ang_split ax h9 Φ n0 mB.1 hCB hCB', aA, tw]; norm_num
  have p0 := per_of_ang ax h9 Φ n0 a1
  -- the four corners around a
  have hAB' := (ncne ax n0).2.1
  have hAD : A ≠ D := fun e => hAB (by have := mD.2; rw [← e] at this; exact (ax.h3 _ _ _ this).symm)
  have hAD' : A ≠ D' := fun e => hAB' (by have := mD'.2; rw [← e] at this; exact (ax.h3 _ _ _ this).symm)
  have cD : G.Col A B D := by cb ax mD.1
  have cD' : G.Col A B' D' := by cb ax mD'.1
  have ps : ∀ {X Y Z : P}, G.Per X Y Z → G.Per Z Y X := fun h => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h
  have pc : ∀ {X X' Z : P}, G.Per X A Z → X ≠ A → G.Col A X X' → G.Per X' A Z := fun h h1 h2 =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h h1 h2
  have p1 : G.Per B' A D := ps (pc p0 hAB.symm cD)
  have p2 : G.Per D A D' := ps (pc p1 hAB'.symm cD')
  have p3 : G.Per D' A B := pc (ps p0) hAB'.symm cD'
  have n1 : ¬ G.Col A B' D := fun k => n0 (c3 ax hAD (cll ax _ _) (by cp ax cD) (by cp ax k))
  have n2 : ¬ G.Col A D D' := fun k => n1 (c3 ax hAD' (cll ax _ _) (by cp ax cD') (by cp ax k))
  have n3 : ¬ G.Col A D' B := fun k => n0 (c3 ax hAD' (cll ax _ _) (by cp ax k) (by cp ax cD'))
  have f1 : G.Cong A B A D := by have := mD.2; cg ax this
  have f2 : G.Cong A B' A D' := by have := mD'.2; cg ax this
  have f3 : G.Cong A B' A D := ctr ax (cong_symm ax.h1 ax.h2 eB) f1
  have f4 : G.Cong A B A D' := ctr ax eB f2
  have s1 := right_twins ax Φ t n0 p0 n1 p1 eB f3
  have s2 := right_twins ax Φ t n0 p0 n2 p2 f1 f2
  have s3 := right_twins ax Φ t n0 p0 n3 p3 f4 (cong_symm ax.h1 ax.h2 eB)
  -- the angles at the corners
  have q1 : ang ax Φ A B B' = 1 / 4 := by
    rw [← aB]
    exact ang_out ax Φ (fun k => n0 (by cp ax k)) (orefl ax hAB) ⟨hCB, hBB.symm, Or.inl mB.1⟩
  have q2 : ang ax Φ A B' B = 1 / 4 := by
    rw [← q1]
    exact ang_cong ax Φ (fun k => n0 (by cp ax k)) (by cg ax eB) (ax.h1 _ _) eB
  have go : ∀ {U V : P}, G.Cong A B A U → G.Cong A B' A V → G.Cong B B' U V → ang ax Φ A U V = 1 / 4 ∧
      ang ax Φ A V U = 1 / 4 := fun {U V} g1 g2 g3 => by
    refine ⟨?_, ?_⟩
    · rw [← q1]; exact (ang_cong ax Φ (fun k => n0 (by cp ax k)) (by cg ax g1) g3 g2).symm
    · rw [← q2]; exact (ang_cong ax Φ (fun k => n0 (by cp ax k)) (by cg ax g2) (by cg ax g3) g1).symm
  obtain ⟨g1, g1'⟩ := go eB f3 s1
  obtain ⟨g2, g2'⟩ := go f1 f2 s2
  obtain ⟨g3, g3'⟩ := go f4 (cong_symm ax.h1 ax.h2 eB) s3
  have m1 : ¬ G.Col B B' D' := fun k => n0 (by
    have hh : B' ≠ D' := fun e => hAB' (by rw [← e] at mD'; exact (ax.h6 _ _ mD'.1).symm)
    exact c3 ax hh (by cp ax cD') (by cp ax k) (cll ax _ _))
  have hBD : B ≠ D := fun e => hAB (by rw [← e] at mD; exact (ax.h6 _ _ mD.1).symm)
  have m2 : ¬ G.Col B B' D := fun k => n0 (c3 ax hBD (by cp ax cD) (cll ax _ _) (by cp ax k))
  have m3 : ¬ G.Col B D D' := fun k => n3 (c3 ax hBD (by cp ax cD) (by cp ax k) (cll ax _ _))
  have m4 : ¬ G.Col B' D D' := fun k => n1 (by
    have hh : B' ≠ D' := fun e => hAB' (by rw [← e] at mD'; exact (ax.h6 _ _ mD'.1).symm)
    exact c3 ax hh (by cp ax cD') (cll ax _ _) (by cp ax k))
  have w1 : ang ax Φ D' B B' = 1 / 2 := by
    rw [ang_split ax h9 Φ (A := B) (B := D') (C := B') (D := A) (fun k => m1 (by cp ax k)) (bs ax mD'.1) hAD' hAB',
      ang_comm ax Φ (X := D') (Y := B) (Z := A) (fun k => n3 (by cp ax k)), g3', q1]; norm_num
  have w2 : ang ax Φ B B' D = 1 / 2 := by
    rw [ang_split ax h9 Φ (A := B') (B := B) (C := D) (D := A) (fun k => m2 (by cp ax k)) mD.1 hAB hAD,
      ang_comm ax Φ (X := B) (Y := B') (Z := A) (fun k => n0 (by cp ax k)), q2, g1]; norm_num
  have w3 : ang ax Φ B' D D' = 1 / 2 := by
    rw [ang_split ax h9 Φ (A := D) (B := B') (C := D') (D := A) (fun k => m4 (by cp ax k)) mD'.1 hAB' hAD',
      ang_comm ax Φ (X := B') (Y := D) (Z := A) (fun k => n1 (by cp ax k)), g1', g2]; norm_num
  have w4 : ang ax Φ D D' B = 1 / 2 := by
    rw [ang_split ax h9 Φ (A := D') (B := D) (C := B) (D := A) (fun k => m3 (by cp ax k)) (bs ax mD.1) hAD hAB,
      ang_comm ax Φ (X := D) (Y := D') (Z := A) (fun k => n2 (by cp ax k)), g2', g3]; norm_num
  have o1 : G.Out B D A := ⟨hBD.symm, hAB, Or.inr mD.1⟩
  have o2 : G.Out D B A := ⟨hBD, hAD, Or.inr (bs ax mD.1)⟩
  have v1 : ang ax Φ B' B D = 1 / 4 := by
    rw [← q1, ang_comm ax Φ (X := A) (Y := B) (Z := B') (fun k => n0 (by cp ax k))]
    exact (ang_out ax Φ (fun k => n0 (by cp ax k)) (orefl ax hBB.symm) o1)|>.symm
  have v2 : ang ax Φ B D B' = 1 / 4 := by
    rw [← g1']; exact (ang_out ax Φ (fun k => n1 (by cp ax k)) o2 (orefl ax (ncne ax n1).2.2)).symm
  have v3 : ang ax Φ D B D' = 1 / 4 := by
    rw [← g3']; exact (ang_out ax Φ (fun k => n3 (by cp ax k)) o1 (orefl ax (ncne ax n3).2.2)).symm
  have v4 : ang ax Φ B D D' = 1 / 4 := by
    rw [← g2]; exact (ang_out ax Φ (fun k => n2 (by cp ax k)) o2 (orefl ax (ncne ax n2).2.2.symm)).symm
  refine ⟨B', D, D', ⟨rc_reflect ax rb rc mB, rc_reflect ax rb ra mD, rc_reflect ax (rc_reflect ax rb rc mB) ra mD'⟩,
    ⟨mD, mD'⟩, ⟨m2, m3⟩, ⟨s1, s2, s3⟩, ⟨w1, w2, w3, w4⟩, ?_⟩
  rw [defect_nc ax Φ m2, defect_nc ax Φ m3, v1, w2, v2, v3, v4,
    ang_comm ax Φ (X := B) (Y := D') (Z := D) (fun k => m3 (by cp ax k)), w4]
  norm_num

end Fig23

/-! ### The figures between parallels: bacn = zi² -/

section Parallels

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
  (hS : G.SPar)

omit ax h9 t hS in
/-- What the two laws of cosines say of the sines. -/
theorem sines_of_cosines {A B D S T U C1 C2 : ℝ} (hA : A ^ 2 = S ^ 2 + 1) (hB : B ^ 2 = T ^ 2 + 1)
    (hD : D ^ 2 = U ^ 2 + 1) (h1 : D = A * B - S * T * C1) (h2 : B = A * D - S * U * C2) :
    S ^ 2 * (U ^ 2 * (1 - C2 ^ 2)) = S ^ 2 * (T ^ 2 * (1 - C1 ^ 2)) := by
  have e1 : (S * T * C1) ^ 2 = (A * B - D) ^ 2 := by rw [h1]; ring
  have e2 : (S * U * C2) ^ 2 = (A * D - B) ^ 2 := by
    have : S * U * C2 = A * D - B := by linarith
    rw [this]
  linear_combination e1 - e2 + (B ^ 2 - D ^ 2) * hA + S ^ 2 * hB - S ^ 2 * hD

omit ax h9 t hS in
theorem two_estimates {ε k A B D : ℝ} (e0 : 0 < ε) (big : 1 + 1 / ε ^ 2 < A ^ 2 * k ^ 2)
    (low : (k * (A * B)) ^ 2 ≤ D ^ 2) (up : ε ^ 2 * (D ^ 2 - 1) ≤ B ^ 2 - 1) (hB : 1 ≤ B) : False := by
  have e2 := pow_pos e0 2
  have b2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have a1 : (1 + 1 / ε ^ 2) * B ^ 2 < D ^ 2 := by
    have := mul_lt_mul_of_pos_right big (show 0 < B ^ 2 by linarith)
    linarith [show (k * (A * B)) ^ 2 = A ^ 2 * k ^ 2 * B ^ 2 by ring]
  have a2 := mul_lt_mul_of_pos_left a1 e2
  rw [← mul_assoc, show ε ^ 2 * (1 + 1 / ε ^ 2) = ε ^ 2 + 1 by field_simp] at a2
  have a3 := mul_nonneg e2.le (show 0 ≤ B ^ 2 - 1 by linarith)
  linarith

omit ax h9 t hS in
theorem sin_between {m ω : ℝ} (m0 : 0 < m) (a : m ≤ ω) (b : m ≤ 2 - ω) :
    Real.sin (Real.pi / 2 * m) ≤ Real.sin (Real.pi / 2 * ω) := by
  have p0 := half_pos Real.pi_pos
  have a1 : Real.pi / 2 * m ≤ Real.pi / 2 * ω := mul_le_mul_of_nonneg_left a p0.le
  have a2 : Real.pi / 2 * m ≤ Real.pi / 2 * (2 - ω) := mul_le_mul_of_nonneg_left b p0.le
  have a3 : -(Real.pi / 2) ≤ Real.pi / 2 * m := by linarith [mul_pos p0 m0]
  by_cases c : ω ≤ 1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two a3 (mul_le_of_le_one_right p0.le c) a1
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two a3 (mul_le_of_le_one_right p0.le (by linarith [not_le.1 c])) a2
    rwa [show Real.pi / 2 * (2 - ω) = Real.pi - Real.pi / 2 * ω by ring, Real.sin_pi_sub] at this

omit ax h9 t hS in
/-- cosh x cosh y − sinh x sinh y g ≥ (1 − |g|) cosh x cosh y. -/
theorem cosh_low {x y g : ℝ} (hx : 0 < Real.sinh x) (hy : 0 < Real.sinh y) :
    (1 - |g|) * (Real.cosh x * Real.cosh y) ≤ Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y * g := by
  have b1 := mul_le_mul (Real.sinh_lt_cosh x).le (Real.sinh_lt_cosh y).le hy.le (Real.cosh_pos x).le
  have b2 := mul_le_mul_of_nonneg_left (le_abs_self g) (mul_pos hx hy).le
  have b3 := mul_le_mul_of_nonneg_left b1 (abs_nonneg g)
  linarith

include ax h9 t hS

/-- **The far angles vanish**: when x runs away on the ray ax₀, the angle axy tends to 0, for all y on the ray
ay₀ at once. -/
theorem far_small {A X0 Y0 : P} (n : ¬ G.Col A X0 Y0) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ X Y, G.Out A X X0 → G.Out A Y Y0 → K < d A X → ang ax Φ A X Y < η := by
  have pi0 := Real.pi_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ang ax Φ X0 A Y0 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact Φ.ameas_pos ax h9 n
  have θ2 : θ < 2 := by rw [hθ]; exact Φ.ameas_lt_two ax h9 n
  obtain ⟨m, hm⟩ : ∃ m, m = min η (min θ 1) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min hη (lt_min θ0 one_pos)
  have m1 : m ≤ η := by rw [hm]; exact min_le_left _ _
  have m2 : m ≤ θ := by rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.sin (Real.pi / 2 * m) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  obtain ⟨g, hg⟩ : ∃ g, g = Real.cos (Real.pi / 2 * θ) := ⟨_, rfl⟩
  have s0 : 0 < Real.sin (Real.pi / 2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have g1 : |g| < 1 := by
    refine abs_lt_of_sq_lt_sq ?_ zero_le_one
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * θ)
    rw [← hg] at this; linarith [pow_pos s0 2]
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - |g| := ⟨_, rfl⟩
  have k0 : 0 < k := by linarith
  refine ⟨(1 + 1 / ε ^ 2) / k ^ 2, fun X Y oX oY hK => ?_⟩
  have n' : ¬ G.Col A X Y := fun q => n (by
    have a := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    have b := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
    exact c3 ax oX.1.symm (cll ax _ _) a (c3 ax oY.1.symm (cll ax _ _) (by cp ax q) b))
  have eθ : ang ax Φ X A Y = θ := by rw [hθ]; exact (ang_out ax Φ n oX oY).symm
  by_contra q
  have q := not_lt.1 q
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ang ax Φ A X Y := ⟨_, rfl⟩
  rw [← hω] at q
  have two := ang_two ax h9 Φ (A := Y) (B := A) (C := X) (fun k => n' (by cp ax k))
  rw [ang_comm ax Φ (X := Y) (Y := A) (Z := X) (fun k => n' (by cp ax k)), eθ,
    ang_comm ax Φ (X := Y) (Y := X) (Z := A) (fun k => n' (by cp ax k)), ← hω] at two
  have sω : ε ≤ Real.sin (Real.pi / 2 * ω) := by rw [hε]; exact sin_between m0 (m1.trans q) (by linarith)
  have cm := dcomm ax Φ t
  have l1 := law_cos ax h9 Φ t hS n'
  have l2 := law_cos ax h9 Φ t hS (A := X) (B := A) (C := Y) (fun k => n' (by cp ax k))
  rw [eθ, ← hg] at l1
  rw [← hω, cm X A] at l2
  have hAX := (ncne ax n').1
  have hAY := (ncne ax n').2.1
  have Sx := trig_sinh_pos ax Φ t hAX
  have Sy := trig_sinh_pos ax Φ t hAY
  have cx := Real.cosh_sq (d A X)
  have cy := Real.cosh_sq (d A Y)
  have cd := Real.cosh_sq (d X Y)
  have s := mul_left_cancel₀ (pow_pos Sx 2).ne' (sines_of_cosines cx cy cd l1 l2)
  rw [← Real.sin_sq] at s
  have big : (1 + 1 / ε ^ 2) / k ^ 2 < Real.cosh (d A X) ^ 2 := by
    have a := self_le_sinh (t.pos hAX).le
    have b := (Real.sinh_lt_cosh (d A X)).le
    linarith [le_self_pow₀ (cosh_ge (d A X)) two_ne_zero]
  rw [div_lt_iff₀ (pow_pos k0 2)] at big
  have low : k * (Real.cosh (d A X) * Real.cosh (d A Y)) ≤ Real.cosh (d X Y) := by
    rw [l1, hk]; exact cosh_low Sx Sy
  have low2 := pow_le_pow_left₀ (by positivity) low 2
  have up : ε ^ 2 * Real.sinh (d X Y) ^ 2 ≤ Real.sinh (d A Y) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ε0.le sω 2) (sq_nonneg (Real.sinh (d X Y)))
    have b := mul_le_mul_of_nonneg_left (show 1 - g ^ 2 ≤ 1 by linarith [sq_nonneg g]) (sq_nonneg (Real.sinh (d A Y)))
    linarith
  exact two_estimates ε0 big low2 (by rw [cd, cy, add_sub_cancel_right, add_sub_cancel_right]; exact up) (cosh_ge (d A Y))

omit t hS in
/-- A point x of the ray ab lies in the angle acn, if cn ∥ ab. -/
theorem in_strip_angle {A B C N X : P} (h : G.BolyaiPar C N A B) (oX : G.Out A X B) :
    ¬ G.Col C A X ∧ ¬ G.Col C A N ∧ ¬ G.Col C X N ∧ G.InAngle X A C N := by
  obtain ⟨nN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have nX : ¬ G.Col C A X := fun k => h.1 (c3 ax oX.1.symm (cll ax _ _) cX (by cp ax k))
  have hAC : A ≠ C := (ncne ax nX).1.symm
  have o1 : G.OS A C N X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (cll ax _ _) (out_symm oX)
  have o2 : G.OS C A N X := os_sameline ax hAC hAC.symm (crr ax _ _) (cll ax _ _) o1
  have miss := h.2.2.1
  have nXN : ¬ G.Col C X N := fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
    (by cp ax k) (by cp ax cX)
  refine ⟨nX, fun k => nN (by cp ax k), nXN, ?_⟩
  rcases os_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (fun k => nN (by cp ax k)) nX o2 with o | o | o
  · exact absurd (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this) nXN
  · exfalso
    obtain ⟨-, -, -, W, bW, oW⟩ := o
    refine miss ⟨W, ?_, ?_⟩
    · rcases oW with e | o
      · exact Or.inl e
      · exact Or.inr o
    · by_cases e : W = A
      · exact Or.inl e
      · exact Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨e, oX.1, Or.inl bW⟩ oX)
  · exact o

/-- **The defect of the figure bacn**, cn ∥ ab: the triangles acx have a smaller defect than z = 2R − bac − acn, and
come as near to it as we please when x runs away on ab. -/
theorem open_defect {A B C N : P} (h : G.BolyaiPar C N A B) :
    (∀ X, G.Out A X B → defect ax Φ A C X < 2 - ang ax Φ C A B - ang ax Φ A C N) ∧
      ∀ η, 0 < η → ∃ K, ∀ X, G.Out A X B → K < d A X →
        2 - ang ax Φ C A B - ang ax Φ A C N - η < defect ax Φ A C X := by
  have nB : ¬ G.Col A B C := h.1
  have key : ∀ X, G.Out A X B → defect ax Φ A C X = 2 - ang ax Φ C A B - ang ax Φ A C X - ang ax Φ A X C ∧
      ang ax Φ A C N = ang ax Φ A C X + ang ax Φ X C N ∧ ang ax Φ X C N < ang ax Φ A X C ∧ 0 < ang ax Φ X C N := by
    intro X oX
    obtain ⟨n1, n2, n3, inA⟩ := in_strip_angle ax h9 h oX
    have a1 := Φ.ameas_add ax h9 n2 n1 n3 inA
    have a2 := defect_nc ax Φ (A := A) (B := C) (C := X) (fun k => n1 (by cp ax k))
    have a3 := ang_out ax Φ (X := C) (Y := A) (Z := B) (fun k => nB (by cp ax k)) (orefl ax (ncne ax n1).1) oX
    have p := Φ.ameas_pos ax h9 (A := X) (B := C) (C := N) n3
    refine ⟨by rw [a2, a3], a1, ?_, p⟩
    -- cn ∥ xb'
    obtain ⟨W, bW, hW⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A X
    have oW : G.Out A X W := ⟨oX.1, fun e => oX.1 (by rw [e] at bW; exact (ax.h6 _ _ bW).symm), Or.inl bW⟩
    have par : G.BolyaiPar C N X W := by
      exact bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
        (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oW) oX) bW hW.symm
    have s := par_sum_lt ax h9 Φ hS par
    have u := Φ.ameas_supp ax h9 (A := A) (B := X) (C := C) (D := W) (fun k => n1 (by cp ax k)) bW hW.symm
    have nWC : ¬ G.Col X W C := par.1
    have c := ang_comm ax Φ (X := C) (Y := X) (Z := W) (fun k => nWC (by cp ax k))
    simp only [ang] at *
    linarith
  refine ⟨fun X oX => ?_, fun η hη => ?_⟩
  · obtain ⟨e1, e2, e3, -⟩ := key X oX
    linarith
  · obtain ⟨K, hK⟩ := far_small ax h9 Φ t hS nB hη
    refine ⟨K, fun X oX kX => ?_⟩
    obtain ⟨e1, e2, -, e4⟩ := key X oX
    have := hK X C oX (orefl ax (ncne ax nB).2.1.symm) kX
    linarith

omit ax h9 t hS in
/-- The points inside the figure bacn: in the angle acn, on c's side of ab. -/
def Inside (T : Tarski P) (A B C N X : P) : Prop := T.InAngle X A C N ∧ ¬ T.Out C X N ∧ T.OS A B C X

omit t hS h9 in
/-- **The triangles acx fill the figure bacn**: every point inside lies on a line from c to a point of ab. -/
theorem fills {A B C N X : P} (h : G.BolyaiPar C N A B) (hX : Inside G A B C N X) :
    ∃ Y, G.OnRay A B Y ∧ G.Bet C X Y := by
  obtain ⟨Y, r1, r2⟩ := h.2.2.2 X hX.1 hX.2.1
  have cY : G.Col A B Y := by
    rcases r2 with e | o
    · rw [e]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this
  refine ⟨Y, r2, ?_⟩
  rcases r1 with e | o
  · exact absurd (by rw [← e]; exact cY) h.1
  rcases o.2.2 with b | b
  · exfalso
    have nX : ¬ G.Col A B X := by obtain ⟨_, -, u⟩ := hX.2.2; exact u.1
    exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨h.1, nX, Y, cY, b⟩ hX.2.2
  · exact b

/-! ### Three lines, each parallel to the two others -/

/-- **The area between three parallels, by the defects**: b, a, c on a line, am any ray from a.  The triangles
yxz with x, y, z far out on ab, am, ac have defects as near to 2R as we please. -/
theorem three_ends {A B C M : P} (bA : G.Bet B A C) (hC : C ≠ A) (n : ¬ G.Col A B M) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ X Y Z, G.Out A X B → G.Out A Y M → G.Out A Z C → K < d A X → K < d A Y → K < d A Z →
      2 - η < defect ax Φ Y X Z := by
  have nC : ¬ G.Col A C M := fun k => n (c3 ax hC.symm (cll ax _ _) (by cb ax bA) k)
  have e4 : 0 < η / 4 := by linarith
  obtain ⟨K1, h1⟩ := far_small ax h9 Φ t hS n e4
  obtain ⟨K2, h2⟩ := far_small ax h9 Φ t hS (A := A) (X0 := M) (Y0 := B) (fun k => n (by cp ax k)) e4
  obtain ⟨K3, h3⟩ := far_small ax h9 Φ t hS nC e4
  obtain ⟨K4, h4⟩ := far_small ax h9 Φ t hS (A := A) (X0 := M) (Y0 := C) (fun k => nC (by cp ax k)) e4
  refine ⟨max (max K1 K2) (max K3 K4), fun X Y Z oX oY oZ kX kY kZ => ?_⟩
  simp only [max_lt_iff] at kX kY kZ
  have a1 := h1 X Y oX oY kX.1.1
  have a2 := h2 Y X oY oX kY.1.2
  have a3 := h3 Z Y oZ oY kZ.2.1
  have a4 := h4 Y Z oY oZ kY.2.2
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ
  have n1 : ¬ G.Col A X Y := fun q => n (c3 ax oX.1.symm (cll ax _ _) cX (c3 ax oY.1.symm (cll ax _ _) (by cp ax q) cY))
  have n2 : ¬ G.Col A Z Y := fun q => nC (c3 ax oZ.1.symm (cll ax _ _) cZ (c3 ax oY.1.symm (cll ax _ _) (by cp ax q) cY))
  have b : G.Bet X A Z := bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oX)
    (bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oZ) (bs ax bA)))
  have n3 : ¬ G.Col Y X Z := fun k => by
    have hXZ : X ≠ Z := fun e => oX.1 (by rw [← e] at b; exact ax.h6 _ _ b)
    exact n1 (c3 ax hXZ (by cb ax b) (cll ax _ _) (by cp ax k))
  have s := (defect_isArea ax h9 Φ hS).add n3 b oX.1.symm oZ.1.symm
  have su := Φ.ameas_supp ax h9 (A := X) (B := A) (C := Y) (D := Z) n1 b oZ.1
  have d1 := defect_nc ax Φ (A := Y) (B := X) (C := A) (fun k => n1 (by cp ax k))
  have d2 := defect_nc ax Φ (A := Y) (B := A) (C := Z) (fun k => n2 (by cp ax k))
  have c1 := ang_comm ax Φ (X := X) (Y := Y) (Z := A) (fun k => n1 (by cp ax k))
  have c2 := ang_comm ax Φ (X := Y) (Y := X) (Z := A) (fun k => n1 (by cp ax k))
  have c3' := ang_comm ax Φ (X := Y) (Y := A) (Z := X) (fun k => n1 (by cp ax k))
  have c4 := ang_comm ax Φ (X := Y) (Y := Z) (Z := A) (fun k => n2 (by cp ax k))
  simp only [ang] at *
  linarith

omit t hS h9 in
theorem defect_lt_two {A B C : P} (h9 : G.A9) : defect ax Φ A B C < 2 := by
  by_cases n : G.Col A B C
  · rw [defect, ite_eq_left n]; norm_num
  · rw [defect_nc ax Φ n]
    have a := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) n
    have b := Φ.ameas_pos ax h9 (A := A) (B := B) (C := C) (fun k => n (by cp ax k))
    have c := Φ.ameas_pos ax h9 (A := A) (B := C) (C := B) (fun k => n (by cp ax k))
    simp only [ang] at *; linarith

omit t hS h9 in
/-- **The figure between three lines** bc, or, st: on m's side of bc, and on a's side of or and of st. -/
def Between3 (T : Tarski P) (A B C M O R S V X : P) : Prop :=
  (T.Col B C X ∨ T.OS B C M X) ∧ ¬ T.TS O R A X ∧ ¬ T.TS S V A X

omit t hS in
/-- The rays ab, am, ac belong to this figure. -/
theorem rays_between {A B C M O R1 R2 S T1 T2 X : P} (bA : G.Bet B A C) (hB : B ≠ A) (hC : C ≠ A)
    (n : ¬ G.Col A B M) (bO : G.Bet R1 O R2) (p1 : G.BolyaiPar O R1 A B) (p2 : G.BolyaiPar O R2 A M)
    (bS : G.Bet T1 S T2) (q1 : G.BolyaiPar S T1 A C) (q2 : G.BolyaiPar S T2 A M)
    (h : G.Out A X B ∨ G.Out A X M ∨ G.Out A X C) : Between3 G A B C M O R1 S T1 X := by
  have hBC : B ≠ C := fun e => hB (by rw [← e] at bA; exact ax.h6 _ _ bA)
  have cA : G.Col B C A := by cb ax bA
  have miss : ∀ {Q U U' W W' : P}, G.BolyaiPar Q U A W → G.Col Q U U' → U' ≠ Q → G.Col A W W' → W' ≠ A →
      ¬ G.TS Q U' A W' := by
    rintro Q U U' W W' p c1 h1 c2 h2 ⟨-, -, Z, cZ, bZ⟩
    refine bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 p (Z := Z) ?_ ?_
    · exact c3 ax h1.symm (cll ax _ _) (by cp ax c1) cZ
    · exact c3 ax h2.symm (cll ax _ _) (by cp ax c2) (by cb ax bZ)
  have hR1 := p1.2.1
  have hT1 := q1.2.1
  rcases h with o | o | o
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨Or.inl (c3 ax hB.symm (crr ax _ _) (by cb ax bA) (by cp ax cX)),
      miss p1 (crr ax _ _) hR1 (by cp ax cX) o.1,
      miss q1 (crr ax _ _) hT1 (c3 ax hB.symm (cll ax _ _) (by cb ax bA) (by cp ax cX)) o.1⟩
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    have nM : ¬ G.Col B C M := fun k => n (c3 ax hBC cA (cll ax _ _) k)
    exact ⟨Or.inr (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nM) cA (out_symm o)),
      miss p2 (by cb ax bO) hR1 (by cp ax cX) o.1, miss q2 (by cb ax bS) hT1 (by cp ax cX) o.1⟩
  · have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨Or.inl (c3 ax hC.symm (by cb ax bA) (crr ax _ _) (by cp ax cX)),
      miss p1 (crr ax _ _) hR1 (c3 ax hC.symm (cll ax _ _) (by cb ax bA) (by cp ax cX)) o.1,
      miss q1 (crr ax _ _) hT1 (by cp ax cX) o.1⟩

end Parallels

/-! ### Lines parallel to two others, corresponding points, and the circle -/

section Lines3

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
include ax h9 t hS

/-- **A line parallel to both legs of an angle** ("si or|||am et ro|||ab fuerint"). -/
theorem two_parallel {A B M : P} (n : ¬ G.Col A B M) :
    ∃ O R1 R2, G.Bet R1 O R2 ∧ G.BolyaiPar O R1 A B ∧ G.BolyaiPar O R2 A M := by
  have pi0 := Real.pi_pos
  obtain ⟨hAB, hAM, -⟩ := ncne ax n
  obtain ⟨M', oM, eM⟩ := t.lay hAM (t.pos hAB)
  have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM
  have n' : ¬ G.Col A B M' := fun k => n (c3 ax oM.1.symm (cll ax _ _) (by cp ax k) cM)
  obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 B M'
  have hBM := (ncne ax n').2.2
  have hKB : K ≠ B := fun e => hBM (by have := mK.2; rw [e] at this; exact ax.h3 _ _ _ (by cg ax this))
  have hKM : K ≠ M' := fun e => hBM (by have := mK.2; rw [e] at this; exact ax.h3 _ _ _ this)
  have hKA : K ≠ A := fun e => n' (by rw [e] at mK; cb ax mK.1)
  have nK : ¬ G.Col A K B := fun k => n' (c3 ax hKB (by cp ax k) (crr ax _ _) (by cb ax mK.1))
  have nK' : ¬ G.Col A K M' := fun k => n' (c3 ax hKM (by cp ax k) (by cb ax mK.1) (crr ax _ _))
  -- the bisector
  have eq : ang ax Φ B A K = ang ax Φ M' A K := ang_cong ax Φ (fun k => nK (by cp ax k)) (t.eq eM.symm)
    (cong_refl ax.h1 ax.h2 _ _) (by have := mK.2; cg ax this)
  have sum := ang_split ax h9 Φ n' mK.1 hKB hKM
  rw [ang_comm ax Φ (X := K) (Y := A) (Z := M') nK'] at sum
  have two := Φ.ameas_lt_two ax h9 n'
  have p0 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := K) (fun k => nK (by cp ax k))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ang ax Φ B A K := ⟨_, rfl⟩
  have φ0 : 0 < φ := by rw [hφ]; exact p0
  have φ1 : φ < 1 := by simp only [ang] at *; linarith
  have s0 : 0 < Real.sin (Real.pi / 2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have s1 : Real.sin (Real.pi / 2 * φ) < 1 := by
    have := Real.strictMonoOn_sin (a := Real.pi / 2 * φ) (b := Real.pi / 2) ⟨by linarith [mul_pos (half_pos pi0) φ0], by nlinarith⟩
      ⟨by linarith, le_rfl⟩ (by nlinarith)
    rwa [Real.sin_pi_div_two] at this
  obtain ⟨x, x0, hx⟩ := cosh_surj (K := 1 / Real.sin (Real.pi / 2 * φ)) (by rw [lt_div_iff₀ s0]; linarith)
  obtain ⟨H, oH, eH⟩ := t.lay hKA.symm x0
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have nH : ¬ G.Col H A B := fun k => nK (c3 ax oH.1.symm (cll ax _ _) cH (by cp ax k))
  obtain ⟨R1, pR, oR⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nH
  have nR : ¬ G.Col H A R1 := by obtain ⟨_, -, u⟩ := oR; exact u.1
  obtain ⟨R2, bR, hR⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 R1 H
  have nR2 : ¬ G.Col H A R2 := fun k => nR (c3 ax hR (cll ax _ _) (by cp ax k) (by cb ax bR))
  have hHA := oH.1
  have oB1 : G.OS A H B R1 := os_sameline ax hHA hHA.symm (crr ax _ _) (cll ax _ _) oR
  have tBM : G.TS A H B M' := by
    refine ⟨fun k => nH (by cp ax k), fun k => nK' (c3 ax hHA.symm (cll ax _ _) (by cp ax cH) k), K, by cp ax cH, mK.1⟩
  have tR : G.TS A H R1 R2 := ⟨fun k => nR (by cp ax k), fun k => nR2 (by cp ax k), H, crr ax _ _, bR⟩
  have oM2 : G.OS A H M' R2 := by
    have a := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 tBM oB1
    exact ⟨R1, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 a, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 tR⟩
  have pR2 : G.Per A H R2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pR) (ncne ax nR).2.1.symm (by cb ax bR))
  have a1 : ang ax Φ B A H = φ := by
    rw [hφ]; exact (ang_out ax Φ (fun k => nK (by cp ax k)) (orefl ax hAB.symm) oH).symm
  have a2 : ang ax Φ M' A H = φ := by
    rw [hφ, eq]
    exact (ang_out ax Φ (X := M') (Y := A) (Z := K) (fun k => nK' (by cp ax k)) (orefl ax oM.1) oH).symm
  have val : Real.cosh (l A H / i) * Real.sin (Real.pi / 2 * φ) = 1 := by
    have : l A H / i = x := eH
    rw [this, hx, one_div, inv_mul_cancel₀ s0.ne']
  have c1 := par_of_sin ax h9 Φ t hS (D := A) (M := B) (B := H) (N := R1) (fun k => nR (by cp ax k)) pR oB1
    (by rw [a1]; exact φ1) (by rw [a1]; exact val)
  have c2 := par_of_sin ax h9 Φ t hS (D := A) (M := M') (B := H) (N := R2) (fun k => nR2 (by cp ax k)) pR2 oM2
    (by rw [a2]; exact φ1) (by rw [a2]; exact val)
  exact ⟨H, R1, R2, bR, bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 c1,
    bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
      (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 c2) oM⟩

/-- **Any two points correspond to each other on two parallels**: "construatur db|||≏cn". -/
theorem corr_of_two {C D : P} (h : C ≠ D) : ∃ N B, G.Corr C N D B := by
  have pi0 := Real.pi_pos
  obtain ⟨E, mE⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 C D
  have hEC : E ≠ C := fun e => h (by have := mE.2; rw [e] at this; exact ax.h3 _ _ _ (by cg ax this))
  have hED : E ≠ D := fun e => h (by have := mE.2; rw [e] at this; exact ax.h3 _ _ _ this)
  obtain ⟨W, nW⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hEC
  obtain ⟨X, pX, oX⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nW
  have nX : ¬ G.Col E C X := by obtain ⟨_, -, u⟩ := oX; exact u.1
  have pD : G.Per D E X := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX hEC.symm (by cb ax mE.1)
  have nD : ¬ G.Col E D X := fun k => nX (c3 ax hED (cll ax _ _) (by cb ax mE.1) k)
  obtain ⟨N, hN⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11
    (A := E) (M := X) (B := C) (fun k => nX (by cp ax k))
  obtain ⟨B, hB⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11
    (A := E) (M := X) (B := D) (fun k => nD (by cp ax k))
  have ts : G.TS E X C D := ⟨fun k => nX (by cp ax k), fun k => nD (by cp ax k), E, cll ax _ _, mE.1⟩
  have par := bolyai_7_mid ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hN hB ts
  obtain ⟨l1, s1⟩ := par_pi ax h9 Φ t hS hN pX
  obtain ⟨l2, s2⟩ := par_pi ax h9 Φ t hS hB pD
  have nN := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hN).1
  have nB := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB).1
  have p1 := Φ.ameas_pos ax h9 (A := N) (B := C) (C := E) (fun k => nN (by cp ax k))
  have p2 := Φ.ameas_pos ax h9 (A := B) (B := D) (C := E) (fun k => nB (by cp ax k))
  have el : l C E / i = l D E / i := t.cong (by have := mE.2; cg ax this)
  rw [el] at s1
  have e : ang ax Φ N C E = ang ax Φ B D E := by
    have s := mul_left_cancel₀ (Real.cosh_pos _).ne' (s1.trans s2.symm)
    have := Real.injOn_sin (x₁ := Real.pi / 2 * ang ax Φ N C E) (x₂ := Real.pi / 2 * ang ax Φ B D E)
      ⟨by simp only [ang]; linarith [mul_pos (half_pos pi0) p1], by simp only [ang] at *; nlinarith⟩
      ⟨by simp only [ang]; linarith [mul_pos (half_pos pi0) p2], by simp only [ang] at *; nlinarith⟩ s
    exact mul_left_cancel₀ (half_pos pi0).ne' this
  have o1 : G.Out C D E := ⟨h.symm, hEC, Or.inr mE.1⟩
  have o2 : G.Out D C E := ⟨h, hED, Or.inr (bs ax mE.1)⟩
  have m1 : ¬ G.Col C D N := fun k => nN (c3 ax h (by cb ax mE.1) (cll ax _ _) k)
  have m2 : ¬ G.Col D C B := fun k => nB (c3 ax h.symm (by cb ax mE.1) (cll ax _ _) k)
  refine ⟨N, B, par, (Φ.conga_iff_ameas_eq ax h9 m1 m2).2 ?_⟩
  have a1 := ang_out ax Φ (X := E) (Y := C) (Z := N) (fun k => nN (by cp ax k)) o1 (orefl ax (ncne ax nN).2.2.symm)
  have a2 := ang_out ax Φ (X := E) (Y := D) (Z := B) (fun k => nB (by cp ax k)) o2 (orefl ax (ncne ax nB).2.2.symm)
  have b1 := ang_comm ax Φ (X := E) (Y := C) (Z := N) (fun k => nN (by cp ax k))
  have b2 := ang_comm ax Φ (X := E) (Y := D) (Z := B) (fun k => nB (by cp ax k))
  simp only [ang] at *
  rw [← a1, ← a2, b1, b2, e]

/-- **r = i tang z** and the chord (Fig. 15): cn ≏ db, ca ⊥ db, z = R − acn, r the arc cd of the L-line. -/
theorem arc_tan (hi : 0 < i) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {C N D B A : P} (c : G.Corr C N D B)
    (f : IsFoot G D B A C) {z : ℝ} (hz : z = Real.pi / 2 * (1 - ang ax Φ A C N)) :
    0 < z ∧ z < Real.pi / 2 ∧ σ D C = i * Real.tan z ∧ 2 * Real.sinh (l C D / i / 2) = Real.tan z := by
  have pi0 := Real.pi_pos
  obtain ⟨o, -, -, e1, -, e2⟩ := line_eq ax h9 Φ hi t hS al c f
  -- the angle acn is acute
  obtain ⟨M', p, bM, hM'⟩ := par_from_foot ax h9 c.1 o
  have cM' : G.Col D B M' := by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact c3 ax o.1.symm (cll ax _ _) (by cp ax this) (Or.inl bM)
  have pB : G.Per C A M' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (f.2 M' cM')
  obtain ⟨lt, -⟩ := par_pi ax h9 Φ t hS p pB
  have nN : ¬ G.Col C N A := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p).1 (by cp ax k)
  have p0 : 0 < ang ax Φ N C A := Φ.ameas_pos ax h9 nN
  have cm := ang_comm ax Φ (X := N) (Y := C) (Z := A) nN
  rw [← cm] at hz
  have z0 : 0 < z := by rw [hz]; exact mul_pos (half_pos pi0) (by linarith)
  have z1 : z < Real.pi / 2 := by rw [hz]; nlinarith
  have hu : Real.pi / 2 * ang ax Φ N C A = Real.pi / 2 - z := by rw [hz]; ring
  rw [hu, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at e2
  have cp0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, z1⟩
  have r : σ D C = i * Real.tan z := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', eq_div_iff cp0.ne']; exact e2
  refine ⟨z0, z1, r, ?_⟩
  have k := arc_chord ax h9 Φ t hS al c
  have sy : l D C / i = l C D / i := t.cong (ax.h1 _ _)
  rw [r, sy] at k
  exact mul_left_cancel₀ hi.ne' (by linarith)

end Lines3

namespace LFrame

open Filter Topology

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §43: the figures between parallels, the circle, Fig. 23 and the polygons**, in every plane
of S, for every area that is flat in the small.  Let i be the length of §30 and □ = πi².
1. **§42 for polygons** ("theoremate §42 facile ad quaelibet polygona extenso"): the triangles from one corner of
   a convex polygon of N = n + 3 corners have together the area i² ((N − 2) 2R − the sum of its angles).
2. **bacn = zi²**: let cn ∥ ab and z = 2R − bac − acn (Bolyai's figure has bac = R).  The triangles acx, x on ab,
   fill the figure bacn; their areas stay below zi², and tend to it when x runs away.
3. **bdcn : bacn = tang z : z** (Fig. 15): let cn ≏ db, ca ⊥ db and z = R − acn.  The arc cd of the L-line is
   r = i tang z, so bdcn = ri = i² tang z is the limit of the strips of §32, V; and bacn = zi² by 2.
4. **The area between three lines, each parallel to the two others, is □**: b, a, c on a line, am any ray from a,
   or parallel to ab and am, st parallel to ac and am.  Such lines exist; □ is the least number that no triangle of
   the figure exceeds; and the triangles with the corners x, y, z far out on ab, am, ac tend to it.
5. **⊙s = tang² z · □ = ⊙r in F**, for every circle: if s = cd is its radius, there are cn ≏ db, and with z as in 3
   the area of the circle is tang² z · πi² = πr².
6. **Fig. 23**: with ruler and compass, from any two points, a regular quadrilateral, all sides equal and all
   angles ½R, whose area is □. -/
theorem bolyai_43_figures (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {l σ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) (_ : σ = fun X Y => L.arcLen ax hup hn X.1 Y.1)
      {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ},
      IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ l →
      -- 1. polygons
      (∀ {p : ℕ → {X : P // G.Cong X P0 X Q0}} (n : ℕ), IsConvex (G.planeG P0 Q0) (n + 3) p →
        ∑ k ∈ Finset.range (n + 1), μ (p 0) (p (k + 1)) (p (k + 2)) = i ^ 2 * (Real.pi / 2 * (2 * (n + 1) -
          (ang axT Φ (p (n + 2)) (p 0) (p 1) + ∑ k ∈ Finset.range (n + 1), ang axT Φ (p k) (p (k + 1)) (p (k + 2)) +
            ang axT Φ (p (n + 1)) (p (n + 2)) (p 0))))) ∧
      -- 2. bacn
      (∀ {A B C N : {X : P // G.Cong X P0 X Q0}} {z : ℝ}, (G.planeG P0 Q0).BolyaiPar C N A B →
        z = Real.pi / 2 * (2 - ang axT Φ C A B - ang axT Φ A C N) →
        (∀ X, Inside (G.planeG P0 Q0) A B C N X → ∃ Y, (G.planeG P0 Q0).OnRay A B Y ∧ (G.planeG P0 Q0).Bet C X Y) ∧
        (∀ X, (G.planeG P0 Q0).Out A X B → μ A C X < z * i ^ 2) ∧
        ∀ ε, 0 < ε → ∃ K, ∀ X, (G.planeG P0 Q0).Out A X B → K < l A X → z * i ^ 2 - ε < μ A C X) ∧
      -- 3. bdcn
      (∀ {A B C D N : {X : P // G.Cong X P0 X Q0}} {z : ℝ}, (G.planeG P0 Q0).Corr C N D B →
        IsFoot (G.planeG P0 Q0) D B A C → z = Real.pi / 2 * (1 - ang axT Φ A C N) →
        0 < z ∧ z < Real.pi / 2 ∧ σ D C = i * Real.tan z ∧
        (∀ {x : ℝ}, 0 < x → ∀ u, StripArea (G.planeG P0 Q0) μ l σ (σ D C) x u ↔
          u = i ^ 2 * Real.tan z * (1 - Real.exp (-(x / i)))) ∧
        Tendsto (fun x => i ^ 2 * Real.tan z * (1 - Real.exp (-(x / i)))) atTop (𝓝 (i ^ 2 * Real.tan z))) ∧
      -- 4. three parallels
      (∀ {A B C M : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Bet B A C → B ≠ A → C ≠ A →
        ¬ (G.planeG P0 Q0).Col A B M →
        (∃ O R1 R2, (G.planeG P0 Q0).Bet R1 O R2 ∧ (G.planeG P0 Q0).BolyaiPar O R1 A B ∧
          (G.planeG P0 Q0).BolyaiPar O R2 A M) ∧
        (∃ S T1 T2, (G.planeG P0 Q0).Bet T1 S T2 ∧ (G.planeG P0 Q0).BolyaiPar S T1 A C ∧
          (G.planeG P0 Q0).BolyaiPar S T2 A M) ∧
        (∀ ε, 0 < ε → ∃ K, ∀ X Y Z, (G.planeG P0 Q0).Out A X B → (G.planeG P0 Q0).Out A Y M →
          (G.planeG P0 Q0).Out A Z C → K < l A X → K < l A Y → K < l A Z →
            Real.pi * i ^ 2 - ε < μ Y X Z ∧ μ Y X Z < Real.pi * i ^ 2) ∧
        ∀ {O R1 R2 S T1 T2}, (G.planeG P0 Q0).Bet R1 O R2 → (G.planeG P0 Q0).BolyaiPar O R1 A B →
          (G.planeG P0 Q0).BolyaiPar O R2 A M → (G.planeG P0 Q0).Bet T1 S T2 →
          (G.planeG P0 Q0).BolyaiPar S T1 A C → (G.planeG P0 Q0).BolyaiPar S T2 A M →
          IsLUB {a | ∃ x y z, Between3 (G.planeG P0 Q0) A B C M O R1 S T1 x ∧
            Between3 (G.planeG P0 Q0) A B C M O R1 S T1 y ∧ Between3 (G.planeG P0 Q0) A B C M O R1 S T1 z ∧
              a = μ x y z} (Real.pi * i ^ 2)) ∧
      -- 5. the circle
      (∀ {C D : {X : P // G.Cong X P0 X Q0}}, C ≠ D → (∃ N B, (G.planeG P0 Q0).Corr C N D B) ∧
        ∀ {N B A} {z : ℝ}, (G.planeG P0 Q0).Corr C N D B → IsFoot (G.planeG P0 Q0) D B A C →
          z = Real.pi / 2 * (1 - ang axT Φ A C N) →
          Real.tan z ^ 2 * (Real.pi * i ^ 2) = Real.pi * σ D C ^ 2 ∧
          ∀ c, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ l (l C D) c ↔ c = Real.tan z ^ 2 * (Real.pi * i ^ 2)) ∧
      -- 6. the quadrilateral
      ∀ {o e : {X : P // G.Cong X P0 X Q0}}, o ≠ e → ∃ a b c d m,
        (RC (G.planeG P0 Q0) {o, e} a ∧ RC (G.planeG P0 Q0) {o, e} b ∧ RC (G.planeG P0 Q0) {o, e} c ∧
          RC (G.planeG P0 Q0) {o, e} d) ∧
        ((G.planeG P0 Q0).Midpoint m a c ∧ (G.planeG P0 Q0).Midpoint m b d) ∧
        (¬ (G.planeG P0 Q0).Col a b c ∧ ¬ (G.planeG P0 Q0).Col a c d) ∧
        ((G.planeG P0 Q0).Cong a b b c ∧ (G.planeG P0 Q0).Cong a b c d ∧ (G.planeG P0 Q0).Cong a b d a) ∧
        (ang axT Φ d a b = 1 / 2 ∧ ang axT Φ a b c = 1 / 2 ∧ ang axT Φ b c d = 1 / 2 ∧ ang axT Φ c d a = 1 / 2) ∧
        μ a b c + μ a c d = Real.pi * i ^ 2 := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {l σ} hl hσ {μ} m hf => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  subst hl hσ
  have hμ := area_unit axT h9 Φ hi t hT m hf
  have k0 : 0 < i ^ 2 * (Real.pi / 2) := by positivity
  have h10 : ∀ {A M B N C Q : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      (G.planeG P0 Q0).Corr C Q A M → ¬ (G.planeG P0 Q0).Col B N C →
      (G.planeG P0 Q0).Corr B N C Q := fun h h' k => plane_corr ax hup hn hPQ h h' k
  refine ⟨fun {p} n h => ?_, fun {A B C N z} h hz => ⟨fun X hX => fills axT h hX, fun X oX => ?_, fun ε hε => ?_⟩,
    fun {A B C D N z} c f hz => ?_, fun {A B C M} bA hB hC n => ?_, fun {C D} h => ⟨corr_of_two axT h9 Φ t hT h, ?_⟩,
    fun {o e} hoe => ?_⟩
  · rw [← polygon_defect axT h9 Φ n h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hμ _ _ _
  · have := mul_lt_mul_of_pos_left ((open_defect axT h9 Φ t hT h).1 X oX) k0
    rw [hμ, hz]; linarith
  · obtain ⟨K, hK⟩ := (open_defect axT h9 Φ t hT h).2 (ε / (i ^ 2 * (Real.pi / 2))) (div_pos hε k0)
    refine ⟨K * i, fun X oX kX => ?_⟩
    have := mul_lt_mul_of_pos_left (hK X oX (by rw [lt_div_iff₀ hi]; exact kX)) k0
    rw [mul_sub, mul_div_cancel₀ _ k0.ne'] at this
    rw [hμ, hz]; linarith
  · obtain ⟨z0, z1, r, -⟩ := arc_tan axT h9 Φ t hT hi al c f hz
    have r0 : 0 < i * Real.tan z := mul_pos hi (Real.tan_pos_of_pos_of_lt_pi_div_two z0 z1)
    refine ⟨z0, z1, r, fun {x} hx u => ?_, ?_⟩
    · beta_reduce
      rw [r, strip_area axT h9 Φ t hμ hi hT al r0 hx u, show i * Real.tan z * i = i ^ 2 * Real.tan z by ring]
    · have := strip_limit (r := i * Real.tan z) hi
      rwa [show i * Real.tan z * i = i ^ 2 * Real.tan z by ring] at this
  · have n' : ¬ (G.planeG P0 Q0).Col A C M := fun k => n (c3 axT hC.symm (cll axT _ _) (by cb axT bA) k)
    have up : ∀ x y z, μ x y z < Real.pi * i ^ 2 := fun x y z => by
      have := mul_lt_mul_of_pos_left (defect_lt_two axT Φ (A := x) (B := y) (C := z) h9) k0
      rw [hμ]; linarith
    have far : ∀ ε, 0 < ε → ∃ K, ∀ X Y Z, (G.planeG P0 Q0).Out A X B → (G.planeG P0 Q0).Out A Y M →
        (G.planeG P0 Q0).Out A Z C → K < (L.amFrame ax).len ax A.1 X.1 → K < (L.amFrame ax).len ax A.1 Y.1 →
          K < (L.amFrame ax).len ax A.1 Z.1 → Real.pi * i ^ 2 - ε < μ Y X Z ∧ μ Y X Z < Real.pi * i ^ 2 := by
      intro ε hε
      obtain ⟨K, hK⟩ := three_ends axT h9 Φ t hT bA hC n (div_pos hε k0)
      refine ⟨K * i, fun X Y Z oX oY oZ kX kY kZ => ⟨?_, up _ _ _⟩⟩
      have := mul_lt_mul_of_pos_left (hK X Y Z oX oY oZ (by rw [lt_div_iff₀ hi]; exact kX)
        (by rw [lt_div_iff₀ hi]; exact kY) (by rw [lt_div_iff₀ hi]; exact kZ)) k0
      rw [mul_sub, mul_div_cancel₀ _ k0.ne'] at this
      rw [hμ]; linarith
    refine ⟨two_parallel axT h9 Φ t hT n, two_parallel axT h9 Φ t hT n', far,
      fun {O R1 R2 S T1 T2} b1 p1 p2 b2 q1 q2 => ⟨?_, fun u hu => ?_⟩⟩
    · rintro a ⟨x, y, z, -, -, -, rfl⟩
      exact (up x y z).le
    · by_contra k
      have k := not_le.1 k
      obtain ⟨K, hK⟩ := far _ (sub_pos.2 k)
      have q : 0 < max K 1 / i := div_pos (lt_max_of_lt_right one_pos) hi
      have go : ∀ {W}, A ≠ W → ∃ X, (G.planeG P0 Q0).Out A X W ∧ K < (L.amFrame ax).len ax A.1 X.1 := by
        intro W hW
        obtain ⟨X, oX, eX⟩ := t.lay hW (show 0 < (max K 1 + 1) / i by
          exact div_pos (by linarith [le_max_right K 1]) hi)
        have eX : (L.amFrame ax).len ax A.1 X.1 = max K 1 + 1 := (div_left_inj₀ hi.ne').1 eX
        exact ⟨X, oX, by rw [eX]; linarith [le_max_left K 1]⟩
      obtain ⟨X, oX, kX⟩ := go hB.symm
      obtain ⟨Y, oY, kY⟩ := go (ncne axT n).2.1
      obtain ⟨Z, oZ, kZ⟩ := go hC.symm
      have w := fun {V} => rays_between axT h9 bA hB hC n b1 p1 p2 b2 q1 q2 (X := V)
      have := hu ⟨Y, X, Z, w (Or.inr (Or.inl oY)), w (Or.inl oX), w (Or.inr (Or.inr oZ)), rfl⟩
      linarith [(hK X Y Z oX oY oZ kX kY kZ).1]
  · intro N B A z c f hz
    obtain ⟨-, -, r, s⟩ := arc_tan axT h9 Φ t hT hi al c f hz
    refine ⟨by beta_reduce; rw [r]; ring, fun c => ?_⟩
    rw [disc_area axT h9 Φ hi t hμ hT ((L.amFrame ax).len_pos ax fun e => h (Subtype.ext e)) c, ← s]
    have a := Real.cosh_two_mul ((L.amFrame ax).len ax C.1 D.1 / i / 2)
    have b := Real.cosh_sq ((L.amFrame ax).len ax C.1 D.1 / i / 2)
    rw [show 2 * ((L.amFrame ax).len ax C.1 D.1 / i / 2) = (L.amFrame ax).len ax C.1 D.1 / i by ring, Real.cosh_eq, b] at a
    rw [show Real.pi * i ^ 2 * (Real.exp ((L.amFrame ax).len ax C.1 D.1 / i) - 2 +
      Real.exp (-((L.amFrame ax).len ax C.1 D.1 / i))) = (2 * Real.sinh ((L.amFrame ax).len ax C.1 D.1 / i / 2)) ^ 2 *
        (Real.pi * i ^ 2) by linear_combination 2 * (Real.pi * i ^ 2) * a]
  · have ro : RC (G.planeG P0 Q0) {o, e} o := .given (by simp)
    have re : RC (G.planeG P0 Q0) {o, e} e := .given (by simp)
    obtain ⟨a, b, c, ra, rb, rc, n, p, aA, aB⟩ := rc_triangle axT h9 Φ t hT h10 ro re hoe
    obtain ⟨b', d, d', ⟨r1, r2, r3⟩, ⟨m1, m2⟩, ⟨n1, n2⟩, s, w, q⟩ := quadrilateral axT h9 Φ t ra rb rc n p aA aB
    refine ⟨b, b', d, d', a, ⟨rb, r1, r2, r3⟩, ⟨m1, m2⟩, ⟨n1, n2⟩, s, w, ?_⟩
    rw [hμ, hμ]; linear_combination i ^ 2 * (Real.pi / 2) * q

end LFrame

end Tarski
end Bolyai.Absolute
