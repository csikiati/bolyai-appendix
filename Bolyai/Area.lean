import Bolyai.Measure

/-!
# Area from its properties (Bolyai §32, §39–§43)

Bolyai never defines area; he uses that congruent figures are equal and that a whole is the sum of
its parts.  Here an **area** is any function on the triangles of a plane with these properties
(`IsArea`).  In S the angle defect is one (`defect_isArea`).

**Status.**  Complete through §42.
* `right_lt`, `defect_pos`: in S every triangle has angle sum < 2R (from §14, without lengths).
* `defect_isArea`: the defect 2R − s is an area.
* `mshear`, `mslab`, `slide` (§39–§40): a triangle keeps its area when its vertex moves so that the
  midline stays on its line; that area is the one of the quadrilateral under the base.
* `equal_area` (converse of §41): triangles of equal defect have equal areas, for every area.
* `bolyai_42`: every area is k · defect.
* `bolyai_42_iff` (§41 and its converse): equal areas ⇔ equal defects; the areas of all triangles
  have a common bound.

The plane geometry is Tarski's A1–A9 with Dedekind's axiom A11; S is `SPar`.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-- **An area** (§39: "aequalitas … uti apud Euclidem"): a function on the triangles of the plane
that is positive, the same for congruent triangles, does not depend on the order of the vertices,
and is additive when a segment from a vertex cuts the triangle in two.  (Three points of a line
bound no triangle; there its value is put to 0.) -/
structure IsArea (T : Tarski P) (μ : P → P → P → ℝ) : Prop where
  zero : ∀ {A B C : P}, T.Col A B C → μ A B C = 0
  pos : ∀ {A B C : P}, ¬ T.Col A B C → 0 < μ A B C
  congr : ∀ {A B C A' B' C' : P}, ¬ T.Col A B C → T.Cong A B A' B' → T.Cong A C A' C' →
    T.Cong B C B' C' → μ A B C = μ A' B' C'
  rot : ∀ {A B C : P}, ¬ T.Col A B C → μ A B C = μ B C A
  swap : ∀ {A B C : P}, ¬ T.Col A B C → μ A B C = μ B A C
  add : ∀ {A B C D : P}, ¬ T.Col A B C → T.Bet B D C → D ≠ B → D ≠ C →
    μ A B C = μ A B D + μ A D C

section Area

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax

/-- The six orders of a collinear triple. -/
theorem col6 {A B C : P} (k : G.Col A B C) :
    G.Col B C A ∧ G.Col C A B ∧ G.Col B A C ∧ G.Col A C B ∧ G.Col C B A :=
  have s := col_swap ax.h3 ax.h4 ax.h6 ax.h7 k
  ⟨col_rot k, col_rot (col_rot k), s, col_rot s, col_rot (col_rot s)⟩

/-- `cp ax k` closes a collinearity goal that is `k` in another order. -/
macro "cp" ax:term:max k:term:max : tactic =>
  `(tactic| first
    | exact $k | exact (col6 $ax $k).1 | exact (col6 $ax $k).2.1 | exact (col6 $ax $k).2.2.1
    | exact (col6 $ax $k).2.2.2.1 | exact (col6 $ax $k).2.2.2.2)

/-- `cb ax b` closes a collinearity goal that follows from the betweenness `b`. -/
macro "cb" ax:term:max b:term:max : tactic => `(tactic| cp $ax (Or.inl $b))

theorem betr (X Y : P) : G.Bet X Y Y := bet_trivial ax.h3 ax.h4 X Y

theorem betl (X Y : P) : G.Bet X X Y := bet_symm ax.h3 ax.h4 ax.h6 ax.h7 (betr ax Y X)

theorem bs {X Y Z : P} (h : G.Bet X Y Z) : G.Bet Z Y X := bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h

/-- The eight ways to write one equality of segments. -/
theorem cg8 {A B C D : P} (h : G.Cong A B C D) :
    G.Cong B A C D ∧ G.Cong A B D C ∧ G.Cong B A D C ∧ G.Cong C D A B ∧ G.Cong D C A B ∧
      G.Cong C D B A ∧ G.Cong D C B A :=
  have t : ∀ {X Y Z W U V : P}, G.Cong X Y Z W → G.Cong Z W U V → G.Cong X Y U V :=
    fun a b => cong_trans ax.h1 ax.h2 a b
  have s : G.Cong C D A B := cong_symm ax.h1 ax.h2 h
  ⟨t (ax.h1 _ _) h, t h (ax.h1 _ _), t (ax.h1 _ _) (t h (ax.h1 _ _)), s, t (ax.h1 _ _) s,
    t s (ax.h1 _ _), t (ax.h1 _ _) (t s (ax.h1 _ _))⟩

/-- `cg ax e` closes an equality of segments that is `e` written in another way. -/
macro "cg" ax:term:max e:term:max : tactic =>
  `(tactic| first
    | exact $e | exact (cg8 $ax $e).1 | exact (cg8 $ax $e).2.1 | exact (cg8 $ax $e).2.2.1
    | exact (cg8 $ax $e).2.2.2.1 | exact (cg8 $ax $e).2.2.2.2.1 | exact (cg8 $ax $e).2.2.2.2.2.1
    | exact (cg8 $ax $e).2.2.2.2.2.2)

theorem ctr {X Y Z W U V : P} (a : G.Cong X Y Z W) (b : G.Cong Z W U V) : G.Cong X Y U V :=
  cong_trans ax.h1 ax.h2 a b

/-- Three points on the line xy are collinear. -/
theorem c3 {X Y A B C : P} (h : X ≠ Y) (a : G.Col X Y A) (b : G.Col X Y B) (c : G.Col X Y C) :
    G.Col A B C := col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h a b c

theorem cll (X Y : P) : G.Col X Y X := Or.inr (Or.inl (betr ax Y X))

theorem crr (X Y : P) : G.Col X Y Y := Or.inl (betr ax X Y)

theorem caa (X Y : P) : G.Col X X Y := Or.inl (betl ax X Y)

/-- The vertices of a proper triangle are distinct. -/
theorem ncne {A B C : P} (n : ¬ G.Col A B C) : A ≠ B ∧ A ≠ C ∧ B ≠ C :=
  ⟨fun e => n (by rw [e]; exact caa ax _ _), fun e => n (by rw [e]; exact cll ax _ _),
    fun e => n (by rw [e]; exact crr ax _ _)⟩

theorem orefl {R A : P} (h : A ≠ R) : G.Out R A A := out_refl ax.h3 ax.h4 h

theorem obet {R A B : P} (b : G.Bet R A B) (h : A ≠ R) : G.Out R A B :=
  ⟨h, fun e => h (by rw [e] at b; exact (ax.h6 _ _ b).symm), Or.inl b⟩

/-! ### Angles of a triangle, measured (right angle = 1) -/

/-- The angle xyz in right angles. -/
noncomputable abbrev ang (X Y Z : P) : ℝ := Φ.ameas ax X Y Z

theorem ang_comm {X Y Z : P} (n : ¬ G.Col Y X Z) : ang ax Φ X Y Z = ang ax Φ Z Y X := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  exact Φ.ameas_conga ax n (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    (fun e => n (by rw [e]; exact Or.inr (Or.inr (bt _ _))))
    (fun e => n (by rw [e]; exact Or.inr (Or.inl (bt _ _)))))

theorem ang_out {X Y Z X' Z' : P} (n : ¬ G.Col Y X Z) (oX : G.Out Y X' X) (oZ : G.Out Y Z' Z) :
    ang ax Φ X Y Z = ang ax Φ X' Y Z' :=
  Φ.ameas_conga ax n (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oX.2.1 oZ.2.1) (out_refl ax.h3 ax.h4 oX.2.1)
    (out_refl ax.h3 ax.h4 oZ.2.1) oX oZ)

include h9 in
theorem ang_right {X Y Z : P} (p : G.Per X Y Z) (hX : X ≠ Y) (hZ : Z ≠ Y) : ang ax Φ X Y Z = 1 := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have n : ¬ G.Col Y X Z := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)).elim hX hZ
  have hA : Φ.A0 ≠ Φ.O := fun e => Φ.nE (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hE : Φ.E0 ≠ Φ.O := fun e => Φ.nE (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  rw [ang, Φ.ameas_conga ax n (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hX hZ hA hE p Φ.per)]
  exact Φ.ameas_right ax h9

/-- The angle of a congruent triangle. -/
theorem ang_cong {X Y Z X' Y' Z' : P} (n : ¬ G.Col Y X Z) (e1 : G.Cong Y X Y' X')
    (e2 : G.Cong Y Z Y' Z') (e3 : G.Cong X Z X' Z') : ang ax Φ X Y Z = ang ax Φ X' Y' Z' := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have hX : X ≠ Y := fun e => n (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hZ : Z ≠ Y := fun e => n (by rw [e]; exact Or.inr (Or.inl (bt _ _)))
  have hX' : X' ≠ Y' := fun e => hX (by rw [e] at e1; exact (ax.h3 _ _ _ e1).symm)
  have hZ' : Z' ≠ Y' := fun e => hZ (by rw [e] at e2; exact (ax.h3 _ _ _ e2).symm)
  exact Φ.ameas_conga ax n (l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hX) (out_refl ax.h3 ax.h4 hZ)
    (out_refl ax.h3 ax.h4 hX') (out_refl ax.h3 ax.h4 hZ') e1 e2 e3)

include h9 in
/-- A point d of the side bc splits the angle at a. -/
theorem ang_split {A B C D : P} (n : ¬ G.Col A B C) (bD : G.Bet B D C) (hDB : D ≠ B) (hDC : D ≠ C) :
    ang ax Φ B A C = ang ax Φ B A D + ang ax Φ D A C := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have c1 : ∀ X Y : P, G.Col X Y Y := fun X Y => Or.inl (bt _ _)
  have hBA : B ≠ A := fun e => n (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hCA : C ≠ A := fun e => n (by rw [e]; exact c0 _ _)
  have cD : G.Col B D C := Or.inl bD
  have hDA : D ≠ A := fun e => n (by rw [e] at bD; exact Or.inr (Or.inr (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bD)))
  have n1 : ¬ G.Col A B D := fun k => n (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hDB) (col_rot k) (c0 _ _) cD)
  have n2 : ¬ G.Col A D C := fun k => n
    (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hDC (col_rot k) (Or.inr (Or.inr bD)) (c1 _ _))
  exact Φ.ameas_add ax h9 n n1 n2 ⟨hBA, hCA, hDA, D, bD, Or.inr (out_refl ax.h3 ax.h4 hDA)⟩

/-- The defect of the triangle abc, for proper triangles: 2R less the angle sum. -/
noncomputable def defect0 (A B C : P) : ℝ := 2 - ang ax Φ B A C - ang ax Φ A B C - ang ax Φ A C B

open Classical in
/-- **The defect** of the triangle abc: what its angle sum lacks to 2R (§42), in right angles; 0 for
three points of a line. -/
noncomputable def defect (A B C : P) : ℝ := if G.Col A B C then 0 else defect0 ax Φ A B C

theorem defect_nc {A B C : P} (n : ¬ G.Col A B C) :
    defect ax Φ A B C = 2 - ang ax Φ B A C - ang ax Φ A B C - ang ax Φ A C B := by
  unfold defect
  rw [ite_eq_right n, defect0]

include h9 in
/-- **The defect is additive** (§42: "u = m(2R − s)"): the two angles at d make 2R. -/
theorem defect_add {A B C D : P} (n : ¬ G.Col A B C) (bD : G.Bet B D C) (hDB : D ≠ B) (hDC : D ≠ C) :
    defect ax Φ A B C = defect ax Φ A B D + defect ax Φ A D C := by
  have bt : ∀ X Y : P, G.Bet X Y Y := fun X Y => bet_trivial ax.h3 ax.h4 X Y
  have c0 : ∀ X Y : P, G.Col X Y X := fun X Y => Or.inr (Or.inl (bt _ _))
  have hBC : B ≠ C := fun e => hDB (by rw [← e] at bD; exact (ax.h6 _ _ bD).symm)
  have hAB : A ≠ B := fun e => n (by rw [e]; exact Or.inr (Or.inr (bt _ _)))
  have hAC : A ≠ C := fun e => n (by rw [e]; exact c0 _ _)
  have cD : G.Col B D C := Or.inl bD
  have n1 : ¬ G.Col A B D := fun k => n (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hDB) (col_rot k) (c0 _ _) cD)
  have s := ang_split ax h9 Φ n bD hDB hDC
  have b := ang_out ax Φ (fun k => n (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k) : ¬ G.Col B A C)
    (out_refl ax.h3 ax.h4 hAB) (⟨hDB, Ne.symm hBC, Or.inl bD⟩ : G.Out B D C)
  have c := ang_out ax Φ (fun k => n (col_rot k) : ¬ G.Col C A B)
    (out_refl ax.h3 ax.h4 hAC) (⟨hDC, hBC, Or.inl (bet_symm ax.h3 ax.h4 ax.h6 ax.h7 bD)⟩ : G.Out C D B)
  have d := Φ.ameas_supp ax h9 (A := B) (B := D) (C := A) (D := C)
    (fun k => n1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k)) : ¬ G.Col D B A) bD (Ne.symm hDC)
  have e := ang_comm ax Φ (fun k => n1 (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k)) : ¬ G.Col D B A)
  have n2 : ¬ G.Col A D C := fun k => n (c3 ax hDC (by cp ax k) (by cb ax bD) (crr ax _ _))
  rw [defect_nc ax Φ n, defect_nc ax Φ n1, defect_nc ax Φ n2]
  simp only [ang] at s b c d e ⊢
  linarith

/-- Swapping the sides of an acute angle. -/
theorem acute_flip {A B C : P} (h : G.Acute A B C) (hA : A ≠ B) (hC : C ≠ B) : G.Acute C B A := by
  obtain ⟨X, Y, Z, p, hX, hZ, l⟩ := h
  exact ⟨X, Y, Z, p, hX, hZ, lta_conga_left ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_pseudo_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hC hA) l⟩

include h9 in
/-- Legendre: the two acute angles of a right triangle make at most R. -/
theorem right_le {A H O : P} (p : G.Per A H O) (hA : A ≠ H) (hO : O ≠ H) :
    ang ax Φ H A O + ang ax Φ A O H ≤ 1 := by
  have n : ¬ G.Col A H O := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k).elim hA hO
  have hAO : A ≠ O := (ncne ax n).2.1
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have aA : G.Acute O A H := ⟨O, H, A, p', hO, hA, per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p' hO hA⟩
  have aO : G.Acute A O H := ⟨A, H, O, p, hA, hO, per_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p hA hO⟩
  obtain ⟨H', bH', hH'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 O H
  obtain ⟨G0, H1, I, ⟨J, iJ, c1, c2⟩, le, n0⟩ := tri_le_acute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (Pt := H) (Q := A) (R := O)
    (fun k => n (by cp ax k)) (acute_flip ax aA (Ne.symm hAO) (Ne.symm hA))
    (acute_flip ax aO hAO (Ne.symm hO)) bH' (Ne.symm hH')
  have pA' : G.Per A H H' := by
    exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p' hO (Or.inr (Or.inr (bs ax bH'))))
  have r1 : ang ax Φ A H H' = 1 := ang_right ax h9 Φ pA' hA (Ne.symm hH')
  have nJ : ¬ G.Col A H J := ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c2 n0
  have nOJ : ¬ G.Col A O J := ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c1 (fun h => n (by cp ax h))
  have s := Φ.ameas_add ax h9 nJ (fun k => n k) nOJ iJ
  have e1 := Φ.ameas_conga ax nOJ c1
  have e2 := Φ.ameas_conga ax nJ c2
  have nAH' : ¬ G.Col H A H' := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA' (by cp ax k)).elim hA (Ne.symm hH')
  have l := Φ.ameas_mono ax n0 nAH' le
  simp only [ang] at r1 ⊢
  linarith [s, e1, e2, l]

/-! ### In S every triangle has a positive defect -/

/-- The image of a segment under a half-turn is an equal segment. -/
theorem half_cong {M A A' B B' : P} (a : G.Midpoint M A A') (b : G.Midpoint M B B') :
    G.Cong A B A' B' := l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 a b

include h9 in
/-- In S two parallels make angles of sum less than 2R with any cutting line. -/
theorem par_sum_lt (hS : G.SPar) {A B M N : P} (h : G.BolyaiPar B N A M) :
    ang ax Φ B A M + ang ax Φ A B N < 2 := by
  obtain ⟨A0, B0, M0, N0, h0, l0⟩ := hS
  obtain ⟨X, bX, hX, l⟩ := bolyai_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 h0 l0 h
  obtain ⟨nN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  have nM : ¬ G.Col A B M := by obtain ⟨_, -, t⟩ := os; exact t.1
  have nX : ¬ G.Col B X N := fun k => nN (c3 ax hX (by cb ax bX) (crr ax _ _) (by cp ax k))
  have s := Φ.ameas_supp ax h9 (A := A) (B := B) (C := N) (D := X) (fun k => nN (by cp ax k)) bX hX
  have lt := Φ.ameas_lt ax h9 nM nX l
  have e := ang_comm ax Φ nX
  simp only [ang] at e ⊢
  linarith [lt]

include h9 in
/-- Of two rays on one side of a line, the one with the smaller angle lies in the other's angle. -/
theorem ang_between {O H N R : P} (nN : ¬ G.Col O H N) (nR : ¬ G.Col O H R) (os : G.OS O H N R)
    (lt : ang ax Φ H O N < ang ax Φ H O R) :
    ang ax Φ H O R = ang ax Φ H O N + ang ax Φ N O R ∧ ¬ G.Col O N R ∧ G.InAngle N H O R := by
  have hHO : H ≠ O := (ncne ax nN).1.symm
  have hNO : N ≠ O := (ncne ax nN).2.1.symm
  have hRO : R ≠ O := (ncne ax nR).2.1.symm
  have nNR : ¬ G.Col O N R := fun k => by
    have no : ¬ G.Out O N R := fun o => by
      have := ang_out ax Φ (X := H) (Y := O) (Z := N) nN (orefl ax hHO) (out_symm o)
      linarith
    have b : G.Bet N O R := by
      rcases k with b | b | b
      · exact absurd ⟨hNO, hRO, Or.inl b⟩ no
      · exact absurd ⟨hNO, hRO, Or.inr (bs ax b)⟩ no
      · exact bs ax b
    exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨fun k => nN k, fun k => nR k, O, cll ax _ _, b⟩ os
  rcases os_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nN nR os with o | i | i
  · exact absurd (by have := o.2.2; rcases this with b | b; exacts [Or.inl b, Or.inr (Or.inl (bs ax b))]) nNR
  · exact ⟨Φ.ameas_add ax h9 nR nN nNR i, nNR, i⟩
  · have := Φ.ameas_add ax h9 nN nR (fun k => nNR (by cp ax k)) i
    have p1 := Φ.ameas_nonneg ax R O N
    simp only [ang] at lt
    linarith [p1]

include h9 in
/-- **In S the acute angles of a right triangle make less than R.**  If they made R, turn the
triangle aho about the midpoint x of ao: h goes to r, and aroh has four right angles.  The
parallels on and rn' to the line ha make equal angles with the equal perpendiculars oh and ra, so
their angles with or make exactly 2R; they are parallel to each other (§7), against §14. -/
theorem right_lt (hS : G.SPar) {A H O : P} (p : G.Per A H O) (hA : A ≠ H) (hO : O ≠ H) :
    ang ax Φ H A O + ang ax Φ A O H < 1 := by
  refine lt_of_le_of_ne (right_le ax h9 Φ p hA hO) (fun e => ?_)
  have n : ¬ G.Col A H O := fun k => (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k).elim hA hO
  have hAO : A ≠ O := (ncne ax n).2.1
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  obtain ⟨X, mX⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A O
  have hXA : X ≠ A := fun k => hAO (by rw [k] at mX; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mX.2))
  have hXO : X ≠ O := fun k => hAO (by rw [k] at mX; exact ax.h3 _ _ _ mX.2)
  have hXH : X ≠ H := fun k => n (by rw [k] at mX; exact Or.inl mX.1)
  obtain ⟨R, bR, eR⟩ := ax.h4 H X X H
  have mR : G.Midpoint X H R := ⟨bR, by cg ax eR⟩
  have hXR : X ≠ R := fun k => hXH (by rw [← k] at eR; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eR)))
  have hHR : H ≠ R := fun k => hXH (by rw [← k] at bR; exact (ax.h6 _ _ bR).symm)
  have nHXA : ¬ G.Col H X A := fun k => n (c3 ax hXA.symm (cll ax _ _) (by cp ax k) (by cb ax mX.1))
  have nHXO : ¬ G.Col H X O := fun k => n (c3 ax hXO (by cb ax mX.1) (by cp ax k) (crr ax _ _))
  have cR : G.Col H X R := Or.inl bR
  have nAHR : ¬ G.Col A H R := fun k => nHXA (c3 ax hHR (cll ax _ _) (by cp ax cR) (by cp ax k))
  have nOHR : ¬ G.Col O H R := fun k => nHXO (c3 ax hHR (cll ax _ _) (by cp ax cR) (by cp ax k))
  have hAR : A ≠ R := (ncne ax nAHR).2.1
  have hOR : O ≠ R := (ncne ax nOHR).2.1
  -- the copy: ar ≡ oh, or ≡ ah
  have e1 : G.Cong A R O H := by
    exact half_cong ax mX ⟨bs ax mR.1, by cg ax (mR.2)⟩
  have e2 : G.Cong A H O R := by exact half_cong ax mX mR
  -- the four right angles, measured
  have a1 := ang_split ax h9 Φ nAHR bR hXH hXR
  have a2 := ang_split ax h9 Φ nOHR bR hXH hXR
  have nAOR : ¬ G.Col A O R := fun k => nHXA (c3 ax hXR (by cp ax cR)
    (cll ax _ _) (c3 ax hAO (by cb ax mX.1) (by cp ax k) (cll ax _ _)))
  have v1 := ang_out ax Φ (X := H) (Y := A) (Z := X) (X' := H) (Z' := O) (fun k => nHXA (by cp ax k))
    (orefl ax (Ne.symm hA)) (out_symm (obet ax mX.1 hXA))
  have v2 := ang_out ax Φ (X := X) (Y := A) (Z := R) (X' := O) (Z' := R)
    (fun k => nAOR (c3 ax hXA.symm (cll ax _ _) (by cb ax mX.1) k))
    (out_symm (obet ax mX.1 hXA)) (orefl ax (Ne.symm hAR))
  have v3 := ang_out ax Φ (X := H) (Y := O) (Z := X) (X' := H) (Z' := A) (fun k => nHXO (by cp ax k))
    (orefl ax (Ne.symm hO)) (out_symm (obet ax (bs ax mX.1) hXO))
  have v4 := ang_out ax Φ (X := X) (Y := O) (Z := R) (X' := A) (Z' := R)
    (fun k => nAOR (c3 ax hXO.symm (by cb ax mX.1) (cll ax _ _) k))
    (out_symm (obet ax (bs ax mX.1) hXO)) (orefl ax (Ne.symm hOR))
  have w1 := ang_cong ax Φ (X := O) (Y := A) (Z := R) (X' := A) (Y' := O) (Z' := H) nAOR (ax.h1 _ _) (by cg ax e1) (by cg ax e2)
  have w2 := ang_cong ax Φ (X := A) (Y := O) (Z := R) (X' := O) (Y' := A) (Z' := H)
    (fun k => nAOR (by cp ax k)) (ax.h1 _ _) (by cg ax e2) (by cg ax e1)
  have w3 := ang_comm ax Φ (X := H) (Y := O) (Z := A) (fun k => n (by cp ax k))
  have w4 := ang_comm ax Φ (X := H) (Y := A) (Z := O) (fun k => n (by cp ax k))
  have r1 : ang ax Φ H A R = 1 := by linarith
  have r3 : ang ax Φ A R O = 1 := by
    rw [ang_cong ax Φ (X := A) (Y := R) (Z := O) (X' := O) (Y' := H) (Z' := A) (fun k => nAOR (by cp ax k)) (by cg ax e1)
      (by cg ax e2) (ax.h1 _ _)]
    exact ang_right ax h9 Φ p' hO hA
  have r0 : ang ax Φ A H O = 1 := ang_right ax h9 Φ p hA hO
  have pR : G.Per H A R := by
    exact per_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ((Φ.conga_iff_ameas_eq ax h9 (fun k => n (by cp ax k))
      (fun k => nAHR (by cp ax k))).2 (r0.trans r1.symm)) p
  -- m beyond a, s beyond r
  obtain ⟨M, bM, hAM⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 H A
  obtain ⟨S, bS, hRS⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 O R
  have hHM : H ≠ M := fun k => hA (by rw [← k] at bM; exact (ax.h6 _ _ bM).symm)
  have cHAM : G.Col H A M := Or.inl bM
  have nHMO : ¬ G.Col H M O := fun k => n (c3 ax hHM (by cp ax cHAM) (cll ax _ _) k)
  have nARM : ¬ G.Col R A M := fun k => nAHR (c3 ax hAM (cll ax _ _) (by cp ax cHAM) (by cp ax k))
  have pM : G.Per O H M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hA (by cp ax cHAM))
  have pRM : G.Per R A M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pR (Ne.symm hA) (by cp ax cHAM))
  -- sides
  have nOHA : ¬ G.Col O H A := fun k => n (by cp ax k)
  have o1 : G.OS O H M R := by
    have s0 : G.OS O H A M := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nOHA) (crr ax _ _) (obet ax bM hA)
    have s1 : G.OS O H A X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nOHA) (cll ax _ _)
      (out_symm (obet ax (bs ax mX.1) hXO))
    exact os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm s0) (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s1 (crr ax _ _) (obet ax bR hXH))
  have nRAH : ¬ G.Col R A H := fun k => nAHR (by cp ax k)
  have o2 : G.OS R A H O := by
    have s1 : G.OS R A H X := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nRAH) (cll ax _ _)
      (out_symm (obet ax (bs ax bR) hXR))
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s1 (crr ax _ _) (obet ax mX.1 hXA)
  have nRAS : ¬ G.Col R A S := fun k => nAOR (c3 ax hRS (by cp ax k) (by cb ax bS) (cll ax _ _))
  have t1 : G.TS R A O M := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nRAH, nARM, A, crr ax _ _, bM⟩ o2
  have t2 : G.TS R A O S := ⟨fun k => nAOR (by cp ax k), nRAS, R, cll ax _ _, bS⟩
  have o3 : G.OS R A M S := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2)
  -- the parallels
  obtain ⟨N, hN⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nHMO
  obtain ⟨nN, oN⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hN
  have oNM : G.OS O H N M := os_swap ax.h3 ax.h4 ax.h6 ax.h7 oN
  obtain ⟨N', cN', oN'⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := H) (B := O) (C := N) (D := A) (E := R) (Pp := M)
    (fun k => nN (by cp ax k)) hAR nARM
  have nN' : ¬ G.Col R A N' := by obtain ⟨_, t, -⟩ := oN'; exact t.1
  have hN' : G.BolyaiPar R N' A M := by
    exact par_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hN (by cg ax e1)
      (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hO (Ne.symm hHM) (Ne.symm hAR) (Ne.symm hAM) pM pRM) cN'
      (os_swap ax.h3 ax.h4 ax.h6 ax.h7 (os_symm oN'))
  have hN2 : G.BolyaiPar R N' H M := bolyai_par_tgt ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hN' (orefl ax hAM.symm) (Or.inr bM) hHM.symm
  -- the angle hon is acute
  have q0 := par_sum_lt ax h9 Φ hS hN
  have q1 : ang ax Φ O H M = 1 := ang_right ax h9 Φ pM hO (Ne.symm hHM)
  have q2 := Φ.ameas_conga ax (fun k => nN (by cp ax k)) cN'
  have nOHN : ¬ G.Col O H N := fun k => nN (by cp ax k)
  have nOHR' : ¬ G.Col O H R := nOHR
  have oNR : G.OS O H N R := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oNM o1
  have u1 := (ang_between ax h9 Φ nOHN nOHR oNR (by linarith))
  have oNS : G.OS R A N' S := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oN' o3
  have sR := Φ.ameas_supp ax h9 (A := O) (B := R) (C := A) (D := S) (fun k => nAOR (by cp ax k)) bS
    (Ne.symm hRS)
  have r4 := ang_comm ax Φ (X := A) (Y := R) (Z := O) (fun k => nAOR (by cp ax k))
  simp only [ang] at *
  have u2 := (ang_between ax h9 Φ nN' nRAS oNS (by simp only [ang]; linarith))
  have nONR : ¬ G.Col O N R := u1.2.1
  have par := bolyai_7 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hN hN2 nONR
  have q3 := par_sum_lt ax h9 Φ hS par
  have nRN'O : ¬ G.Col R O N' := fun k => u2.2.1 (c3 ax hOR.symm (cll ax _ _) k (by cb ax bS))
  have sN := Φ.ameas_supp ax h9 (A := O) (B := R) (C := N') (D := S) nRN'O bS (Ne.symm hRS)
  have r7 := ang_comm ax Φ (X := N) (Y := O) (Z := R) nONR
  have u1' := u1.1
  have u2' := u2.1
  simp only [ang] at *
  linarith [a1, a2, v1, v2, v3, v4, w1, w2, w3, w4, r3, q0, q1, q2, sR, r4, q3, sN, r7]

/-- An angle that measures less than R is acute. -/
theorem acute_of_ang (h9 : G.A9) {A B C : P} (n : ¬ G.Col B A C) (l : ang ax Φ A B C < 1) :
    G.Acute A B C := by
  have hA : Φ.A0 ≠ Φ.O := (ncne ax Φ.nE).1.symm
  have hE : Φ.E0 ≠ Φ.O := (ncne ax Φ.nE).2.1.symm
  refine ⟨Φ.A0, Φ.O, Φ.E0, Φ.per, hA, hE, ?_⟩
  have r := Φ.ameas_right ax h9
  simp only [ang] at l
  rcases (Φ.lec_iff_ameas_le ax h9 n Φ.nE).2 (by linarith) with t | t
  · exact t
  · rw [Φ.ameas_conga ax n t] at l
    linarith [r]

include h9 in
/-- **The altitude**: if the angles at b and c are less than R, the foot of the perpendicular from a
lies inside bc. -/
theorem altitude {A B C : P} (n : ¬ G.Col A B C) (lB : ang ax Φ A B C < 1) (lC : ang ax Φ A C B < 1) :
    ∃ F, G.Bet B F C ∧ F ≠ B ∧ F ≠ C ∧ G.Per B F A ∧ G.Per C F A := by
  obtain ⟨F, b, hB, hC, p⟩ := foot_between ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (Pt := A) (Q := B) (R := C) (fun k => n (by cp ax k))
    (acute_of_ang ax Φ h9 (fun k => n (by cp ax k)) lB) (acute_of_ang ax Φ h9 (fun k => n (by cp ax k)) lC)
  exact ⟨F, b, hB, hC, p B (cll ax _ _), p C (crr ax _ _)⟩

include h9 in
/-- The angles at b and c make less than 2R; so the angle at c is acute if the one at b is not. -/
theorem ang_two {A B C : P} (n : ¬ G.Col A B C) : ang ax Φ A B C + ang ax Φ A C B < 2 := by
  obtain ⟨W, bW, hW⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B C
  have nW : ¬ G.Col C A W := fun k => n (c3 ax hW (by cp ax k) (by cb ax bW) (cll ax _ _))
  have l := Φ.ameas_lt ax h9 (fun k => n (by cp ax k)) nW
    (exterior_angle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (X := A) (Y := B) (Z := C) (W := W) n bW hW.symm)
  have s := Φ.ameas_supp ax h9 (A := B) (B := C) (C := A) (D := W) (fun k => n (by cp ax k)) bW hW.symm
  have e := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  have e' := ang_comm ax Φ (X := A) (Y := C) (Z := W) nW
  simp only [ang] at *
  linarith [l, s]

theorem defect_rot {A B C : P} (n : ¬ G.Col A B C) : defect ax Φ A B C = defect ax Φ B C A := by
  rw [defect_nc ax Φ n, defect_nc ax Φ (fun k => n (by cp ax k))]
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  have e2 := ang_comm ax Φ (X := A) (Y := B) (Z := C) (fun k => n (by cp ax k))
  linarith [e1, e2]

theorem defect_swap {A B C : P} (n : ¬ G.Col A B C) : defect ax Φ A B C = defect ax Φ B A C := by
  rw [defect_nc ax Φ n, defect_nc ax Φ (fun k => n (by cp ax k))]
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  linarith [e1]

include h9 in
/-- A right triangle has a positive defect (S). -/
theorem defect_right (hS : G.SPar) {A H O : P} (n : ¬ G.Col A H O) (p : G.Per A H O) :
    defect ax Φ A H O = 1 - ang ax Φ H A O - ang ax Φ A O H ∧ 0 < defect ax Φ A H O := by
  have hA := (ncne ax n).1
  have hO := (ncne ax n).2.2.symm
  have r := ang_right ax h9 Φ p hA hO
  have l := right_lt ax h9 Φ hS p hA hO
  rw [defect_nc ax Φ n]
  constructor <;> linarith [r, l]

include h9 in
/-- **In S the defect of every triangle is positive** (its angle sum is less than 2R): the altitude
on a side with two acute angles cuts the triangle into two right ones. -/
theorem defect_pos (hS : G.SPar) {A B C : P} (n : ¬ G.Col A B C) : 0 < defect ax Φ A B C := by
  have key : ∀ {A B C : P}, ¬ G.Col A B C → ang ax Φ A B C < 1 → ang ax Φ A C B < 1 →
      0 < defect ax Φ A B C := by
    intro A B C n l1 l2
    obtain ⟨F, b, hB, hC, p1, p2⟩ := altitude ax h9 Φ n l1 l2
    have n1 : ¬ G.Col A B F := fun k => n (c3 ax hB.symm (by cp ax k) (cll ax _ _) (by cb ax b))
    have n2 : ¬ G.Col A F C := fun k => n (c3 ax hC (by cp ax k) (by cb ax b) (crr ax _ _))
    have d1 := (defect_right ax h9 Φ hS (fun k => n1 (by cp ax k)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1)).2
    have d2 := (defect_right ax h9 Φ hS n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)).2
    have s1 := defect_rot ax Φ (A := B) (B := A) (C := F) (fun k => n1 (by cp ax k))
    have s2 := defect_swap ax Φ n1
    rw [defect_add ax h9 Φ n b hB hC]
    linarith [d1, d2, s1, s2]
  have t1 := ang_two ax h9 Φ n
  have t2 := ang_two ax h9 Φ (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
  have t3 := ang_two ax h9 Φ (A := C) (B := A) (C := B) (fun k => n (by cp ax k))
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  have e2 := ang_comm ax Φ (X := A) (Y := B) (Z := C) (fun k => n (by cp ax k))
  have e3 := ang_comm ax Φ (X := B) (Y := A) (Z := C) n
  by_cases l1 : ang ax Φ A B C < 1
  · by_cases l2 : ang ax Φ A C B < 1
    · exact key n l1 l2
    · rw [defect_rot ax Φ n, defect_rot ax Φ (fun k => n (by cp ax k))]
      exact key (fun k => n (by cp ax k)) (by linarith) (by linarith)
  · rw [defect_rot ax Φ n]
    exact key (fun k => n (by cp ax k)) (by linarith) (by linarith [t1, t2, t3, e1, e2, e3])

include h9 in
/-- **In S the defect is an area** (§42). -/
theorem defect_isArea (hS : G.SPar) : IsArea G (defect ax Φ) where
  zero := fun k => by unfold defect; rw [ite_eq_left k]
  pos := fun n => defect_pos ax h9 Φ hS n
  congr := fun {A B C A' B' C'} n e1 e2 e3 => by
    have n' : ¬ G.Col A' B' C' := fun k => n (col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k
      ⟨by cg ax e1, by cg ax e2, by cg ax e3⟩)
    rw [defect_nc ax Φ n, defect_nc ax Φ n', ang_cong ax Φ n e1 e2 e3,
      ang_cong ax Φ (X := A) (Y := B) (Z := C) (fun k => n (by cp ax k)) (by cg ax e1) e3 e2,
      ang_cong ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k)) (by cg ax e2) (by cg ax e3) e1]
  rot := fun n => defect_rot ax Φ n
  swap := fun n => defect_swap ax Φ n
  add := fun n b h1 h2 => defect_add ax h9 Φ n b h1 h2

/-! ### Every area: diagonals and half-turns -/

section Mu

variable {μ : P → P → P → ℝ} (m : IsArea G μ)
include m

theorem mrot (A B C : P) : μ A B C = μ B C A := by
  by_cases k : G.Col A B C
  · rw [m.zero k, m.zero (by cp ax k)]
  · exact m.rot k

theorem mswap (A B C : P) : μ A B C = μ B A C := by
  by_cases k : G.Col A B C
  · rw [m.zero k, m.zero (by cp ax k)]
  · exact m.swap k

theorem mrot2 (A B C : P) : μ A B C = μ C A B := by
  rw [mrot ax m A B C, mrot ax m B C A]

theorem mflip (A B C : P) : μ A B C = μ A C B := by
  rw [mrot ax m A B C, mswap ax m B C A, mrot ax m C B A, mrot ax m B A C]

omit ax in
theorem mnonneg (A B C : P) : 0 ≤ μ A B C := by
  by_cases k : G.Col A B C
  · rw [m.zero k]
  · exact (m.pos k).le

theorem mcongr {A B C A' B' C' : P} (e1 : G.Cong A B A' B') (e2 : G.Cong A C A' C')
    (e3 : G.Cong B C B' C') : μ A B C = μ A' B' C' := by
  by_cases k : G.Col A B C
  · rw [m.zero k, m.zero (col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k ⟨e1, e2, e3⟩)]
  · exact m.congr k e1 e2 e3

/-- Additivity, with the degenerate cases. -/
theorem madd (A : P) {B C D : P} (b : G.Bet B D C) : μ A B C = μ A B D + μ A D C := by
  by_cases h1 : D = B
  · rw [h1, m.zero (crr ax A B), zero_add]
  by_cases h2 : D = C
  · rw [h2, m.zero (crr ax A C), add_zero]
  by_cases k : G.Col A B C
  · have hBC : B ≠ C := fun e => h1 (by rw [← e] at b; exact (ax.h6 _ _ b).symm)
    have cD : G.Col B C D := by cb ax b
    rw [m.zero k, m.zero (c3 ax hBC (by cp ax k) (cll ax _ _) cD),
      m.zero (c3 ax hBC (by cp ax k) cD (crr ax _ _)), add_zero]
  · exact m.add k b h1 h2

/-- The six orders of the vertices. -/
theorem m6 (A B C : P) : μ B A C = μ A B C ∧ μ B C A = μ A B C ∧ μ C A B = μ A B C ∧
    μ A C B = μ A B C ∧ μ C B A = μ A B C := by
  have e1 := mrot ax m A B C
  have e2 := mrot2 ax m A B C
  have e3 := mswap ax m A B C
  have e4 := mflip ax m A B C
  have e5 := mrot ax m C B A
  refine ⟨e3.symm, e1.symm, e2.symm, e4.symm, ?_⟩
  rw [e5, e3]

/-- **The two diagonals**: a quadrilateral abcd whose diagonals meet has the same area cut by
either one. -/
theorem mquad {A B C D X : P} (b1 : G.Bet A X C) (b2 : G.Bet B X D) :
    μ A B C + μ A C D = μ A B D + μ B C D := by
  have e1 := madd ax m B b1
  have e2 := madd ax m D b1
  have e3 := madd ax m A b2
  have e4 := madd ax m C b2
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B C
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A C D
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B D
  obtain ⟨_, _, _, _, _⟩ := m6 ax m B C D
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B X
  obtain ⟨_, _, _, _, _⟩ := m6 ax m B C X
  obtain ⟨_, _, _, _, _⟩ := m6 ax m C D X
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A D X
  linarith [e1, e2, e3, e4]

theorem mhalf {M A A' B B' C C' : P} (a : G.Midpoint M A A') (b : G.Midpoint M B B')
    (c : G.Midpoint M C C') : μ A B C = μ A' B' C' :=
  mcongr ax m (half_cong ax a b) (half_cong ax a c) (half_cong ax b c)

/-- **The parallelogram step** (§39): if bc and ac₁ have the same midpoint, abc and abc₁ have the
same area; each is half of the parallelogram. -/
theorem mshear {A B C C1 M : P} (a : G.Midpoint M B C) (b : G.Midpoint M A C1) :
    μ A B C = μ A B C1 := by
  have q := mquad ax m (A := A) (B := B) (C := C1) (D := C) b.1 a.1
  have a' : G.Midpoint M C B := ⟨bs ax a.1, by cg ax (a.2)⟩
  have b' : G.Midpoint M C1 A := ⟨bs ax b.1, by cg ax (b.2)⟩
  have h1 := mhalf ax m b b' a'
  have h2 := mhalf ax m a a' b'
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B C
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B C1
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A C1 C
  obtain ⟨_, _, _, _, _⟩ := m6 ax m B C1 C
  linarith [q, h1, h2]

end Mu

/-! ### Saccheri quadrilaterals: the diagonals cross -/

include h9 in
/-- The diagonals ow' and … of the quadrilateral o w b a (right angles at o and w, b and a on one side)
meet inside. -/
theorem sacc_cross {A O W B : P} (pO : G.Per A O W) (pW : G.Per O W B) (os : G.OS O W A B) :
    ∃ Y, G.Bet A Y W ∧ G.Bet O Y B ∧ ¬ G.Col A O B := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have nA : ¬ G.Col O W A := by obtain ⟨_, t, -⟩ := os; exact t.1
  have nB : ¬ G.Col O W B := by obtain ⟨_, -, t⟩ := os; exact t.1
  have hOW := (ncne ax nA).1
  have hOA := (ncne ax nA).2.1
  have hWB := (ncne ax nB).2.2
  have r1 := ang_right ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pO) hOW.symm hOA.symm
  have r2 := ang_right ax h9 Φ pW hOW hWB.symm
  have l1 := right_le ax h9 Φ pW hOW hWB.symm
  have l2 := right_le ax h9 Φ pO hOA.symm hOW.symm
  have p1 := Φ.ameas_pos ax h9 (A := O) (B := B) (C := W) (fun k => nB (by cp ax k))
  have p2 := Φ.ameas_pos ax h9 (A := O) (B := A) (C := W) (fun k => nA (by cp ax k))
  simp only [ang] at l1 l2 r1 r2
  have c1 := ang_comm ax Φ (X := A) (Y := W) (Z := O) (fun k => nA (by cp ax k))
  simp only [ang] at c1
  obtain ⟨-, n1, i1⟩ := ang_between ax h9 Φ (O := O) (H := W) (N := B) (R := A) nB nA (os_symm os)
    (by simp only [ang]; linarith)
  obtain ⟨-, n2, i2⟩ := ang_between ax h9 Φ (O := W) (H := O) (N := A) (R := B)
    (fun k => nA (by cp ax k)) (fun k => nB (by cp ax k)) (os_swap ax.h3 ax.h4 ax.h6 ax.h7 os)
    (by simp only [ang]; linarith [p1, p2])
  obtain ⟨-, -, -, Y1, b1, o1⟩ := i1
  obtain ⟨-, -, -, Y2, b2, o2⟩ := i2
  have cY1 : G.Col O B Y1 := by
    rcases o1 with e | o
    · rw [e]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this
  have cY2 : G.Col W A Y2 := by
    rcases o2 with e | o
    · rw [e]; exact cll ax _ _
    · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this
  have hOB := (ncne ax nB).2.1
  have hWA := (ncne ax nA).2.2
  have e : Y1 = Y2 := by
    by_contra h
    have k1 : G.Col Y1 Y2 O := c3 ax hOB cY1 (by cb ax b2) (cll ax _ _)
    have k2 : G.Col Y1 Y2 W := c3 ax hWA (by cb ax b1) cY2 (cll ax _ _)
    have k3 : G.Col Y1 Y2 A := c3 ax hWA (by cb ax b1) cY2 (crr ax _ _)
    exact nA (c3 ax h k1 k2 k3)
  exact ⟨Y1, bs ax b1, by rw [e]; exact b2, fun k => n1 (by cp ax k)⟩

/-- The area of the quadrilateral o w b a, cut by the diagonal aw. -/
def qarea (μ : P → P → P → ℝ) (A O W B : P) : ℝ := μ A O W + μ A W B

/-- **A triangle over its midline** (§39): let e lie on ow, let the diagonals of owba cross, and let
the half-turn about d (on oe) take a to c and o to f, the one about e take b to c and w to f, with
f between d and e.  Then abc has the area of owba: the parts cdf, cfe of the triangle are ado, bew. -/
theorem mslab {μ : P → P → P → ℝ} (m : IsArea G μ) {A O W B C D E F Y : P}
    (hY : G.Bet A Y W) (hY' : G.Bet O Y B) (bD : G.Bet O D E) (bE : G.Bet O E W) (bF : G.Bet D F E)
    (mD : G.Midpoint D A C) (mD' : G.Midpoint D O F) (mE : G.Midpoint E B C)
    (mE' : G.Midpoint E W F) : μ A B C = qarea μ A O W B := by
  unfold qarea
  have e1 := madd ax m A mE.1
  have e2 := madd ax m E mD.1
  have e3 := madd ax m C bF
  have mD2 : G.Midpoint D D D := ⟨betr ax _ _, ax.h1 _ _⟩
  have mE2 : G.Midpoint E E E := ⟨betr ax _ _, ax.h1 _ _⟩
  have e4 := mhalf ax m mD mD2 mD'
  have e5 := mhalf ax m mE mE' mE2
  have e6 := madd ax m A bD
  have e7 := madd ax m A bE
  -- the diagonals aw, eb cross
  obtain ⟨X, x1, x2⟩ := ax.h7 W B O E Y (bs ax bE) (bs ax hY')
  have bX : G.Bet A X W := by
    exact bet_exch2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY x2
  have e8 := mquad ax m (A := A) (B := E) (C := W) (D := B) bX x1
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A C E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A D E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m C D E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m C D F
  obtain ⟨_, _, _, _, _⟩ := m6 ax m C F E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A O D
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A O E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A E W
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A W B
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A B E
  obtain ⟨_, _, _, _, _⟩ := m6 ax m B W E
  linarith [e1, e2, e3, e4, e5, e6, e7, e8]

/-! ### Sliding a triangle along its midline -/

/-- Perpendicularity is kept by a half-turn. -/
theorem half_per {M A A' B B' C C' : P} (a : G.Midpoint M A A') (b : G.Midpoint M B B')
    (c : G.Midpoint M C C') (p : G.Per A B C) : G.Per A' B' C' :=
  per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 p ⟨half_cong ax a b, half_cong ax a c, half_cong ax b c⟩

/-- A half-turn about a point of a line keeps the line. -/
theorem half_col {X Y M U U' : P} (hXY : X ≠ Y) (cM : G.Col X Y M) (cU : G.Col X Y U)
    (h : G.Midpoint M U U') : G.Col X Y U' := by
  by_cases e : M = U
  · have : U = U' := by rw [e] at h; exact ax.h3 _ _ _ (by cg ax (h.2))
    rw [← this]; exact cU
  · exact c3 ax e (c3 ax hXY cM cU (cll ax _ _)) (c3 ax hXY cM cU (crr ax _ _)) (by cb ax h.1)

/-- On one side of a line there is one perpendicular of a given length at a point of it. -/
theorem perp_unique (h9 : G.A9) {A B X X' : P} (pX : G.Per A B X) (pX' : G.Per A B X')
    (e : G.Cong B X B X') (os : G.OS A B X X') : X = X' := by
  obtain ⟨_, ⟨n1, -, -⟩, ⟨n2, -, -⟩⟩ := id os
  have hAB := (ncne ax n1).1
  have h1 := (ncne ax n1).2.2.symm
  have h2 := (ncne ax n2).2.2.symm
  exact out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (l11_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAB h1 hAB h2 pX pX')
    (os_swap ax.h3 ax.h4 ax.h6 ax.h7 os)) e

theorem half_ne {M A A' : P} (h : G.Midpoint M A A') (hA : A ≠ M) : A' ≠ M := fun e => hA (by
  have := h.2; rw [e] at this; exact ax.h3 _ _ _ this)

/-- The half-turn about a point of a line takes a point off the line to the other side. -/
theorem half_ts {X Y M A C : P} (hXY : X ≠ Y) (n : ¬ G.Col X Y A) (cM : G.Col X Y M)
    (h : G.Midpoint M A C) : G.TS X Y A C := by
  refine ⟨n, fun k => n (half_col ax hXY cM k ⟨bs ax h.1, by cg ax (h.2)⟩), M, cM, h.1⟩

section Slide

variable (F : G.Frame)

local notation "V" => LFrame.eqFoot ax F

theorem V_zero : V 0 = F.O := by
  have h := (LFrame.eqFoot_spec ax F (_root_.le_refl 0)).2
  exact ((F.len_eq_zero_iff ax).1 h).symm

theorem V_ray {X : P} (b : G.Bet F.Q F.O X) : V (F.len ax F.O X) = X := by
  have h := LFrame.eqFoot_spec ax F (F.len_nonneg ax F.O X)
  exact construction_unique ax.h1 ax.h2 ax.h3 ax.h5 F.hQO h.1 ((F.cong_iff_len_eq ax).2 h.2) b
    (cong_refl ax.h1 ax.h2 F.O X)

theorem V_bet {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : G.Bet (V a) (V b) (V c) := by
  rcases eq_or_lt_of_le hab with e | l
  · rw [e]; exact betl ax _ _
  rcases eq_or_lt_of_le hbc with e | l'
  · rw [e]; exact betr ax _ _
  have sa := LFrame.eqFoot_spec ax F ha
  have sb := LFrame.eqFoot_spec ax F (_root_.le_trans ha hab)
  have sc := LFrame.eqFoot_spec ax F (_root_.le_trans ha (_root_.le_trans hab hbc))
  have b1 := F.ray_bet_of_len_lt ax sa.1 sb.1 (by rw [sa.2, sb.2]; exact l)
  have b2 := F.ray_bet_of_len_lt ax sb.1 sc.1 (by rw [sb.2, sc.2]; exact l')
  exact bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 b1 b2

theorem V_mid {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 2 * c) :
    G.Midpoint (V c) (V a) (V b) := by
  rcases _root_.le_total a b with l | l
  · refine ⟨V_bet ax F ha (by linarith) (by linarith), (F.cong_iff_len_eq ax).2 ?_⟩
    rw [LFrame.eqFoot_len ax F ha (by linarith), LFrame.eqFoot_len ax F (by linarith) (by linarith)]
    linarith
  · refine ⟨bs ax (V_bet ax F hb (by linarith) (by linarith)), (F.cong_iff_len_eq ax).2 ?_⟩
    rw [F.len_comm ax (V a) (V c), F.len_comm ax (V c) (V b), LFrame.eqFoot_len ax F hb (by linarith),
      LFrame.eqFoot_len ax F (by linarith) (by linarith)]
    linarith [h]

/-- **A summit ab over the line oe**: a over o and b over the point at 2s, at equal heights on one
side. -/
def Over (F : G.Frame) (s : ℝ) (A B : P) : Prop :=
  0 < s ∧ (∀ U, G.Col F.O F.E U → G.Per U F.O A) ∧
    (∀ U, G.Col F.O F.E U → G.Per U (LFrame.eqFoot ax F (2 * s)) B) ∧
    G.Cong F.O A (LFrame.eqFoot ax F (2 * s)) B ∧ G.OS F.O F.E A B

include h9 in
/-- If c is the image of a in the half-turn about the point at t, it is that of b in the half-turn
about the point at t + s: ac and bc keep their midpoints s apart. -/
theorem slide_mid {s t : ℝ} {A B C : P} (h : Over ax F s A B) (ht : 0 ≤ t)
    (mC : G.Midpoint (V t) A C) : G.Midpoint (V (t + s)) B C := by
  obtain ⟨hs, pA, pB, e, os⟩ := h
  obtain ⟨C', mC'⟩ := reflect_exists ax.h1 ax.h2 ax.h4 (V (t + s)) B
  have m1 := V_mid ax F (_root_.le_refl 0) (show 0 ≤ 2 * t by linarith [ht]) (show 0 + 2 * t = 2 * t by ring)
  rw [V_zero] at m1
  have m2 := V_mid ax F (show 0 ≤ 2 * s by linarith) (show 0 ≤ 2 * t by linarith)
    (show 2 * s + 2 * t = 2 * (t + s) by ring)
  have cV : ∀ x, G.Col F.O F.E (V x) := LFrame.eqFoot_col ax F
  obtain ⟨nA, nB⟩ : ¬ G.Col F.O F.E A ∧ ¬ G.Col F.O F.E B := by
    obtain ⟨_, t1, t2⟩ := os; exact ⟨t1.1, t2.1⟩
  have pC : ∀ U, G.Col F.O F.E U → G.Per U (V (2 * t)) C := fun U cU => by
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 (V t) U
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ m1 mC (pA U' (half_col ax F.hOE (cV t) cU mU))
  have pC' : ∀ U, G.Col F.O F.E U → G.Per U (V (2 * t)) C' := fun U cU => by
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 (V (t + s)) U
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ m2 mC'
      (pB U' (half_col ax F.hOE (cV (t + s)) cU mU))
  have e1 := half_cong ax m1 mC
  have e2 := half_cong ax m2 mC'
  have ts1 := half_ts ax F.hOE nA (cV t) mC
  have ts2 := half_ts ax F.hOE nB (cV (t + s)) mC'
  have ts3 := l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ts2 (os_symm os)
  have osC : G.OS F.O F.E C C' := l9_8_1 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts1) (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 ts3)
  have hW : V (2 * t + 1) ≠ V (2 * t) := fun k => by
    have := LFrame.eqFoot_len ax F (show 0 ≤ 2 * t by linarith) (show 2 * t ≤ 2 * t + 1 by linarith)
    rw [k, F.len_self ax] at this
    linarith
  have osC' := os_sameline ax F.hOE hW (cV _) (cV _) osC
  rw [perp_unique ax h9 (pC _ (cV _)) (pC' _ (cV _)) (ctr ax (cong_symm ax.h1 ax.h2 e1) (ctr ax e e2)) osC']
  exact mC'

include h9 in
/-- **Sliding a triangle along its midline does not change its area** (§39–§40): for every point t
of the ray, the triangle abc whose sides ac and bc have their midpoints at t and t + s has the area
of the quadrilateral under ab.  For t ≤ s this is `mslab`; beyond, step back by s
(`mshear`), finitely often. -/
theorem slide {μ : P → P → P → ℝ} (m : IsArea G μ) {s : ℝ} {A B : P} (h : Over ax F s A B) (n : ℕ) :
    ∀ {t : ℝ} {C : P}, 0 ≤ t → t ≤ (n + 1) * s → G.Midpoint (V t) A C →
      μ A B C = qarea μ A F.O (V (2 * s)) B := by
  induction n with
  | zero =>
    intro t C ht hts mC
    have hts' : t ≤ s := by push_cast at hts; linarith
    have mE := slide_mid ax h9 F h ht mC
    obtain ⟨hs, pA, pB, e, os⟩ := id h
    have cV : ∀ x, G.Col F.O F.E (V x) := LFrame.eqFoot_col ax F
    have hOW : F.O ≠ V (2 * s) := fun k => by
      have := (LFrame.eqFoot_spec ax F (show 0 ≤ 2 * s by linarith)).2
      rw [← k, F.len_self ax] at this
      linarith
    obtain ⟨Y, y1, y2, -⟩ := sacc_cross ax h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pA _ (cV (2 * s))))
      (pB F.O (cll ax _ _)) (os_sameline ax F.hOE hOW (cll ax _ _) (cV _) os)
    have m1 := V_mid ax F (_root_.le_refl 0) (show 0 ≤ 2 * t by linarith)
      (show 0 + 2 * t = 2 * t by ring)
    have b1 := V_bet ax F (_root_.le_refl 0) ht (show t ≤ t + s by linarith)
    have b2 := V_bet ax F (_root_.le_refl 0) (show 0 ≤ t + s by linarith) (show t + s ≤ 2 * s by linarith)
    rw [V_zero] at m1 b1 b2
    exact mslab ax m y1 y2 b1 b2 (V_bet ax F ht (show t ≤ 2 * t by linarith) (by linarith)) mC m1 mE
      (V_mid ax F (by linarith) (by linarith) (by ring))
  | succ n ih =>
    intro t C ht hts mC
    by_cases l : t ≤ s
    · exact ih ht (by nlinarith [h.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]) mC
    · obtain ⟨C', mC'⟩ := reflect_exists ax.h1 ax.h2 ax.h4 (V (t - s)) A
      have e := ih (t := t - s) (C := C') (by linarith) (by push_cast at hts; linarith) mC'
      have mB := slide_mid ax h9 F h (t := t - s) (by linarith) mC'
      rw [sub_add_cancel] at mB
      rw [← e]
      exact (mshear ax m mB mC).symm

end Slide

/-! ### Every triangle stands on such a midline -/

theorem lta_of_ang (h9 : G.A9) {A B C D E F : P} (n1 : ¬ G.Col B A C) (n2 : ¬ G.Col E D F)
    (l : ang ax Φ A B C < ang ax Φ D E F) : G.LtA A B C D E F := by
  simp only [ang] at l
  rcases (Φ.lec_iff_ameas_le ax h9 n1 n2).2 l.le with t | t
  · exact t
  · rw [Φ.ameas_conga ax n1 t] at l
    exact absurd l (lt_irrefl _)

include h9 in
/-- The median ae makes with the half ec next to the smaller side ac an angle of at most R. -/
theorem median_angle {A B C E : P} (n : ¬ G.Col A B C) (mE : G.Midpoint E B C)
    (l : G.Le A C A B) : ang ax Φ C E A ≤ 1 := by
  by_contra hc
  have hBC := (ncne ax n).2.2
  have hEB : E ≠ B := fun e => hBC (by rw [e] at mE; exact ax.h3 _ _ _ (by cg ax (mE.2)))
  have hEC : E ≠ C := fun e => hBC (by rw [e] at mE; exact ax.h3 _ _ _ mE.2)
  have n1 : ¬ G.Col E B A := fun k => n (c3 ax hEB (by cp ax k) (crr ax _ _) (by cb ax mE.1))
  have n2 : ¬ G.Col E C A := fun k => n (c3 ax hEC (by cp ax k) (by cb ax mE.1) (crr ax _ _))
  have s := Φ.ameas_supp ax h9 (A := B) (B := E) (C := A) (D := C) n1 mE.1 hEC.symm
  have c1 := ang_comm ax Φ (X := B) (Y := E) (Z := A) n1
  have c2 := ang_comm ax Φ (X := C) (Y := E) (Z := A) n2
  have lt := lta_of_ang ax Φ h9 (A := A) (B := E) (C := B) (D := A) (E := E) (F := C)
    (fun k => n1 (by cp ax k)) (fun k => n2 (by cp ax k)) (by simp only [ang] at *; linarith [c1, c2])
  have hl := hinge ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (fun k => n2 (by cp ax k)) (cong_refl ax.h1 ax.h2 E A) (by cg ax (mE.2)) lt
  exact hl.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hl.1 l)

include h9 in
/-- **The midline of a triangle on its longest side**: the foot of the perpendicular from c to the
line de of the midpoints of ac, bc lies between d and e; so ab stands over that line as in `slide`,
with d at t and e at t + s, 0 ≤ t ≤ s. -/
theorem midline {A B C : P} (n : ¬ G.Col A B C) (l1 : G.Le A C A B) (l2 : G.Le B C B A) :
    ∃ (F : G.Frame) (s t : ℝ), Over ax F s A B ∧ 0 ≤ t ∧ t ≤ s ∧
      G.Midpoint (LFrame.eqFoot ax F t) A C := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨D, mD⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C
  obtain ⟨E, mE⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 B C
  have hAC := (ncne ax n).2.1
  have hBC := (ncne ax n).2.2
  have hEB : E ≠ B := fun e => hBC (by rw [e] at mE; exact ax.h3 _ _ _ (by cg ax (mE.2)))
  have hEC : E ≠ C := fun e => hBC (by rw [e] at mE; exact ax.h3 _ _ _ mE.2)
  have hDA : D ≠ A := fun e => hAC (by rw [e] at mD; exact ax.h3 _ _ _ (by cg ax (mD.2)))
  have hDC : D ≠ C := fun e => hAC (by rw [e] at mD; exact ax.h3 _ _ _ mD.2)
  have nEA : ¬ G.Col E C A := fun k => n (c3 ax hEC (by cp ax k) (by cb ax mE.1) (crr ax _ _))
  have nDB : ¬ G.Col D C B := fun k => n (c3 ax hDC (by cb ax mD.1) (by cp ax k) (crr ax _ _))
  have nT : ¬ G.Col C D E := fun k => nEA (c3 ax hDC (by cp ax k) (crr ax _ _) (by cb ax mD.1))
  have hDE := (ncne ax nT).2.2
  have a1 := median_angle ax h9 Φ n mE l1
  have a2 := median_angle ax h9 Φ (fun k => n (by cp ax k)) mD l2
  have s1 := ang_split ax h9 Φ nEA (bs ax mD.1) hDC hDA
  have s2 := ang_split ax h9 Φ nDB (bs ax mE.1) hEC hEB
  have nDEA : ¬ G.Col E D A := fun k => nT (c3 ax hDA (by cb ax mD.1) (cll ax _ _) (by cp ax k))
  have nEDB : ¬ G.Col D E B := fun k => nT (c3 ax hEB (by cb ax mE.1) (by cp ax k) (cll ax _ _))
  have q1 := Φ.ameas_pos ax h9 nDEA
  have q2 := Φ.ameas_pos ax h9 nEDB
  simp only [ang] at a1 a2 s1 s2
  obtain ⟨X, bX, hXD, hXE, p1, p2⟩ := altitude ax h9 Φ nT (by simp only [ang]; linarith)
    (by simp only [ang]; linarith)
  -- the feet of a and b
  obtain ⟨O, mO⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D X
  obtain ⟨W, mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E X
  have hOD : O ≠ D := half_ne ax mO hXD
  have bODX : G.Bet O D X := bs ax mO.1
  have bODE : G.Bet O D E := bs ax (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax bX) (bs ax bODX) hXD)
  have bOXE : G.Bet O X E := bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bODX bX hXD.symm
  have bOEW : G.Bet O E W := bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 bOXE mW.1 hXE
  have hOE : O ≠ E := fun e => hOD (by rw [← e] at bODE; exact ax.h6 _ _ bODE)
  obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 D O
  let F : G.Frame := ⟨Q, O, D, bs ax bQ, hQ.symm, hOD⟩
  have bE : G.Bet Q O E := bs ax (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax bODE) bQ hOD.symm)
  have bW : G.Bet Q O W := bs ax (bet_outer_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax bOEW) (bs ax bE) hOE.symm)
  have vD := V_ray ax F (X := D) (bs ax bQ)
  have vW := V_ray ax F (X := W) bW
  have k1 := F.len_add ax bODX
  have k2 := F.len_add ax bOXE
  have k3 := F.len_add ax bOEW
  have k4 : F.len ax O D = F.len ax D X := F.len_cong ax (by cg ax (mO.2))
  have k5 : F.len ax X E = F.len ax E W := F.len_cong ax mW.2
  have k6 := F.len_pos ax hOD
  have k7 := F.len_pos ax hXE
  have cX : G.Col D E X := by cb ax bX
  have cO : G.Col D E O := by cb ax bODE
  have pX : ∀ U, G.Col D E U → G.Per U X C := fun U cU =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1 hXD.symm (by have k := c3 ax hDE cX (cll ax _ _) cU; cp ax k)
  have hts : ∀ {U}, G.Col O D U → G.Col D E U := fun k => c3 ax hOD (crr ax _ _) (by cb ax bODE) k
  refine ⟨F, F.len ax O D + F.len ax X E, F.len ax O D, ⟨by linarith, ?_, ?_, ?_, ?_⟩, k6.le,
    by linarith, by rw [vD]; exact mD⟩
  · intro U cU
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 D U
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ mO ⟨bs ax mD.1, by cg ax (mD.2)⟩
      (pX U' (half_col ax hDE (cll ax _ _) (hts cU) mU))
  · intro U cU
    obtain ⟨U', mU⟩ := reflect_exists ax.h1 ax.h2 ax.h4 E U
    rw [show 2 * (F.len ax O D + F.len ax X E) = F.len ax F.O W by
      change _ = F.len ax O W; linarith, vW]
    exact half_per ax ⟨bs ax mU.1, by cg ax (mU.2)⟩ mW ⟨bs ax mE.1, by cg ax (mE.2)⟩
      (pX U' (half_col ax hDE (crr ax _ _) (hts cU) mU))
  · rw [show 2 * (F.len ax O D + F.len ax X E) = F.len ax F.O W by
      change _ = F.len ax O W; linarith [q1, q2, k1, k2, k3, k4, k5, k7], vW]
    have g1 := half_cong ax mO ⟨bs ax mD.1, by cg ax (mD.2)⟩
    have g2 := half_cong ax mW ⟨bs ax mE.1, by cg ax (mE.2)⟩
    exact ctr ax (cong_symm ax.h1 ax.h2 g1) g2
  · have nA : ¬ G.Col D E A := fun k => nDEA (by cp ax k)
    have nB : ¬ G.Col D E B := nEDB
    have t1 := half_ts ax hDE nA (cll ax _ _) mD
    have t2 := half_ts ax hDE nB (crr ax _ _) mE
    exact os_sameline ax hDE hOD cO (cll ax _ _) (l9_8_1 t1 t2)

/-! ### Two quadrilaterals under equal summits -/

include h9 in
/-- Two sides and the angle between them, the angle given by its measure. -/
theorem sas {X Y Z X' Y' Z' : P} (n : ¬ G.Col Y X Z) (n' : ¬ G.Col Y' X' Z')
    (a : ang ax Φ X Y Z = ang ax Φ X' Y' Z') (e1 : G.Cong Y X Y' X') (e2 : G.Cong Y Z Y' Z') :
    G.Cong X Z X' Z' := by
  have k := (Φ.conga_iff_ameas_eq ax h9 n n').2 a
  exact k.2.2.2.2 X Z X' Z' (orefl ax k.1) (orefl ax k.2.1) (orefl ax k.2.2.1)
    (orefl ax k.2.2.2.1) e1 e2

/-- The quadrilateral under a summit ab: right angles at o and w, equal legs, one side. -/
structure Quad (T : Tarski P) (A O W B : P) : Prop where
  pO : T.Per A O W
  pW : T.Per O W B
  e : T.Cong O A W B
  os : T.OS O W A B

omit ax in
theorem Quad.nA {A O W B : P} (h : Quad G A O W B) : ¬ G.Col O W A := by
  obtain ⟨_, t, -⟩ := h.os; exact t.1

omit ax in
theorem Quad.nB {A O W B : P} (h : Quad G A O W B) : ¬ G.Col O W B := by
  obtain ⟨_, -, t⟩ := h.os; exact t.1

include h9 in
/-- The angles over the summit are equal. -/
theorem quad_summit {A O W B : P} (h : Quad G A O W B) :
    ¬ G.Col A O B ∧ ¬ G.Col B W A ∧ ang ax Φ W B A = ang ax Φ O A B := by
  obtain ⟨_, -, -, n1⟩ := sacc_cross ax h9 h.pO h.pW h.os
  obtain ⟨_, -, -, n2⟩ := sacc_cross ax h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pW) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pO)
    (os_symm (os_swap ax.h3 ax.h4 ax.h6 ax.h7 h.os))
  refine ⟨n1, n2, ?_⟩
  have d : G.Cong A W B O := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.pO (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pW) (by cg ax h.e) (ax.h1 _ _)
  exact ang_cong ax Φ (fun k => n2 (by cp ax k)) (by cg ax h.e) (ax.h1 _ _) (by cg ax d)

include h9 in
/-- §42 for the quadrilateral: its defect is 2R less twice the angle at a. -/
theorem quad_defect {A O W B : P} (h : Quad G A O W B) :
    qarea (defect ax Φ) A O W B = 2 - 2 * ang ax Φ O A B := by
  obtain ⟨K, b1, b2, n1⟩ := sacc_cross ax h9 h.pO h.pW h.os
  obtain ⟨-, n2, eB⟩ := quad_summit ax h9 Φ h
  have nA := h.nA
  have nB := h.nB
  have hOW := (ncne ax nA).1
  have hAK : K ≠ A := fun e => n1 (by rw [e] at b2; cb ax b2)
  have hWK : K ≠ W := fun e => nB (by rw [e] at b2; exact Or.inl b2)
  have hOK : K ≠ O := fun e => nA (by rw [e] at b1; cb ax b1)
  have hBK : K ≠ B := fun e => n2 (by rw [e] at b1; cb ax b1)
  have s1 := ang_split ax h9 Φ n1 b2 hOK hBK
  have s2 := ang_split ax h9 Φ (A := W) (B := O) (C := B) (fun k => nB (by cp ax k)) b2 hOK hBK
  have hAO := (ncne ax n1).1
  have hAB := (ncne ax n1).2.1
  have hWB := (ncne ax nB).2.2
  have t1 := ang_out ax Φ (X := O) (Y := A) (Z := W) (fun k => nA (by cp ax k))
    (orefl ax hAO.symm) (obet ax b1 hAK)
  have t2 := ang_out ax Φ (X := W) (Y := A) (Z := B) (fun k => n2 (by cp ax k))
    (obet ax b1 hAK) (orefl ax hAB.symm)
  have t3 := ang_out ax Φ (X := O) (Y := W) (Z := A) (fun k => nA (by cp ax k))
    (orefl ax hOW) (obet ax (bs ax b1) hWK)
  have t4 := ang_out ax Φ (X := A) (Y := W) (Z := B) (fun k => n2 (by cp ax k))
    (obet ax (bs ax b1) hWK) (orefl ax hWB.symm)
  have r1 := ang_right ax h9 Φ h.pO hAO hOW.symm
  have r2 := ang_right ax h9 Φ h.pW hOW hWB.symm
  have c1 := ang_comm ax Φ (X := A) (Y := W) (Z := O) (fun k => nA (by cp ax k))
  have c2 := ang_comm ax Φ (X := A) (Y := B) (Z := W) (fun k => n2 (by cp ax k))
  unfold qarea
  rw [defect_nc ax Φ (fun k => nA (by cp ax k)), defect_nc ax Φ (fun k => n2 (by cp ax k))]
  linarith [s1, s2, t1, t2, t3, t4, r1, r2, c1, c2]

include h9 in
/-- **Under equal summits with equal angles, the longer legs bound more area**: laid on the longer
legs, the shorter quadrilateral is a part of the other, and what is left has area μ(w₁xo₁) at
least. -/
theorem quad_le {μ : P → P → P → ℝ} (m : IsArea G μ) {A O W B A1 O1 W1 B1 : P} (h : Quad G A O W B)
    (h1 : Quad G A1 O1 W1 B1) (eS : G.Cong A B A1 B1) (eA : ang ax Φ O A B = ang ax Φ O1 A1 B1)
    (l : G.Le A O A1 O1) :
    qarea μ A O W B ≤ qarea μ A1 O1 W1 B1 ∧
      (qarea μ A O W B = qarea μ A1 O1 W1 B1 → G.Cong A O A1 O1) ∧
      (G.Cong A O A1 O1 → qarea μ A O W B = qarea μ A1 O1 W1 B1) := by
  obtain ⟨X, bX, eX⟩ := l
  have l' : G.Le B W B1 W1 := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨X, bX, eX⟩ (by cg ax h.e) (by cg ax h1.e)
  obtain ⟨Y, bY, eY⟩ := l'
  obtain ⟨K1, x1, x2, n1⟩ := sacc_cross ax h9 h1.pO h1.pW h1.os
  obtain ⟨K, y1, y2, n⟩ := sacc_cross ax h9 h.pO h.pW h.os
  obtain ⟨-, n1', eB1⟩ := quad_summit ax h9 Φ h1
  obtain ⟨-, n', eB⟩ := quad_summit ax h9 Φ h
  obtain ⟨Z, z1, z2⟩ := ax.h7 A1 B1 O1 X K1 bX (bs ax x2)
  have z3 : G.Bet A1 Z W1 := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax z2) x1
  obtain ⟨R, u1, u2⟩ := ax.h7 B1 A1 W1 Y Z bY z3
  obtain ⟨T, v1, v2⟩ := ax.h7 W1 X B1 Y Z (bs ax bY) z1
  have u3 : G.Bet X R B1 := bet_exch2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 z1 u2
  have v3 : G.Bet A1 T W1 := bet_exch2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 z3 v2
  have hAO := (ncne ax n).1
  have hBW := (ncne ax n').1
  have hXA : X ≠ A1 := fun e => hAO (by rw [e] at eX; exact ax.h3 _ _ _ eX)
  have hYB : Y ≠ B1 := fun e => hBW (by rw [e] at eY; exact ax.h3 _ _ _ eY)
  have hA1B1 := (ncne ax n1).2.1
  have cX : G.Col A1 X O1 := Or.inl bX
  have cY : G.Col B1 Y W1 := Or.inl bY
  have nX : ¬ G.Col A1 X B1 := fun k => n1 (c3 ax hXA.symm (cll ax _ _) cX k)
  have nY : ¬ G.Col B1 Y A1 := fun k => n1' (c3 ax hYB.symm (cll ax _ _) cY k)
  -- the smaller quadrilateral, laid on a₁b₁
  have a1 := ang_out ax Φ (X := O1) (Y := A1) (Z := B1) n1 (obet ax bX hXA) (orefl ax hA1B1.symm)
  have a2 := ang_out ax Φ (X := W1) (Y := B1) (Z := A1) n1' (obet ax bY hYB) (orefl ax hA1B1)
  have f2 : G.Cong W A Y A1 := sas ax h9 Φ n' nY (by linarith) eY (by cg ax eS)
  -- the line a₁o₁ leaves b₁w₁ on one side
  have hO1K : K1 ≠ O1 := fun e => h1.nA (by rw [e] at x1; cb ax x1)
  have hA1K : K1 ≠ A1 := fun e => n1 (by rw [e] at x2; cb ax x2)
  have nW1 : ¬ G.Col A1 O1 W1 := fun k => h1.nA (by cp ax k)
  have osW : G.OS A1 O1 W1 B1 :=
    os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nW1) (cll ax _ _) (out_symm (obet ax x1 hA1K)))
      (crr ax _ _) (obet ax x2 hO1K)
  have nXY : ¬ G.Col A1 X Y := fun k => l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8
    ⟨nW1, fun k => n1 k, Y, c3 ax hXA.symm (cll ax _ _) cX k, bs ax bY⟩ osW
  have hRX : R ≠ X := fun e => nXY (by rw [e] at u1; cb ax u1)
  have hRB : R ≠ B1 := fun e => nY (by rw [e] at u1; cb ax u1)
  have hRA : R ≠ A1 := fun e => nX (by rw [e] at u3; cb ax u3)
  have hKO : K ≠ O := fun e => h.nA (by rw [e] at y1; cb ax y1)
  have hKB : K ≠ B := fun e => n' (by rw [e] at y1; cb ax y1)
  have hKA : K ≠ A := fun e => n (by rw [e] at y2; cb ax y2)
  -- the angles oaw and xa₁y
  have g1 := ang_split ax h9 Φ n y2 hKO hKB
  have g2 := ang_split ax h9 Φ nX u3 hRX hRB
  have nOW : ¬ G.Col A O W := fun k => h.nA (by cp ax k)
  have t1 := ang_out ax Φ (X := O) (Y := A) (Z := W) nOW (orefl ax hAO.symm) (obet ax y1 hKA)
  have t2 := ang_out ax Φ (X := W) (Y := A) (Z := B) (fun k => n' (by cp ax k)) (obet ax y1 hKA)
    (orefl ax (ncne ax n).2.1.symm)
  have t3 := ang_out ax Φ (X := X) (Y := A1) (Z := Y) nXY (orefl ax hXA) (obet ax (bs ax u1) hRA)
  have t4 := ang_out ax Φ (X := Y) (Y := A1) (Z := B1) (fun k => nY (by cp ax k))
    (obet ax (bs ax u1) hRA) (orefl ax hA1B1.symm)
  have t5 := ang_cong ax Φ (X := W) (Y := A) (Z := B) (X' := Y) (Y' := A1) (Z' := B1)
    (fun k => n' (by cp ax k)) (by cg ax f2) eS (by cg ax eY)
  have f3 : G.Cong O W X Y := sas ax h9 Φ nOW nXY (by linarith) eX (by cg ax f2)
  have q1 := mcongr ax m eX (show G.Cong A W A1 Y by cg ax f2) f3
  have q2 := mcongr ax m (show G.Cong A W A1 Y by cg ax f2) eS (show G.Cong W B Y B1 by cg ax eY)
  -- the parts of the larger one
  have p1 := madd ax m W1 bX
  have p2 := madd ax m A1 (bs ax bY)
  have p3 := mquad ax m (A := A1) (B := X) (C := W1) (D := Y) v3 (bs ax v1)
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A1 O1 W1
  obtain ⟨_, _, _, _, _⟩ := m6 ax m A1 X W1
  have r1 := mnonneg m W1 X O1
  have r2 := mnonneg m X W1 Y
  have tot : qarea μ A1 O1 W1 B1 = qarea μ A O W B + μ W1 X O1 + μ X W1 Y := by
    unfold qarea
    linarith
  refine ⟨by linarith, fun e => ?_, fun e => ?_⟩
  · have z : μ W1 X O1 = 0 := by linarith [a1, a2, g1, g2, t1, t2, t3, t4, t5, q1, q2, p1, p2, p3, r1, r2, eA]
    have hX : X = O1 := by
      by_contra hne
      refine absurd z (m.pos (fun k => nW1 ?_)).ne'
      exact c3 ax hne (by cp ax cX) (crr ax _ _) (by cp ax k)
    rw [← hX]; exact eX
  · have hX : X = O1 := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (obet ax bX hXA) (ctr ax (cong_symm ax.h1 ax.h2 eX) e)
    have hY : Y = W1 := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (obet ax bY hYB)
      (ctr ax (cong_symm ax.h1 ax.h2 eY) (ctr ax (show G.Cong B W A O by cg ax h.e)
        (ctr ax e (by cg ax h1.e))))
    rw [tot, hX, hY, m.zero (crr ax _ _), m.zero (crr ax _ _)]
    ring

include h9 in
/-- **Equal summits and equal defects make equal areas** (S), for the quadrilaterals. -/
theorem quad_eq (hS : G.SPar) {μ : P → P → P → ℝ} (m : IsArea G μ) {A O W B A1 O1 W1 B1 : P}
    (h : Quad G A O W B) (h1 : Quad G A1 O1 W1 B1) (eS : G.Cong A B A1 B1)
    (eD : qarea (defect ax Φ) A O W B = qarea (defect ax Φ) A1 O1 W1 B1) :
    qarea μ A O W B = qarea μ A1 O1 W1 B1 := by
  have dA := defect_isArea ax h9 Φ hS
  have eA : ang ax Φ O A B = ang ax Φ O1 A1 B1 := by
    rw [quad_defect ax h9 Φ h, quad_defect ax h9 Φ h1] at eD
    linarith
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A O A1 O1 with l | l
  · exact (quad_le ax h9 Φ m h h1 eS eA l).2.2 ((quad_le ax h9 Φ dA h h1 eS eA l).2.1 eD)
  · have eS' := cong_symm ax.h1 ax.h2 eS
    exact ((quad_le ax h9 Φ m h1 h eS' eA.symm l).2.2
      ((quad_le ax h9 Φ dA h1 h eS' eA.symm l).2.1 eD.symm)).symm

/-! ### Triangles of equal defect have equal areas -/

section Dist

variable (F : G.Frame)

local notation "V" => LFrame.eqFoot ax F

theorem V_ne {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : V a ≠ V b := fun k => by
  have := LFrame.eqFoot_len ax F ha hab.le
  rw [k, F.len_self ax] at this
  linarith

include h9 in
theorem len_tri2 (A B C : P) : F.len ax A C ≤ F.len ax A B + F.len ax B C := by
  obtain ⟨D, bD, eD⟩ := ax.h4 A B B C
  have l := F.len_le_of_le ax (tri_ineq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 bD eD)
  rw [F.len_add ax bD, F.len_cong ax eD] at l
  exact l

include h9 in
/-- From a point a over o the points of the ray oe are the farther, the farther they are from o. -/
theorem foot_far {A : P} (pA : ∀ U, G.Col F.O F.E U → G.Per U F.O A) (nA : ¬ G.Col F.O F.E A)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : F.len ax A (V u) < F.len ax A (V v) := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have cV : ∀ x, G.Col F.O F.E (V x) := LFrame.eqFoot_col ax F
  have hAO : A ≠ F.O := (ncne ax nA).2.1.symm
  have h0v : F.O ≠ V v := by
    have := V_ne ax F (_root_.le_refl 0) (show 0 < v by linarith)
    rwa [V_zero] at this
  have huv' := V_ne ax F hu huv
  have n : ¬ G.Col (V v) A (V u) := fun k => nA (c3 ax huv' (by
    exact c3 ax F.hOE (cV u) (cV v) (cll ax _ _)) (c3 ax F.hOE (cV u) (cV v) (crr ax _ _)) (by cp ax k))
  have nv : ¬ G.Col A F.O (V v) := fun k => nA (c3 ax h0v (cll ax _ _)
    (c3 ax F.hOE (cll ax _ _) (cV v) (crr ax _ _)) (by cp ax k))
  have pv : G.Per A F.O (V v) := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pA _ (cV v))
  have l1 := right_le ax h9 Φ pv hAO h0v.symm
  have q1 := Φ.ameas_pos ax h9 (A := F.O) (B := A) (C := V v) nv
  have b0 : G.Bet F.O (V u) (V v) := by
    have := V_bet ax F (_root_.le_refl 0) hu huv.le
    rwa [V_zero] at this
  have key : ang ax Φ A (V v) (V u) < ang ax Φ A (V u) (V v) := by
    rcases eq_or_lt_of_le hu with e | l
    · rw [← e, V_zero]
      have := ang_right ax h9 Φ pv hAO h0v.symm
      simp only [ang] at *
      linarith
    · have h0u : F.O ≠ V u := by
        have := V_ne ax F (_root_.le_refl 0) l
        rwa [V_zero] at this
      have nu : ¬ G.Col A F.O (V u) := fun k => nA (c3 ax h0u (cll ax _ _)
        (c3 ax F.hOE (cll ax _ _) (cV u) (crr ax _ _)) (by cp ax k))
      have l2 := right_le ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pA _ (cV u))) hAO h0u.symm
      have q2 := Φ.ameas_pos ax h9 (A := F.O) (B := A) (C := V u) nu
      have s := Φ.ameas_supp ax h9 (A := F.O) (B := V u) (C := A) (D := V v) (fun k => nu (by cp ax k))
        b0 huv'.symm
      have c1 := ang_comm ax Φ (X := F.O) (Y := V u) (Z := A) (fun k => nu (by cp ax k))
      have o := ang_out ax Φ (X := A) (Y := V v) (Z := F.O) (fun k => nv (by cp ax k))
        (orefl ax (ncne ax n).1.symm) (obet ax (bs ax b0) huv')
      simp only [ang] at *
      linarith [l1, q1, l2, q2, s, c1, o]
  have lt := lt_of_lta ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 n (lta_of_ang ax Φ h9 (fun k => n (by cp ax k)) (fun k => n (by cp ax k)) key)
  by_contra hc
  exact lt.2 (le_antisymm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 lt.1 (F.le_of_len_le ax (not_lt.1 hc)))

include h9 in
/-- On the ray, from the point at t on, there is a point at any larger distance from a. -/
theorem foot_at {A : P} (pA : ∀ U, G.Col F.O F.E U → G.Per U F.O A) {t R : ℝ} (ht : 0 ≤ t)
    (hR : F.len ax A (V t) ≤ R) : ∃ u, t ≤ u ∧ F.len ax A (V u) = R := by
  have hR0 := F.len_nonneg ax A (V t)
  have lip : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |F.len ax A (V u) - F.len ax A (V v)| ≤ v - u := by
    intro u v hu huv
    have a := len_tri2 ax h9 F A (V u) (V v)
    have b := len_tri2 ax h9 F A (V v) (V u)
    rw [F.len_comm ax (V v) (V u)] at b
    rw [LFrame.eqFoot_len ax F hu huv] at a b
    rw [abs_le]
    constructor <;> linarith
  have cont : ContinuousOn (fun u => F.len ax A (V u)) (Set.Icc t (t + R)) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    rcases _root_.le_total a b with h | h
    · have := lip (_root_.le_trans ht ha.1) h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hab
      linarith
    · have := lip (_root_.le_trans ht hb.1) h
      rw [abs_of_nonneg (by linarith)] at hab
      rw [abs_sub_comm]
      linarith
  have far : R ≤ F.len ax A (V (t + R)) := by
    have l := F.len_le_of_le ax (per_le ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (pA _ (LFrame.eqFoot_col ax F (t + R))))
    rw [F.len_comm ax (V (t + R)) F.O, (LFrame.eqFoot_spec ax F (show 0 ≤ t + R by linarith)).2,
      F.len_comm ax (V (t + R)) A] at l
    linarith
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by linarith [hR0] : t ≤ t + R) cont ⟨hR, far⟩
  exact ⟨u, hu.1, e⟩

end Dist

/-- The quadrilateral that stands under the summit ab. -/
theorem over_quad {F : G.Frame} {s : ℝ} {A B : P} (h : Over ax F s A B) :
    Quad G A F.O (LFrame.eqFoot ax F (2 * s)) B := by
  obtain ⟨hs, pA, pB, e, os⟩ := h
  have cV : ∀ x, G.Col F.O F.E (LFrame.eqFoot ax F x) := LFrame.eqFoot_col ax F
  have hOW : F.O ≠ LFrame.eqFoot ax F (2 * s) := by
    have := V_ne ax F (_root_.le_refl 0) (show 0 < 2 * s by linarith)
    rwa [V_zero] at this
  exact ⟨per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pA _ (cV _)), pB _ (cll ax _ _), e,
    os_sameline ax F.hOE hOW (cll ax _ _) (cV _) os⟩

include h9 in
/-- The area of a triangle on its longest side is that of its quadrilateral, for all areas at once. -/
theorem midline_area {A B C : P} (n : ¬ G.Col A B C) (l1 : G.Le A C A B) (l2 : G.Le B C B A) :
    ∃ O W, Quad G A O W B ∧ ∀ μ, IsArea G μ → μ A B C = qarea μ A O W B := by
  obtain ⟨F, s, t, h, ht, hts, mC⟩ := midline ax h9 n l1 l2
  exact ⟨_, _, over_quad ax h, fun μ m => slide ax h9 F m h 0 ht (by push_cast; linarith) mC⟩

include h9 in
/-- **Changing the longest side** (§41, where the circle of radius df about a cuts the line gs): a triangle whose sides are ab ≥ ac ≥ bc has the same area
as one with a side equal to any given a₁b₁ ≥ ab, and that side is its longest. -/
theorem change_side {A B C A1 B1 : P} (n : ¬ G.Col A B C) (l1 : G.Le A C A B) (l2 : G.Le B C A C)
    (l : G.Le A B A1 B1) :
    ∃ C2, ¬ G.Col A C2 B ∧ G.Cong A C2 A1 B1 ∧ G.Le A B A C2 ∧ G.Le C2 B C2 A ∧
      ∀ μ, IsArea G μ → μ A B C = μ A C2 B := by
  have l2' : G.Le B C B A := le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l2 l1) (cong_refl ax.h1 ax.h2 _ _) (ax.h1 _ _)
  obtain ⟨F, s, t, h, ht, hts, mC⟩ := midline ax h9 n l1 l2'
  obtain ⟨hs, pA, pB, e, os⟩ := id h
  have cV : ∀ x, G.Col F.O F.E (LFrame.eqFoot ax F x) := LFrame.eqFoot_col ax F
  obtain ⟨nA, nB⟩ : ¬ G.Col F.O F.E A ∧ ¬ G.Col F.O F.E B := by
    obtain ⟨_, t1, t2⟩ := os; exact ⟨t1.1, t2.1⟩
  -- the distance of b from the point at u + s is that of a from the point at |u - s|
  have dB : ∀ {u : ℝ}, 0 ≤ u → F.len ax B (LFrame.eqFoot ax F (u + s)) =
      F.len ax A (LFrame.eqFoot ax F |u - s|) := by
    intro u hu
    apply F.len_cong ax
    have e0 : G.Cong (LFrame.eqFoot ax F (2 * s)) (LFrame.eqFoot ax F (u + s)) F.O
        (LFrame.eqFoot ax F |u - s|) := by
      rw [F.cong_iff_len_eq ax, (LFrame.eqFoot_spec ax F (abs_nonneg _)).2]
      rcases _root_.le_total u s with q | q
      · rw [F.len_comm ax, LFrame.eqFoot_len ax F (by linarith) (by linarith), abs_sub_comm,
          abs_of_nonneg (by linarith)]
        ring
      · rw [LFrame.eqFoot_len ax F (by linarith) (by linarith), abs_of_nonneg (by linarith)]
        ring
    exact l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pB _ (cV _))) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pA _ (cV _))) (by cg ax e) e0
  have dbl : ∀ {M X Y : P}, G.Midpoint M X Y → F.len ax X Y = 2 * F.len ax X M := by
    intro M X Y mM
    rw [F.len_add ax mM.1, ← F.len_cong ax mM.2]
    ring
  have mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      F.len ax A (LFrame.eqFoot ax F u) ≤ F.len ax A (LFrame.eqFoot ax F v) := by
    intro u v hu huv
    rcases eq_or_lt_of_le huv with e | l
    · rw [e]
    · exact (foot_far ax h9 F pA nA hu l).le
  have mB := slide_mid ax h9 F h ht mC
  have hhalf : s - t ≤ t := by
    by_contra hc
    have g := foot_far ax h9 F pA nA ht (not_le.1 hc)
    have g1 := F.len_le_of_le ax l2
    rw [dbl mB, dbl mC, dB ht, abs_sub_comm, abs_of_nonneg (by linarith)] at g1
    linarith [g]
  obtain ⟨u, htu, hu⟩ := foot_at ax h9 F pA (R := F.len ax A1 B1 / 2) ht (by
    have g1 := F.len_le_of_le ax (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l1 l)
    rw [dbl mC] at g1
    linarith)
  obtain ⟨C2, m2⟩ := reflect_exists ax.h1 ax.h2 ax.h4 (LFrame.eqFoot ax F u) A
  have m2B := slide_mid ax h9 F h (_root_.le_trans ht htu) m2
  have e2 : G.Cong A C2 A1 B1 := by
    rw [F.cong_iff_len_eq ax, dbl m2, hu]
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt (u / s)
  have hN' : u ≤ (N + 1) * s := by
    rw [div_lt_iff₀ hs] at hN
    linarith
  have ar : ∀ μ, IsArea G μ → μ A B C = μ A C2 B := fun μ m => by
    rw [mflip ax m A C2 B, slide ax h9 F m h N (_root_.le_trans ht htu) hN' m2,
      slide ax h9 F m h 0 ht (by push_cast; linarith) mC]
  refine ⟨C2, fun k => ?_, e2, le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (cong_refl ax.h1 ax.h2 _ _) (cong_symm ax.h1 ax.h2 e2), ?_, ar⟩
  · have hAC : A ≠ C2 := fun k => nA (by rw [← k] at m2; have := ax.h6 _ _ m2.1; rw [this]; exact cV u)
    have cu : G.Col A C2 (LFrame.eqFoot ax F u) := by cb ax m2.1
    have cu' : G.Col A C2 (LFrame.eqFoot ax F (u + s)) := by
      have hBC : B ≠ C2 := fun k => nB (by
        rw [← k] at m2B; have := ax.h6 _ _ m2B.1; rw [this]; exact cV (u + s))
      exact c3 ax hBC (by cp ax k) (crr ax _ _) (by cb ax m2B.1)
    have hne := V_ne ax F (_root_.le_trans ht htu) (show u < u + s by linarith)
    exact nA (c3 ax hne (c3 ax F.hOE (cV u) (cV (u + s)) (cll ax _ _))
      (c3 ax F.hOE (cV u) (cV (u + s)) (crr ax _ _)) (c3 ax hAC cu cu' (cll ax _ _)))
  · apply F.le_of_len_le ax
    rw [F.len_comm ax C2 B, F.len_comm ax C2 A, dbl m2B, dbl m2, dB (_root_.le_trans ht htu)]
    have := mono (abs_nonneg (u - s)) (show |u - s| ≤ u by
      rw [abs_le]; constructor <;> linarith)
    linarith [hhalf]

/-- The vertices of a triangle can be named so that ab ≥ ac ≥ bc; no area sees the difference. -/
theorem sorted {A B C : P} (n : ¬ G.Col A B C) :
    ∃ A' B' C', ¬ G.Col A' B' C' ∧ G.Le A' C' A' B' ∧ G.Le B' C' A' C' ∧
      ∀ μ, IsArea G μ → μ A B C = μ A' B' C' := by
  have fl : ∀ {X Y Z W : P}, G.Le X Y Z W → G.Le Y X Z W ∧ G.Le X Y W Z ∧ G.Le Y X W Z := fun l =>
    ⟨le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (ax.h1 _ _) (cong_refl ax.h1 ax.h2 _ _), le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (cong_refl ax.h1 ax.h2 _ _) (ax.h1 _ _),
      le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l (ax.h1 _ _) (ax.h1 _ _)⟩
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B A C with a | a
  · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C B C with b | b
    · -- ab ≤ ac ≤ bc : c b a
      refine ⟨C, B, A, fun k => n (by cp ax k), (fl b).2.2, (fl a).2.2, fun μ m => ?_⟩
      exact (m6 ax m A B C).2.2.2.2.symm
    · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B B C with c | c
      · -- ab ≤ bc ≤ ac : c a b
        refine ⟨C, A, B, fun k => n (by cp ax k), (fl b).2.2, (fl c).2.1, fun μ m => ?_⟩
        exact (m6 ax m A B C).2.2.1.symm
      · -- bc ≤ ab ≤ ac : a c b
        refine ⟨A, C, B, fun k => n (by cp ax k), a, (fl c).1, fun μ m => ?_⟩
        exact (m6 ax m A B C).2.2.2.1.symm
  · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B B C with b | b
    · -- ac ≤ ab ≤ bc : b c a
      refine ⟨B, C, A, fun k => n (by cp ax k), (fl b).1, (fl a).2.2, fun μ m => ?_⟩
      exact (m6 ax m A B C).2.1.symm
    · rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A C B C with c | c
      · -- ac ≤ bc ≤ ab : b a c
        refine ⟨B, A, C, fun k => n (by cp ax k), (fl b).2.1, c, fun μ m => ?_⟩
        exact (m6 ax m A B C).1.symm
      · exact ⟨A, B, C, n, a, c, fun _ _ => rfl⟩

include h9 in
/-- **Triangles of equal defect have equal areas** (S), whatever the area: the converse of §41. -/
theorem equal_area (hS : G.SPar) {μ : P → P → P → ℝ} (m : IsArea G μ) {A B C A1 B1 C1 : P}
    (n : ¬ G.Col A B C) (n1 : ¬ G.Col A1 B1 C1)
    (eD : defect ax Φ A B C = defect ax Φ A1 B1 C1) : μ A B C = μ A1 B1 C1 := by
  have dA := defect_isArea ax h9 Φ hS
  have key : ∀ {A B C A1 B1 C1 : P}, ¬ G.Col A B C → ¬ G.Col A1 B1 C1 →
      G.Le A C A B → G.Le B C A C → G.Le A1 C1 A1 B1 → G.Le B1 C1 A1 C1 → G.Le A B A1 B1 →
      defect ax Φ A B C = defect ax Φ A1 B1 C1 → μ A B C = μ A1 B1 C1 := by
    intro A B C A1 B1 C1 n n1 l1 l2 l3 l4 l eD
    obtain ⟨C2, n2, e2, l5, l6, ar⟩ := change_side ax h9 n l1 l2 l
    obtain ⟨O, W, q, aq⟩ := midline_area ax h9 n2 l5 l6
    obtain ⟨O1, W1, q1, aq1⟩ := midline_area ax h9 n1 l3
      (le_cong ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (le_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 l4 l3) (cong_refl ax.h1 ax.h2 _ _) (ax.h1 _ _))
    rw [ar μ m, aq μ m, aq1 μ m]
    exact quad_eq ax h9 Φ hS m q q1 e2 (by
      rw [← aq _ dA, ← aq1 _ dA, ← ar _ dA]; exact eD)
  obtain ⟨X, Y, Z, k, l1, l2, e⟩ := sorted ax n
  obtain ⟨X1, Y1, Z1, k1, l3, l4, e1⟩ := sorted ax n1
  rw [e _ dA, e1 _ dA] at eD
  rw [e μ m, e1 μ m]
  rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 X Y X1 Y1 with l | l
  · exact key k k1 l1 l2 l3 l4 l eD
  · exact (key k1 k l3 l4 l1 l2 l eD.symm).symm

/-! ### Cutting a right triangle at a given defect -/

include h9 in
/-- **A right triangle with a given leg and a given acute angle opposite to it** (S or Σ): on the
ray ho there is a d with angle adh = w, for every w between 0 and R. -/
theorem right_with_angle {A H O : P} (n : ¬ G.Col A H O) (p : G.Per A H O) {w : ℝ} (hw0 : 0 < w)
    (hw : w < 1) : ∃ D, G.Out H D O ∧ ang ax Φ A D H = w := by
  obtain ⟨Z, nZ, eZ⟩ := Φ.ameas_surj ax h9 hw0 (by linarith [hw])
  have hAH := (ncne ax n).1
  have hHO := (ncne ax n).2.2
  have ac := acute_of_ang ax Φ h9 (A := Φ.A0) (B := Φ.O) (C := Z) nZ (by simp only [ang]; linarith)
  have nZ' : ¬ G.Col Φ.O Z Φ.A0 := fun k => nZ (by cp ax k)
  obtain ⟨X, Q, oX, cQ, pQ, eQ⟩ := ray_at_height ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (S1 := H) (S2 := A) nZ' ac hAH.symm
  obtain ⟨Q1, oQ1, cQ1, pQ1, nX⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nZ' ac oX
  have hQ : Q = Q1 := foot_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cQ pQ cQ1 pQ1
  rw [← hQ] at oQ1
  obtain ⟨D, oD, eD⟩ := LFrame.ray_pt ax hHO.symm oQ1.1.symm
  have cD : G.Col H O D := by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD; cp ax this
  have pD : G.Per A H D :=
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hHO.symm (by cp ax cD))
  have pY : G.Per X Q Φ.O := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pQ Φ.O (cll ax _ _))
  have e := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pD pY (by cg ax eQ) (by cg ax eD)
  have nD : ¬ G.Col D A H := fun k => n (c3 ax oD.1.symm (by cp ax k) (cll ax _ _) (by cp ax cD))
  refine ⟨D, oD, ?_⟩
  rw [ang_cong ax Φ (X := A) (Y := D) (Z := H) (X' := X) (Y' := Φ.O) (Z' := Q) nD (by cg ax e) (by cg ax eD) (by cg ax eQ),
    ← eZ]
  exact (ang_out ax Φ (X := Φ.A0) (Y := Φ.O) (Z := Z) nZ oX oQ1).symm

/-- Moving the point d of the leg ho changes the defect of ahd at most as much as the angle at d. -/
theorem defect_lip (h9 : G.A9) (hS : G.SPar) {A H O D D' : P} (n : ¬ G.Col A H O) (p : G.Per A H O)
    (o : G.Out H D O) (o' : G.Out H D' O) (b : G.Bet H D D') :
    defect ax Φ A H D ≤ defect ax Φ A H D' ∧
      defect ax Φ A H D' - defect ax Φ A H D ≤ ang ax Φ A D H - ang ax Φ A D' H ∧
      (ang ax Φ A D' H = ang ax Φ A D H → D = D') := by
  have hHO := (ncne ax n).2.2
  have cc : ∀ {X : P}, G.Out H X O → G.Col H O X := fun o => by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this
  have nn : ∀ {X : P}, G.Out H X O → ¬ G.Col A H X := fun {X} o k => n (by
    have := c3 ax o.1.symm (by cp ax k : G.Col H X A) (cll ax _ _) (by have := cc o; cp ax this)
    exact this)
  have pp : ∀ {X : P}, G.Out H X O → G.Per A H X := fun {X} o =>
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hHO.symm (by have := cc o; cp ax this))
  have d1 := (defect_right ax h9 Φ hS (nn o) (pp o)).1
  have d2 := (defect_right ax h9 Φ hS (nn o') (pp o')).1
  by_cases e : D = D'
  · subst e; exact ⟨_root_.le_refl _, by linarith, fun _ => rfl⟩
  have s := defect_add ax h9 Φ (nn o') b o.1 e
  have nD : ¬ G.Col A D D' := fun k => nn o' (c3 ax e (by cp ax k) (by cb ax b) (crr ax _ _))
  have q := defect_pos ax h9 Φ hS nD
  have a := ang_split ax h9 Φ (nn o') b o.1 e
  have q2 := Φ.ameas_pos ax h9 (A := D) (B := A) (C := D') nD
  simp only [ang] at a d1 d2 ⊢
  exact ⟨by linarith, by linarith, fun h => by linarith [s, q, q2]⟩

include h9 in
/-- **A cut of given defect** (S): in the right triangle aho every value below the defect is the
defect of some ahd, d inside ho. -/
theorem cut_at (hS : G.SPar) {A H O : P} (n : ¬ G.Col A H O) (p : G.Per A H O) {y : ℝ} (hy : 0 < y)
    (hyx : y < defect ax Φ A H O) :
    ∃ D, G.Bet H D O ∧ D ≠ H ∧ D ≠ O ∧ defect ax Φ A H D = y := by
  have hAH := (ncne ax n).1
  have hHO := (ncne ax n).2.2
  have oO : G.Out H O O := orefl ax hHO.symm
  have good : ∀ {w : ℝ}, 0 < w → w < 1 → ∃ D, G.Out H D O ∧ ang ax Φ A D H = w :=
    fun a b => right_with_angle ax h9 Φ n p a b
  -- the comparison of two points of the ray
  have cmp : ∀ {D D' : P}, G.Out H D O → G.Out H D' O → ang ax Φ A D' H ≤ ang ax Φ A D H →
      G.Bet H D D' := by
    intro D D' o o' l
    rcases (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o (out_symm o')).2.2 with b | b
    · exact b
    · have t := defect_lip ax Φ h9 hS n p o' o b
      have e := t.2.2 (_root_.le_antisymm (by linarith [t.1, t.2.1]) l)
      rw [e]; exact betr ax _ _
  classical
  let f : ℝ → ℝ := fun w => if h : 0 < w ∧ w < 1 then
    defect ax Φ A H (Classical.choose (good h.1 h.2)) else 0
  have fval : ∀ {w : ℝ} (h0 : 0 < w) (h1 : w < 1), ∃ D, G.Out H D O ∧ ang ax Φ A D H = w ∧
      f w = defect ax Φ A H D := by
    intro w h0 h1
    have s := Classical.choose_spec (good h0 h1)
    refine ⟨_, s.1, s.2, ?_⟩
    change (if h : 0 < w ∧ w < 1 then _ else _) = _
    split
    · rfl
    · rename_i h
      exact absurd ⟨h0, h1⟩ h
  have pO : G.Per O H A := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have nHO : ¬ G.Col O A H := fun k => n (by cp ax k)
  have w0 : 0 < ang ax Φ A O H := Φ.ameas_pos ax h9 nHO
  have w1 : ang ax Φ A O H < 1 := by
    have := right_lt ax h9 Φ hS p hAH hHO.symm
    have := Φ.ameas_nonneg ax H A O
    simp only [ang] at *
    linarith
  have nn : ∀ {X : P}, G.Out H X O → ¬ G.Col A H X := fun {X} o k => n (by
    have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact c3 ax o.1.symm (by cp ax k : G.Col H X A) (cll ax _ _) (by cp ax cX))
  have pp : ∀ {X : P}, G.Out H X O → G.Per A H X := fun {X} o =>
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pO hHO.symm (by
      have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this))
  have f1 : f 1 = 0 := by
    change (if h : 0 < (1:ℝ) ∧ (1:ℝ) < 1 then _ else _) = _
    split
    · rename_i h; exact absurd h.2 (lt_irrefl _)
    · rfl
  have lip : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ≤ 1 → f v ≤ f u ∧ f u - f v ≤ v - u := by
    intro u v hu huv hv
    rcases eq_or_lt_of_le hv with e | l
    · rw [e, f1]
      rcases eq_or_lt_of_le (_root_.le_trans huv hv) with e' | l'
      · rw [e', f1]; constructor <;> linarith
      · obtain ⟨D, oD, aD, fD⟩ := fval hu l'
        have d := defect_right ax h9 Φ hS (nn oD) (pp oD)
        have q := Φ.ameas_nonneg ax H A D
        rw [fD]
        simp only [ang] at *
        constructor <;> linarith [d.1, d.2, q]
    · obtain ⟨D, oD, aD, fD⟩ := fval hu (by linarith)
      obtain ⟨D', oD', aD', fD'⟩ := fval (lt_of_lt_of_le hu huv) l
      have t := defect_lip ax Φ h9 hS n p oD' oD (cmp oD' oD (by rw [aD, aD']; exact huv))
      rw [fD, fD']
      constructor <;> linarith [t.1, t.2.1]
  have cont : ContinuousOn f (Set.Icc (ang ax Φ A O H) 1) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    rcases _root_.le_total a b with h | h
    · have t := lip (lt_of_lt_of_le w0 ha.1) h hb.2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hab
      rw [abs_of_nonneg (by linarith [t.1])]
      linarith [t.2]
    · have t := lip (lt_of_lt_of_le w0 hb.1) h ha.2
      rw [abs_of_nonneg (by linarith)] at hab
      rw [abs_sub_comm, abs_of_nonneg (by linarith [t.1])]
      linarith [t.2]
  have f0 : f (ang ax Φ A O H) = defect ax Φ A H O := by
    obtain ⟨D, oD, aD, fD⟩ := fval w0 w1
    have b1 := cmp oD oO (by rw [aD])
    have t := defect_lip ax Φ h9 hS n p oD oO b1
    rw [fD, t.2.2 aD.symm]
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc' w1.le cont
    (show y ∈ Set.Icc (f 1) (f (ang ax Φ A O H)) by rw [f1, f0]; exact ⟨hy.le, hyx.le⟩)
  have hw1 : w < 1 := by
    rcases eq_or_lt_of_le hw.2 with e' | l
    · rw [e', f1] at e; linarith
    · exact l
  obtain ⟨D, oD, aD, fD⟩ := fval (lt_of_lt_of_le w0 hw.1) hw1
  refine ⟨D, cmp oD oO (by rw [aD]; exact hw.1), oD.1, fun k => ?_, by rw [← fD]; exact e⟩
  rw [k, e] at fD
  linarith

omit ax in
/-- A positive additive function on (0, x] is linear. -/
theorem additive_linear {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hp : ∀ y, 0 < y → y ≤ x → 0 < h y)
    (ha : ∀ y z, 0 < y → 0 < z → y + z ≤ x → h (y + z) = h y + h z) {y : ℝ} (hy : 0 < y)
    (hyx : y ≤ x) : h y = y * (h x / x) := by
  have mul : ∀ (n : ℕ) (z : ℝ), 0 < z → (n + 1 : ℝ) * z ≤ x → h ((n + 1 : ℝ) * z) = (n + 1 : ℝ) * h z := by
    intro n
    induction n with
    | zero => intro z _ _; simp
    | succ n ih =>
      intro z hz l
      push_cast at l ⊢
      rw [show ((n:ℝ) + 1 + 1) * z = (n + 1) * z + z by ring, ha _ _ (by positivity) hz (by linarith),
        ih z hz (by linarith)]
      ring
  by_contra hne
  have hd : 0 < |h y - y * (h x / x)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (h x / |h y - y * (h x / x)|)
  have hN1 : h x < (N + 1) * |h y - y * (h x / x)| := by
    rw [div_lt_iff₀ hd] at hN
    linarith
  have hNp : (0:ℝ) < N + 1 := by positivity
  set z := x / (N + 1) with hz
  have hz0 : 0 < z := div_pos hx hNp
  have hzx : (N + 1 : ℝ) * z = x := by rw [hz]; field_simp
  have e1 : h x = (N + 1) * h z := by
    have := mul N z hz0 hzx.le
    rwa [hzx] at this
  have hzle : z ≤ x := by
    rw [← hzx]
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hhz := hp z hz0 hzle
  -- m steps of z in y
  have fl1 := Nat.floor_le (show 0 ≤ y / z by positivity)
  have fl2 := Nat.lt_floor_add_one (y / z)
  rw [le_div_iff₀ hz0] at fl1
  rw [div_lt_iff₀ hz0] at fl2
  have small : ∀ r, 0 < r → r < z → h r < h z := by
    intro r hr hrz
    have := ha r (z - r) hr (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    linarith [hp (z - r) (by linarith) (by linarith)]
  have bounds : (⌊y / z⌋₊ : ℝ) * h z ≤ h y ∧ h y ≤ (⌊y / z⌋₊ + 1 : ℝ) * h z := by
    rcases hm : ⌊y / z⌋₊ with _ | k
    · rw [hm] at fl2
      push_cast at fl2 ⊢
      have := small y hy (by linarith)
      have := hp y hy hyx
      constructor <;> linarith
    · rw [hm] at fl1 fl2
      push_cast at fl1 fl2 ⊢
      have hk := mul k z hz0 (by linarith)
      rcases eq_or_lt_of_le fl1 with e | l
      · rw [← e, hk]; constructor <;> linarith
      · have hkz : 0 < ((k:ℝ) + 1) * z := by positivity
        have s := ha (((k:ℝ) + 1) * z) (y - ((k:ℝ) + 1) * z) hkz (by linarith) (by linarith)
        rw [add_sub_cancel, hk] at s
        have := small (y - ((k:ℝ) + 1) * z) (by linarith) (by linarith)
        have := hp (y - ((k:ℝ) + 1) * z) (by linarith) (by linarith)
        constructor <;> linarith
  have e2 : y * (h x / x) = y / z * h z := by
    rw [e1, ← hzx]; field_simp
  have b1 : (⌊y / z⌋₊ : ℝ) ≤ y / z := by rw [le_div_iff₀ hz0]; exact fl1
  have b2 : y / z ≤ (⌊y / z⌋₊ + 1 : ℝ) := by rw [div_le_iff₀ hz0]; exact fl2.le
  have b3 := mul_le_mul_of_nonneg_right b1 hhz.le
  have b4 := mul_le_mul_of_nonneg_right b2 hhz.le
  have : |h y - y * (h x / x)| ≤ h z := by
    rw [e2, abs_le]
    constructor <;> linarith [bounds.1, bounds.2]
  have := mul_le_mul_of_nonneg_left this hNp.le
  linarith [hN1, b3, b4]

include h9 in
/-- **§42.**  In S every area is a fixed multiple of the defect: whatever function of the triangles
is positive, equal on congruent triangles and additive, there is a k with
area = k (2R − angle sum). -/
theorem bolyai_42 (hS : G.SPar) {μ : P → P → P → ℝ} (m : IsArea G μ) :
    ∃ k : ℝ, 0 < k ∧ ∀ A B C : P, μ A B C = k * defect ax Φ A B C := by
  have dA := defect_isArea ax h9 Φ hS
  -- within one right triangle
  have one : ∀ {A H O X Y Z : P}, ¬ G.Col A H O → G.Per A H O → ¬ G.Col X Y Z →
      defect ax Φ X Y Z ≤ defect ax Φ A H O →
      μ X Y Z = defect ax Φ X Y Z * (μ A H O / defect ax Φ A H O) := by
    intro A H O X Y Z n p n' l
    classical
    set x := defect ax Φ A H O with hx
    let h : ℝ → ℝ := fun y => if q : ∃ T : P × P × P, ¬ G.Col T.1 T.2.1 T.2.2 ∧
      defect ax Φ T.1 T.2.1 T.2.2 = y then
        μ (Classical.choose q).1 (Classical.choose q).2.1 (Classical.choose q).2.2 else 0
    have hv : ∀ {A B C : P}, ¬ G.Col A B C → h (defect ax Φ A B C) = μ A B C := by
      intro A B C k
      have q : ∃ T : P × P × P, ¬ G.Col T.1 T.2.1 T.2.2 ∧
          defect ax Φ T.1 T.2.1 T.2.2 = defect ax Φ A B C := ⟨(A, B, C), k, rfl⟩
      change (if q : _ then _ else _) = _
      split
      · rename_i q'
        exact equal_area ax h9 Φ hS m (Classical.choose_spec q').1 k (Classical.choose_spec q').2
      · rename_i q'
        exact absurd q q'
    have pt : ∀ y, 0 < y → y ≤ x → ∃ D, G.Bet H D O ∧ ¬ G.Col A H D ∧ G.Per A H D ∧
        defect ax Φ A H D = y := by
      intro y hy hyx
      rcases eq_or_lt_of_le hyx with e | l
      · exact ⟨O, betr ax _ _, n, p, e.symm⟩
      · obtain ⟨D, b, h1, -, e⟩ := cut_at ax h9 Φ hS n p hy l
        have cD : G.Col H D O := Or.inl b
        exact ⟨D, b, fun k => n (c3 ax h1.symm (by cp ax k) (cll ax _ _) cD),
          per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) (ncne ax n).2.2.symm (by cp ax cD)), e⟩
    have lin := additive_linear (h := h) (dA.pos n)
      (fun y hy hyx => by
        obtain ⟨D, -, nD, -, e⟩ := pt y hy hyx
        rw [← e, hv nD]
        exact m.pos nD)
      (fun y z hy hz hyz => by
        obtain ⟨D, -, nD, pD, e⟩ := pt (y + z) (by linarith) hyz
        obtain ⟨D1, b, h1, h2, e1⟩ := cut_at ax h9 Φ hS nD pD hy (by linarith)
        have cD : G.Col H D1 D := Or.inl b
        have n1 : ¬ G.Col A H D1 := fun k => nD (c3 ax h1.symm (by cp ax k) (cll ax _ _) cD)
        have n2 : ¬ G.Col A D1 D := fun k => nD (c3 ax h2 (by cp ax k) (by cp ax cD) (crr ax _ _))
        have a1 := dA.add nD b h1 h2
        have a2 := m.add nD b h1 h2
        have e2 : defect ax Φ A D1 D = z := by linarith [a1]
        rw [← hv nD, ← hv n1, ← hv n2, e, e1, e2] at a2
        exact a2) (dA.pos n') l
    rw [hv n', hv n] at lin
    exact lin
  -- a right triangle to compare with
  have n0 : ¬ G.Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp ax k)
  have d0 := dA.pos n0
  refine ⟨μ Φ.A0 Φ.O Φ.E0 / defect ax Φ Φ.A0 Φ.O Φ.E0, div_pos (m.pos n0) d0, ?_⟩
  have right : ∀ {A H O : P}, ¬ G.Col A H O → G.Per A H O →
      μ A H O = μ Φ.A0 Φ.O Φ.E0 / defect ax Φ Φ.A0 Φ.O Φ.E0 * defect ax Φ A H O := by
    intro A H O n p
    rcases _root_.le_total (defect ax Φ A H O) (defect ax Φ Φ.A0 Φ.O Φ.E0) with l | l
    · rw [one n0 Φ.per n l]; ring
    · have t := one n p n0 l
      have d := dA.pos n
      rw [t]; field_simp [d.ne']
  have two : ∀ {A B C : P}, ¬ G.Col A B C → ang ax Φ A B C < 1 → ang ax Φ A C B < 1 →
      μ A B C = μ Φ.A0 Φ.O Φ.E0 / defect ax Φ Φ.A0 Φ.O Φ.E0 * defect ax Φ A B C := by
    intro A B C n l1 l2
    obtain ⟨F, b, hB, hC, p1, p2⟩ := altitude ax h9 Φ n l1 l2
    have n1 : ¬ G.Col A F B := fun k => n (c3 ax hB.symm (by cp ax k) (cll ax _ _) (by cb ax b))
    have n2 : ¬ G.Col A F C := fun k => n (c3 ax hC (by cp ax k) (by cb ax b) (crr ax _ _))
    rw [m.add n b hB hC, dA.add n b hB hC, mflip ax m A B F, mflip ax dA A B F,
      right n1 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1), right n2 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p2)]
    ring
  intro A B C
  by_cases n : G.Col A B C
  · rw [m.zero n, dA.zero n, mul_zero]
  have t1 := ang_two ax h9 Φ n
  have t2 := ang_two ax h9 Φ (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
  have t3 := ang_two ax h9 Φ (A := C) (B := A) (C := B) (fun k => n (by cp ax k))
  have e1 := ang_comm ax Φ (X := A) (Y := C) (Z := B) (fun k => n (by cp ax k))
  have e2 := ang_comm ax Φ (X := A) (Y := B) (Z := C) (fun k => n (by cp ax k))
  have e3 := ang_comm ax Φ (X := B) (Y := A) (Z := C) n
  by_cases l1 : ang ax Φ A B C < 1
  · by_cases l2 : ang ax Φ A C B < 1
    · exact two n l1 l2
    · rw [mrot2 ax m A B C, mrot2 ax dA A B C]
      exact two (fun k => n (by cp ax k)) (by linarith) (by linarith)
  · rw [mrot ax m A B C, mrot ax dA A B C]
    exact two (fun k => n (by cp ax k)) (by linarith) (by linarith [t1, t2, t3, e3])

include h9 in
/-- **§41**, with its converse: in S two triangles have equal areas exactly when they have equal defects, and the
areas of all triangles stay below the bound 2k. -/
theorem bolyai_42_iff (hS : G.SPar) {μ : P → P → P → ℝ} (m : IsArea G μ) :
    (∀ A B C A' B' C' : P, μ A B C = μ A' B' C' ↔ defect ax Φ A B C = defect ax Φ A' B' C') ∧
      ∃ K : ℝ, ∀ A B C : P, μ A B C < K := by
  obtain ⟨k, hk, e⟩ := bolyai_42 ax h9 Φ hS m
  refine ⟨fun A B C A' B' C' => ?_, 2 * k, fun A B C => ?_⟩
  · rw [e, e]
    exact mul_right_inj' hk.ne'
  · rw [e]
    by_cases n : G.Col A B C
    · rw [(defect_isArea ax h9 Φ hS).zero n]
      linarith
    · have a1 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) n
      have a2 := Φ.ameas_nonneg ax A B C
      have a3 := Φ.ameas_nonneg ax A C B
      rw [defect_nc ax Φ n]
      simp only [ang]
      nlinarith [a1, a2, a3]

end Area

end Tarski
end Bolyai.Absolute

open Bolyai.Absolute.Tarski in
#print axioms right_lt
open Bolyai.Absolute.Tarski in
#print axioms defect_isArea
open Bolyai.Absolute.Tarski in
#print axioms equal_area
open Bolyai.Absolute.Tarski in
#print axioms bolyai_42
open Bolyai.Absolute.Tarski in
#print axioms bolyai_42_iff
