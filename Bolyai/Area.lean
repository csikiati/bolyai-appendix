import Bolyai.Measure

/-!
# Area from its properties (Bolyai §39–§43 and §32.IV)

Bolyai never defines area; he uses that congruent figures are equal and that a whole is the sum of
its parts.  Here an **area** is any function on the triangles of a plane with these properties
(`IsArea`).  In S the angle defect is one (`defect_isArea`).

**Status.**  Complete through §43 for triangles and circles in the plane.
* `right_lt`, `defect_pos`: in S every triangle has angle sum < 2R (from §14, without lengths).
* `defect_isArea`: the defect 2R − s is an area.
* `mshear`, `mslab`, `slide` (§39–§40): a triangle keeps its area when its vertex moves so that the
  midline stays on its line; that area is the one of the quadrilateral under the base.
* `equal_area` (converse of §41): triangles of equal defect have equal areas, for every area.
* `bolyai_42`: every area is k · defect.
* `bolyai_42_iff` (§41 and its converse): equal areas ⇔ equal defects; the areas of all triangles
  have a common bound.
* `trig_sin`, `trig_defect`: the sine of §25 is the sine of the measured angle; in a right triangle
  sin z = sinh a · sinh b : (1 + cosh a · cosh b), z the defect in radians.
* `LFrame.bolyai_43`: if small right triangles are flat (area : ½xy → 1), then area = z · i².
* `disc_area`, `tri_near`, `circle_squared`, `LFrame.bolyai_43_circle` (§32.IV, end of §43): the
  circle of radius r, between its inscribed and circumscribed polygons, is
  πi²(e^{r/i} − 2 + e^{−r/i}); triangles tend to πi²; eight triangles with angles R, ½R, ¼R are
  equal to a circle.

The plane geometry (§39–§42) is Tarski's A1–A9 with Dedekind's axiom A11; S is `SPar`.  §43 is
stated in the planes of space, since i comes from §30–§31, with their hypotheses.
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

/-! ### The sine of §25 is the sine of the measured angle -/

/-- **The trigonometry of right triangles in the plane** (what §31 gives, read in a plane): lengths d
(in units of i) for which, in triangles right at c, cosh c = cosh a · cosh b, the ratio
sinh a : sinh c depends on the angle at a alone, and for the complement of that angle it is
cosh a · sinh b : sinh c. -/
structure Trig (T : Tarski P) (α : P → P → P → ℝ) (d : P → P → ℝ) : Prop where
  pos : ∀ {A B : P}, A ≠ B → 0 < d A B
  cong : ∀ {A B C D : P}, T.Cong A B C D → d A B = d C D
  eq : ∀ {A B C D : P}, d A B = d C D → T.Cong A B C D
  add : ∀ {A B C : P}, T.Bet A B C → d A C = d A B + d B C
  lay : ∀ {A B : P} {t : ℝ}, A ≠ B → 0 < t → ∃ X, T.Out A X B ∧ d A X = t
  pyth : ∀ {A B C : P}, ¬ T.Col A C B → T.Per A C B →
    Real.cosh (d A B) = Real.cosh (d B C) * Real.cosh (d A C)
  sine : ∀ {A B C A' B' C' : P}, ¬ T.Col A C B → T.Per A C B → ¬ T.Col A' C' B' → T.Per A' C' B' →
    α B' A' C' = α B A C →
    Real.sinh (d B' C') / Real.sinh (d A' B') = Real.sinh (d B C) / Real.sinh (d A B)
  compl : ∀ {A B C A' B' C' : P}, ¬ T.Col A C B → T.Per A C B → ¬ T.Col A' C' B' → T.Per A' C' B' →
    α B' A' C' = 1 - α B A C →
    Real.sinh (d B' C') / Real.sinh (d A' B') * Real.sinh (d A B) =
      Real.cosh (d B C) * Real.sinh (d A C)

section TrigSec

variable {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)

include h9 in
/-- Every angle between 0 and R occurs in a right triangle. -/
theorem right_exists {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ ang ax Φ B A C = w := by
  have n0 : ¬ G.Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp ax k)
  obtain ⟨D, oD, aD⟩ := right_with_angle ax h9 Φ n0 Φ.per h0 h1
  have cD : G.Col Φ.O D Φ.E0 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD
  have hE := (ncne ax n0).2.2
  refine ⟨D, Φ.A0, Φ.O, fun k => n0 (c3 ax oD.1.symm (by cp ax k) (cll ax _ _) cD), ?_, aD⟩
  exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 Φ.per) hE.symm (by cp ax cD)

include h9 in
/-- The angles of a right triangle lie between 0 and R. -/
theorem right_range (hS : G.SPar) {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    0 < ang ax Φ B A C ∧ 0 < ang ax Φ A B C ∧ ang ax Φ B A C + ang ax Φ A B C < 1 := by
  have q := right_lt ax h9 Φ hS p (ncne ax n).1 (ncne ax n).2.2.symm
  have e := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have q1 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
  have q2 := Φ.ameas_pos ax h9 (A := A) (B := B) (C := C) (fun k => n (by cp ax k))
  exact ⟨q1, q2, by linarith [q, e]⟩

include t in
theorem trig_sinh_pos {A B : P} (h : A ≠ B) : 0 < Real.sinh (d A B) :=
  LFrame.sinh_pos_of_pos (t.pos h)

include t h9 in
/-- **The half-angle step**: for θ < ½R, the cosine of 2θ is 1 − 2 sin² θ.  Two right triangles with
the angle θ make an isosceles one with the apex angle 2θ; its altitude on a leg gives the rest. -/
theorem trig_double (hS : G.SPar) {A B C A' B' C' : P} (n : ¬ G.Col A C B) (p : G.Per A C B)
    (h : 2 * ang ax Φ B A C < 1) (n' : ¬ G.Col A' C' B') (p' : G.Per A' C' B')
    (e : ang ax Φ B' A' C' = 1 - 2 * ang ax Φ B A C) :
    Real.sinh (d B' C') / Real.sinh (d A' B') =
      1 - 2 * (Real.sinh (d B C) / Real.sinh (d A B)) ^ 2 := by
  obtain ⟨Q, mQ, eQ⟩ := id p
  have hAB := (ncne ax n).2.1
  have hCB := (ncne ax n).2.2
  have hQC : Q ≠ C := half_ne ax mQ hCB.symm
  have hBQ : B ≠ Q := fun k => hCB (by rw [← k] at mQ; exact (ax.h6 _ _ mQ.1).symm)
  have nT : ¬ G.Col A B Q := fun k => n (c3 ax hBQ (by cp ax k) (by cb ax mQ.1) (cll ax _ _))
  have s1 := ang_split ax h9 Φ nT mQ.1 hCB hQC.symm
  have s2 := ang_cong ax Φ (X := C) (Y := A) (Z := Q) (X' := C) (Y' := A) (Z' := B)
    (fun k => nT (c3 ax hQC.symm (by cp ax k) (by cb ax mQ.1) (crr ax _ _)))
    (cong_refl ax.h1 ax.h2 _ _) (by cg ax eQ) (by cg ax (mQ.2))
  have s3 := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have r := right_range ax h9 Φ hS n p
  have a1 := ang_out ax Φ (X := A) (Y := B) (Z := C) (X' := A) (Z' := Q) (fun k => n (by cp ax k))
    (orefl ax hAB) (out_symm (obet ax mQ.1 hCB))
  have a2 := ang_cong ax Φ (X := A) (Y := Q) (Z := B) (X' := A) (Y' := B) (Z' := Q)
    (fun k => nT (by cp ax k)) (by cg ax eQ) (ax.h1 _ _) (by cg ax eQ)
  -- the altitude from b on aq
  obtain ⟨N, bN, hNA, hNQ, p1, p2⟩ := altitude ax h9 Φ (A := B) (B := A) (C := Q)
    (fun k => nT (by cp ax k)) (by linarith [s1, s2, s3, h]) (by
      have := ang_comm ax Φ (X := B) (Y := Q) (Z := A) (fun k => nT (by cp ax k))
      linarith [this, a1, a2, r.1, r.2.2])
  have nN : ¬ G.Col A N B := fun k => nT (c3 ax hNA.symm (cll ax _ _) k (by cb ax bN))
  have nN' : ¬ G.Col Q N B := fun k => nT (c3 ax hNQ (by cb ax bN) (by cp ax k) (crr ax _ _))
  have o := ang_out ax Φ (X := B) (Y := A) (Z := Q) (X' := B) (Z' := N) nT (orefl ax hAB.symm)
    (obet ax bN hNA)
  have k1 := t.compl nN p1 n' p' (by rw [e]; linarith [s1, s2, s3, o])
  have k2 := t.pyth nN p1
  have k3 := t.pyth nN' p2
  have l1 := t.add bN
  have l2 := t.add mQ.1
  have l3 : d A Q = d A B := t.cong (by cg ax eQ)
  have l4 : d B C = d C Q := t.cong mQ.2
  have l5 : d N Q = d Q N := t.cong (ax.h1 _ _)
  have l6 : d Q B = d B Q := t.cong (ax.h1 _ _)
  have sc := trig_sinh_pos ax Φ t hAB
  have l7 : d Q N = d A B - d A N := by linarith [l1, l3, l5]
  have l8 : d Q B = 2 * d B C := by linarith [l2, l4, l6]
  rw [l7, l8, Real.cosh_sub, Real.cosh_two_mul, Real.cosh_sq] at k3
  have cs := Real.cosh_sq (d A B)
  have key : Real.sinh (d B' C') / Real.sinh (d A' B') * Real.sinh (d A B) ^ 2 =
      Real.sinh (d A B) ^ 2 - 2 * Real.sinh (d B C) ^ 2 := by
    linear_combination Real.sinh (d A B) * k1 + k3 - Real.cosh (d A B) * k2 + cs
  rw [div_pow]
  have sc2 : Real.sinh (d A B) ^ 2 ≠ 0 := pow_ne_zero 2 sc.ne'
  apply mul_right_cancel₀ sc2
  rw [key]
  field_simp

omit ax in
/-- **The sine from its half-angle step**: a positive S on (0, 1) with S(θ)² + S(1 − θ)² = 1 and
S(1 − 2θ) = 1 − 2 S(θ)² for θ < ½ is sin (½πθ).  The error arcsin S(θ) − ½πθ is halved at each step,
and it is bounded, so it is 0. -/
theorem sine_unique {S : ℝ → ℝ} (h1 : ∀ w, 0 < w → w < 1 → 0 < S w)
    (h2 : ∀ w, 0 < w → w < 1 → S w ^ 2 + S (1 - w) ^ 2 = 1)
    (h3 : ∀ w, 0 < w → 2 * w < 1 → S (1 - 2 * w) = 1 - 2 * S w ^ 2) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) : S w = Real.sin (Real.pi / 2 * w) := by
  have pi0 := Real.pi_pos
  have ran : ∀ w, 0 < w → w < 1 → S w < 1 := fun w a b => by
    nlinarith [h1 w a b, h1 (1 - w) (by linarith) (by linarith), h2 w a b,
      sq_pos_of_pos (h1 (1 - w) (by linarith) (by linarith))]
  let u : ℝ → ℝ := fun w => Real.arcsin (S w)
  have su : ∀ w, 0 < w → w < 1 → Real.sin (u w) = S w := fun w a b =>
    Real.sin_arcsin (by linarith [h1 w a b]) (ran w a b).le
  have u0 : ∀ w, 0 < w → w < 1 → 0 < u w := fun w a b => Real.arcsin_pos.2 (h1 w a b)
  have u1 : ∀ w, 0 < w → w < 1 → u w < Real.pi / 2 := fun w a b =>
    Real.arcsin_lt_pi_div_two.2 (ran w a b)
  have e1 : ∀ w, 0 < w → w < 1 → u (1 - w) = Real.pi / 2 - u w := fun w a b => by
    have cp := Real.cos_pos_of_mem_Ioo ⟨by linarith [u0 w a b], u1 w a b⟩
    have q := Real.sin_sq_add_cos_sq (u w)
    rw [su w a b] at q
    have r := h2 w a b
    have s : Real.cos (u w) = S (1 - w) := by
      have := h1 (1 - w) (by linarith) (by linarith)
      nlinarith [cp, q, r, this]
    change Real.arcsin (S (1 - w)) = _
    rw [← s, ← Real.sin_pi_div_two_sub,
      Real.arcsin_sin (by linarith [u1 w a b]) (by linarith [u0 w a b])]
  have e2 : ∀ w, 0 < w → 2 * w < 1 → u (1 - 2 * w) = Real.pi / 2 - 2 * u w := fun w a b => by
    have b' : w < 1 := by linarith
    change Real.arcsin (S (1 - 2 * w)) = _
    have s : S (1 - 2 * w) = Real.sin (Real.pi / 2 - 2 * u w) := by
      rw [Real.sin_pi_div_two_sub, Real.cos_two_mul, h3 w a b]
      have q := Real.sin_sq_add_cos_sq (u w)
      rw [su w a b'] at q
      linarith
    rw [s, Real.arcsin_sin (by linarith [u1 w a b']) (by linarith [u0 w a b'])]
  have small : ∀ n : ℕ, ∀ w, 0 < w → w < 1 → |u w - Real.pi / 2 * w| * 2 ^ n ≤ Real.pi / 2 := by
    intro n
    induction n with
    | zero =>
      intro w a b
      rw [pow_zero, mul_one, abs_le]
      have := mul_pos (half_pos pi0) a
      have := mul_lt_mul_of_pos_left b (half_pos pi0)
      constructor <;> linarith [u0 w a b, u1 w a b]
    | succ n ih =>
      have low : ∀ w, 0 < w → 2 * w < 1 → |u w - Real.pi / 2 * w| * 2 ^ (n + 1) ≤ Real.pi / 2 := by
        intro w a b
        have q := ih (1 - 2 * w) (by linarith) (by linarith)
        rw [e2 w a b, show Real.pi / 2 - 2 * u w - Real.pi / 2 * (1 - 2 * w) =
          (-2) * (u w - Real.pi / 2 * w) by ring, abs_mul, abs_neg, abs_two] at q
        rw [pow_succ]
        linarith
      intro w a b
      rcases lt_trichotomy (2 * w) 1 with l | l | l
      · exact low w a l
      · have q := e1 w a b
        rw [show 1 - w = w by linarith] at q
        rw [show u w - Real.pi / 2 * w = 0 by
          have : w = 1 / 2 := by linarith
          rw [this] at q ⊢; linarith, abs_zero, zero_mul]
        linarith
      · have q := low (1 - w) (by linarith) (by linarith)
        rw [e1 w a b, show Real.pi / 2 - u w - Real.pi / 2 * (1 - w) =
          -(u w - Real.pi / 2 * w) by ring, abs_neg] at q
        exact q
  have z : u w - Real.pi / 2 * w = 0 := by
    by_contra hne
    have hp := abs_pos.2 hne
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / 2 / |u w - Real.pi / 2 * w|)
    rw [div_lt_iff₀ hp] at hn
    have q := small n w hw0 hw1
    have l : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    have := mul_le_mul_of_nonneg_left l hp.le
    linarith
  rw [← su w hw0 hw1, show u w = Real.pi / 2 * w by linarith [z]]

include t h9 in
/-- **The sine of §25 is the sine**: in a triangle right at c, sinh a = sin α · sinh c, with α = bac
measured in right angles. -/
theorem trig_sin (hS : G.SPar) {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    Real.sinh (d B C) = Real.sin (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (d A B) := by
  classical
  let S : ℝ → ℝ := fun w => if h : 0 < w ∧ w < 1 then
    Real.sinh (d (right_exists ax h9 Φ h.1 h.2).choose_spec.choose
      (right_exists ax h9 Φ h.1 h.2).choose_spec.choose_spec.choose) /
    Real.sinh (d (right_exists ax h9 Φ h.1 h.2).choose
      (right_exists ax h9 Φ h.1 h.2).choose_spec.choose) else 0
  have val : ∀ {A B C : P}, ¬ G.Col A C B → G.Per A C B →
      S (ang ax Φ B A C) = Real.sinh (d B C) / Real.sinh (d A B) := by
    intro A B C n p
    have r := right_range ax h9 Φ hS n p
    have h : 0 < ang ax Φ B A C ∧ ang ax Φ B A C < 1 := ⟨r.1, by linarith [r.2.1, r.2.2]⟩
    change (if h : 0 < ang ax Φ B A C ∧ ang ax Φ B A C < 1 then _ else _) = _
    split
    · rename_i h'
      have s := (right_exists ax h9 Φ h'.1 h'.2).choose_spec.choose_spec.choose_spec
      exact t.sine n p s.1 s.2.1 s.2.2
    · rename_i h'
      exact absurd h h'
  have r := right_range ax h9 Φ hS n p
  have key := sine_unique (S := S)
    (fun w a b => by
      obtain ⟨A, B, C, n, p, rfl⟩ := right_exists ax h9 Φ a b
      rw [val n p]
      exact div_pos (trig_sinh_pos ax Φ t (ncne ax n).2.2.symm) (trig_sinh_pos ax Φ t (ncne ax n).2.1))
    (fun w a b => by
      obtain ⟨A, B, C, n, p, e⟩ := right_exists ax h9 Φ a b
      obtain ⟨A', B', C', n', p', e'⟩ := right_exists ax h9 Φ (show 0 < 1 - w by linarith)
        (show 1 - w < 1 by linarith)
      have k1 := t.compl n p n' p' (by rw [e, e'])
      have k2 := t.pyth n p
      have sc := trig_sinh_pos ax Φ t (ncne ax n).2.1
      rw [← e', val n' p', ← e, val n p]
      have c1 := Real.cosh_sq (d A B)
      have c2 := Real.cosh_sq (d B C)
      have c3 := Real.cosh_sq (d A C)
      have sc2 : Real.sinh (d A B) ^ 2 ≠ 0 := pow_ne_zero 2 sc.ne'
      apply mul_right_cancel₀ sc2
      have k3 : (Real.sinh (d B C) / Real.sinh (d A B)) ^ 2 * Real.sinh (d A B) ^ 2 =
          Real.sinh (d B C) ^ 2 := by field_simp
      rw [add_mul, k3, ← mul_pow, k1]
      rw [k2] at c1
      linear_combination c1 - c2 - Real.cosh (d B C) ^ 2 * c3)
    (fun w a b => by
      obtain ⟨A, B, C, n, p, e⟩ := right_exists ax h9 Φ a (show w < 1 by linarith)
      obtain ⟨A', B', C', n', p', e'⟩ := right_exists ax h9 Φ (show 0 < 1 - 2 * w by linarith)
        (show 1 - 2 * w < 1 by linarith)
      rw [← e', val n' p', ← e, val n p]
      exact trig_double ax h9 Φ t hS n p (by rw [e]; exact b) n' p' (by rw [e, e']))
    r.1 (show ang ax Φ B A C < 1 by linarith [r.2.1, r.2.2])
  rw [val n p, div_eq_iff (trig_sinh_pos ax Φ t (ncne ax n).2.1).ne'] at key
  exact key

include t h9 in
/-- **The defect of a right triangle from its legs** (S): with z = π − (angle sum) in radians,
sin z = sinh a · sinh b : (1 + cosh a · cosh b). -/
theorem trig_defect (hS : G.SPar) {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    Real.sin (Real.pi / 2 * defect ax Φ A C B) =
      Real.sinh (d B C) * Real.sinh (d A C) / (1 + Real.cosh (d B C) * Real.cosh (d A C)) := by
  have r := right_range ax h9 Φ hS n p
  have nB : ¬ G.Col B C A := fun k => n (by cp ax k)
  have pB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have s1 := trig_sin ax h9 Φ t hS n p
  have s2 := trig_sin ax h9 Φ t hS nB pB
  have sc := trig_sinh_pos ax Φ t (ncne ax n).2.1
  have cm : ∀ X Y : P, d X Y = d Y X := fun X Y => t.cong (ax.h1 X Y)
  -- the cosines, from right triangles with the complementary angles
  have co : ∀ {A B C : P}, ¬ G.Col A C B → G.Per A C B →
      Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (d A B) =
        Real.cosh (d B C) * Real.sinh (d A C) := by
    intro A B C n p
    have r := right_range ax h9 Φ hS n p
    obtain ⟨A', B', C', n', p', e'⟩ := right_exists ax h9 Φ
      (show 0 < 1 - ang ax Φ B A C by linarith [r.2.1, r.2.2])
      (show 1 - ang ax Φ B A C < 1 by linarith [r.1])
    have k := t.compl n p n' p' e'
    have s := trig_sin ax h9 Φ t hS n' p'
    have sc' := trig_sinh_pos ax Φ t (ncne ax n').2.1
    rw [s, mul_div_cancel_right₀ _ sc'.ne', e', show Real.pi / 2 * (1 - ang ax Φ B A C) =
      Real.pi / 2 - Real.pi / 2 * ang ax Φ B A C by ring, Real.sin_pi_div_two_sub] at k
    exact k
  have c1 := co n p
  have c2 := co nB pB
  have D := (defect_right ax h9 Φ hS n p).1
  have e1 := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  rw [D, e1, show Real.pi / 2 * (1 - ang ax Φ B A C - ang ax Φ A B C) = Real.pi / 2 -
    (Real.pi / 2 * ang ax Φ B A C + Real.pi / 2 * ang ax Φ A B C) by ring,
    Real.sin_pi_div_two_sub, Real.cos_add]
  rw [cm B A] at s2 c2
  have k2 := t.pyth n p
  have q1 := Real.cosh_sq (d A B)
  have h1 := Real.cosh_pos (d B C)
  have h2 := Real.cosh_pos (d A C)
  rw [eq_div_iff (add_pos one_pos (mul_pos h1 h2)).ne']
  have sc2 : Real.sinh (d A B) ^ 2 ≠ 0 := pow_ne_zero 2 sc.ne'
  apply mul_right_cancel₀ sc2
  set x := Real.cos (Real.pi / 2 * ang ax Φ B A C)
  set y := Real.cos (Real.pi / 2 * ang ax Φ A B C)
  set u := Real.sin (Real.pi / 2 * ang ax Φ B A C)
  set v := Real.sin (Real.pi / 2 * ang ax Φ A B C)
  rw [← k2, show (x * y - u * v) * (1 + Real.cosh (d A B)) * Real.sinh (d A B) ^ 2 =
    ((x * Real.sinh (d A B)) * (y * Real.sinh (d A B)) -
      (u * Real.sinh (d A B)) * (v * Real.sinh (d A B))) * (1 + Real.cosh (d A B)) by ring,
    c1, c2, ← s1, ← s2]
  linear_combination -Real.sinh (d B C) * Real.sinh (d A C) * (1 + Real.cosh (d A B)) * k2 +
    Real.sinh (d B C) * Real.sinh (d A C) * q1

end TrigSec

/-! ### The unit of area: small triangles are flat -/

omit ax in
/-- Bounds for sinh and cosh near 0, from 1 + x ≤ eˣ alone. -/
theorem small_sinh {δ x : ℝ} (hx : 0 < x) (hxδ : x < δ) :
    (1 - δ) * x ≤ Real.sinh x ∧ (1 - δ) * Real.sinh x ≤ x ∧
      1 ≤ Real.cosh x ∧ (1 - δ) * Real.cosh x ≤ 1 ∧ 0 < Real.sinh x := by
  have E := Real.exp_pos x
  have E' := Real.exp_pos (-x)
  have p1 := Real.add_one_le_exp x
  have p2 := Real.add_one_le_exp (-x)
  have pe : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have q1 : (1 + x) * Real.exp (-x) ≤ 1 := by nlinarith [p1, E', pe]
  have q2 : (1 - x) * Real.exp x ≤ 1 := by nlinarith [p2, E, pe]
  have sq := Real.cosh_sq x
  have sp := LFrame.sinh_pos_of_pos hx
  have cp := Real.cosh_pos x
  have r1 : (1 - x) * x ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    nlinarith [p1, q1, E', mul_pos hx hx]
  have r2 : (1 - x) * Real.sinh x ≤ x := by
    rw [Real.sinh_eq]
    nlinarith [p2, q2, E, mul_pos hx hx]
  have r3 : (1 - x) * Real.cosh x ≤ 1 := by
    rw [Real.cosh_eq]
    nlinarith [q1, q2, E', mul_pos hx E', mul_pos hx hx]
  have r4 : 1 ≤ Real.cosh x := by nlinarith [sq, cp, sq_nonneg (Real.sinh x)]
  refine ⟨by nlinarith [r1, hx, hxδ], by nlinarith [r2, sp, hxδ], r4, by nlinarith [r3, cp, hxδ], sp⟩

omit ax in
/-- The product of the legs bounds sinh a · sinh b : (1 + cosh a · cosh b). -/
theorem small_quot {δ a b : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) (ha : 0 < a) (haδ : a < δ) (hb : 0 < b)
    (hbδ : b < δ) :
    a * b / 2 * (1 - 4 * δ) ≤ Real.sinh a * Real.sinh b / (1 + Real.cosh a * Real.cosh b) ∧
      Real.sinh a * Real.sinh b / (1 + Real.cosh a * Real.cosh b) ≤ a * b / 2 * (1 + 3 * δ) := by
  have pp : 0 < a * b := mul_pos ha hb
  obtain ⟨a1, a2, a3, a4, a5⟩ := small_sinh ha haδ
  obtain ⟨b1, b2, b3, b4, b5⟩ := small_sinh hb hbδ
  have hd : 0 < 1 - δ := by linarith [h1]
  set S := Real.sinh a * Real.sinh b with hSdef
  set K := Real.cosh a * Real.cosh b with hK
  have S1 : (1 - δ) ^ 2 * (a * b) ≤ S := by
    have := mul_le_mul a1 b1 (by positivity) a5.le
    rw [hSdef]; linarith [this]
  have S2 : (1 - δ) ^ 2 * S ≤ a * b := by
    have := mul_le_mul a2 b2 (by positivity) ha.le
    rw [hSdef]; linarith [this]
  have K1 : 1 ≤ K := by
    have := mul_le_mul a3 b3 zero_le_one (by linarith [a3])
    rw [hK]; linarith [this]
  have K2 : (1 - δ) ^ 2 * K ≤ 1 := by
    have := mul_le_mul a4 b4 (by positivity) zero_le_one
    rw [hK]; linarith [this]
  have S0 : 0 < S := mul_pos a5 b5
  set N := S / (1 + K) with hN
  have NK : N * (1 + K) = S := by rw [hN]; field_simp
  have N0 : 0 < N := by positivity
  have dd : 0 < (1 - δ) ^ 2 := pow_pos hd 2
  -- the bounds for sin w
  have N2 : N ≤ a * b / 2 * (1 + 3 * δ) := by
    have g : 1 ≤ (1 - δ) ^ 2 * (1 + 3 * δ) := by nlinarith [h0, h1, mul_pos h0 h0]
    have g1 : 2 * N ≤ S := by nlinarith [NK, N0, K1]
    have g2 : S ≤ (1 - δ) ^ 2 * S * (1 + 3 * δ) := by nlinarith [g, S0]
    have g3 := mul_le_mul_of_nonneg_right S2 (show 0 ≤ 1 + 3 * δ by linarith [h0])
    linarith [g1, g2, g3]
  have N1 : a * b / 2 * (1 - 4 * δ) ≤ N := by
    have g1 : (1 - δ) ^ 2 * (1 + K) ≤ 2 := by nlinarith [K2, h0, h1]
    have g2 : (1 - δ) ^ 2 * S ≤ 2 * N := by
      rw [← NK]; nlinarith [g1, N0]
    have g3 := mul_le_mul_of_nonneg_left S1 dd.le
    have g4 : 1 - 4 * δ ≤ (1 - δ) ^ 2 * (1 - δ) ^ 2 := by
      nlinarith [sq_nonneg δ, sq_nonneg (δ - 1), mul_pos h0 h0, h0, h1, sq_nonneg (δ ^ 2 - 2 * δ)]
    have g5 := mul_le_mul_of_nonneg_right g4 pp.le
    linarith [g2, g3, g5]
  exact ⟨N1, N2⟩

omit ax in
/-- An angle w < R whose sine is near ½q, q small, is itself near ½q. -/
theorem small_angle {δ q N w : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) (pp : 0 < q) (abd : q < δ ^ 2)
    (N1 : q / 2 * (1 - 4 * δ) ≤ N) (N2 : N ≤ q / 2 * (1 + 3 * δ)) (hw : 0 < w)
    (hwp : w < Real.pi / 2) (e : Real.sin w = N) : |w - q / 2| ≤ 4 * δ * (q / 2) := by
  have dsq : δ ^ 2 ≤ δ / 8 := by nlinarith [h0, h1]
  have Nsm : N < 1 / 2 := by nlinarith [N2, abd, dsq, pp, h0, h1]
  -- w is small
  have w1 : w ≤ 1 := by
    by_contra hc
    have hc' := not_le.1 hc
    have m := Real.strictMonoOn_sin ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      ⟨by linarith [hw, Real.pi_pos], hwp.le⟩ hc'
    have b := Real.sin_bound (x := 1) (by rw [abs_one])
    rw [abs_one, abs_le] at b
    norm_num at b
    linarith [b.1, m, e, Nsm]
  have sb := Real.sin_bound (x := w) (by rw [abs_of_pos hw]; exact w1)
  rw [abs_of_pos hw, abs_le, e] at sb
  have w2 : w ^ 2 ≤ 1 := by nlinarith [hw, w1]
  have w3 : 0 < w ^ 3 := by positivity
  have w5 : w ^ 5 ≤ w ^ 3 := by
    have := mul_le_mul_of_nonneg_left w2 w3.le
    rw [show w ^ 5 = w ^ 3 * w ^ 2 by ring]; linarith [this]
  have wlow : N ≤ w := by linarith only [sb.2, w3, w5]
  have wup : w * (1 - w ^ 2 / 5) ≤ N := by
    rw [show w * (1 - w ^ 2 / 5) = w - w ^ 3 / 5 by ring]; linarith only [sb.1, w3, w5]
  have wab : w ≤ q := by
    have g1 := mul_le_mul_of_nonneg_left w2 hw.le
    have g2 := mul_le_mul_of_nonneg_left h1 pp.le
    rw [show w * (1 - w ^ 2 / 5) = w - w * w ^ 2 / 5 by ring] at wup
    linarith only [wup, g1, N2, g2, pp]
  have wsq : w ^ 2 ≤ δ / 8 := by
    have g1 := mul_le_mul_of_nonneg_left w1 hw.le
    rw [pow_two]; linarith only [g1, wab, abd, dsq]
  have wfin : w ≤ N * (1 + w ^ 2 / 4) := by
    have g : 1 ≤ (1 - w ^ 2 / 5) * (1 + w ^ 2 / 4) := by nlinarith [w2, sq_nonneg w]
    have g1 := mul_le_mul_of_nonneg_right wup (show 0 ≤ 1 + w ^ 2 / 4 by positivity)
    nlinarith [g, g1, hw]
  have up : w ≤ q / 2 * (1 + 4 * δ) := by
    have g1 : N * (1 + w ^ 2 / 4) ≤ q / 2 * (1 + 3 * δ) * (1 + δ / 32) :=
      mul_le_mul N2 (by linarith [wsq]) (by positivity) (by positivity)
    have g2 : (1 + 3 * δ) * (1 + δ / 32) ≤ 1 + 4 * δ := by nlinarith [h0, h1]
    have g3 := mul_le_mul_of_nonneg_left g2 (half_pos pp).le
    linarith [wfin, g1, g3]
  rw [abs_le]
  constructor <;> linarith [up, N1, wlow]

omit ax in
/-- For small legs a, b the defect w of the right triangle is ½ab, up to any relative error. -/
theorem flat_est {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ a b w : ℝ, 0 < a → a < δ → 0 < b → b < δ →
    0 < w → w < Real.pi / 2 →
    Real.sin w = Real.sinh a * Real.sinh b / (1 + Real.cosh a * Real.cosh b) →
    |w - a * b / 2| ≤ ε * (a * b / 2) := by
  obtain ⟨δ, h0, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 4 * δ ≤ ε :=
    ⟨min (1 / 8) (ε / 4), lt_min (by norm_num) (by linarith [hε]), min_le_left _ _, by linarith [min_le_right (1 / 8) (ε / 4)]⟩
  refine ⟨δ, h0, fun a b w ha haδ hb hbδ hw hwp e => ?_⟩
  have pp : 0 < a * b := mul_pos ha hb
  obtain ⟨N1, N2⟩ := small_quot h0 h1 ha haδ hb hbδ
  have abd : a * b < δ ^ 2 := by
    have := mul_lt_mul haδ hbδ.le hb h0.le
    rw [pow_two]; exact this
  exact _root_.le_trans (small_angle h0 h1 pp abd N1 N2 hw hwp e)
    (mul_le_mul_of_nonneg_right h2 (half_pos pp).le)

/-- **The unit of area, fixed in the small**: right triangles with small legs x, y have the area
½xy, up to any relative error (the surveyor's rule: a small plot is flat). -/
def FlatSmall (T : Tarski P) (μ : P → P → P → ℝ) (l : P → P → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : P}, ¬ T.Col A C B → T.Per A C B →
    l B C < δ → l A C < δ → |μ A C B - l B C * l A C / 2| ≤ ε * (l B C * l A C / 2)

section Unit

variable {l : P → P → ℝ} {i : ℝ} (hi : 0 < i) (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include hi t h9

/-- **i² z is an area, flat in the small** (z the defect in radians). -/
theorem area_flat (hS : G.SPar) :
    IsArea G (fun A B C => i ^ 2 * (Real.pi / 2 * defect ax Φ A B C)) ∧
      FlatSmall G (fun A B C => i ^ 2 * (Real.pi / 2 * defect ax Φ A B C)) l := by
  have dA := defect_isArea ax h9 Φ hS
  have pk : 0 < i ^ 2 * (Real.pi / 2) := by have := Real.pi_pos; positivity
  refine ⟨⟨fun k => by simp only [dA.zero k, mul_zero], fun n => ?_, fun n e1 e2 e3 => by
    simp only [dA.congr n e1 e2 e3], fun n => by simp only [dA.rot n], fun n => by
    simp only [dA.swap n], fun n b h1 h2 => by simp only [dA.add n b h1 h2]; ring⟩, ?_⟩
  · have := mul_pos pk (dA.pos n)
    change 0 < i ^ 2 * (Real.pi / 2 * _)
    linarith [this]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := flat_est hε
  refine ⟨δ * i, mul_pos hδ hi, fun {A B C} n p h1 h2 => ?_⟩
  have r := right_range ax h9 Φ hS n p
  have D := defect_right ax h9 Φ hS n p
  have q1 := Φ.ameas_pos ax h9 (A := C) (B := A) (C := B) n
  have q2 : 0 < ang ax Φ A B C := r.2.1
  have pi0 := Real.pi_pos
  simp only [ang] at D q2
  have hz : Real.pi / 2 * defect ax Φ A C B < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_left (show defect ax Φ A C B < 1 by linarith [D.1, q1, q2]) (half_pos pi0)
    linarith [this]
  have e := H _ _ _ (t.pos (ncne ax n).2.2.symm) (by rw [div_lt_iff₀ hi]; exact h1)
    (t.pos (ncne ax n).1) (by rw [div_lt_iff₀ hi]; exact h2)
    (mul_pos (half_pos pi0) D.2) hz (trig_defect ax h9 Φ t hS n p)
  have sc : l B C * l A C / 2 = i ^ 2 * (l B C / i * (l A C / i) / 2) := by field_simp
  rw [sc, ← mul_sub, abs_mul, abs_of_pos (pow_pos hi 2)]
  have := mul_le_mul_of_nonneg_left e (pow_pos hi 2).le
  linarith [this]

/-- **§43 in the plane**: an area that is flat in the small is i² z, z = 2R − (angle sum) in
radians: the constant k of §42 is i². -/
theorem area_unit (hS : G.SPar) {μ : P → P → P → ℝ} (m : IsArea G μ) (hf : FlatSmall G μ l)
    (A B C : P) : μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C) := by
  obtain ⟨k, hk, e⟩ := bolyai_42 ax h9 Φ hS m
  obtain ⟨-, hf0⟩ := area_flat ax h9 Φ hi t hS
  have pi0 := Real.pi_pos
  have pk : 0 < i ^ 2 * (Real.pi / 2) := mul_pos (pow_pos hi 2) (half_pos pi0)
  suffices h : k = i ^ 2 * (Real.pi / 2) by rw [e, h]; ring
  by_contra hne
  have hp := abs_pos.2 (sub_ne_zero.2 hne)
  set g := |k - i ^ 2 * (Real.pi / 2)| with hg
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 8 * (i ^ 2 * (Real.pi / 2)) * ε ≤ g := by
    refine ⟨min (1 / 2) (g / (8 * (i ^ 2 * (Real.pi / 2)))), lt_min (by norm_num) (div_pos hp (by linarith [pk])), min_le_left _ _, ?_⟩
    have := min_le_right (1 / 2) (g / (8 * (i ^ 2 * (Real.pi / 2))))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨δ, d0, H⟩ := hf ε e0
  obtain ⟨δ', d0', H'⟩ := hf0 ε e0
  -- a small right triangle
  have n0 : ¬ G.Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp ax k)
  have mm : 0 < min δ δ' / (2 * i) := by positivity
  obtain ⟨X, oX, lX⟩ := t.lay (ncne ax n0).1.symm mm
  obtain ⟨Y, oY, lY⟩ := t.lay (ncne ax n0).2.2 mm
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nX : ¬ G.Col X Φ.O Φ.E0 := fun k => n0 (c3 ax oX.1.symm cX (cll ax _ _) (by cp ax k))
  have n : ¬ G.Col X Φ.O Y := fun k => nX (c3 ax oY.1.symm (by cp ax k) (cll ax _ _) cY)
  have pX : G.Per X Φ.O Φ.E0 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 Φ.per oX.2.1 (by cp ax cX)
  have p : G.Per X Φ.O Y := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX) oY.2.1 (by cp ax cY))
  have cm : ∀ U V : P, l U V = l V U := fun U V => by
    have : l U V / i = l V U / i := t.cong (ax.h1 U V)
    rwa [div_left_inj₀ hi.ne'] at this
  have v1 : l X Φ.O = min δ δ' / 2 := by
    rw [cm]; change l Φ.O X / i = _ at lX
    rw [div_eq_iff hi.ne'] at lX
    rw [lX]; field_simp
  have v2 : l Y Φ.O = min δ δ' / 2 := by
    rw [cm]; change l Φ.O Y / i = _ at lY
    rw [div_eq_iff hi.ne'] at lY
    rw [lY]; field_simp
  have mp : 0 < min δ δ' := lt_min d0 d0'
  have m1 := min_le_left δ δ'
  have m2 := min_le_right δ δ'
  have E1 := H n p (by rw [v2]; linarith [m1, mp]) (by rw [v1]; linarith [m1, mp])
  have E2 := H' n p (by rw [v2]; linarith [m2, mp]) (by rw [v1]; linarith [m2, mp])
  have z0 := defect_pos ax h9 Φ hS n
  rw [e] at E1
  rw [v1, v2] at E1 E2
  set z := defect ax Φ X Φ.O Y
  set s := min δ δ' / 2 * (min δ δ' / 2) / 2
  have s0 : 0 < s := by positivity
  rw [abs_le] at E1 E2
  have es := mul_le_mul_of_nonneg_right e1 s0.le
  have s1 : s ≤ 2 * (i ^ 2 * (Real.pi / 2 * z)) := by linarith [E2.1, es]
  have a1 : g * z ≤ 2 * (ε * s) := by
    simp only at E2
    rw [hg, ← abs_of_pos z0, ← abs_mul, abs_le]
    constructor <;> linarith [E1.1, E1.2, E2.1, E2.2]
  have a2 := mul_le_mul_of_nonneg_left s1 e0.le
  have a3 := mul_le_mul_of_nonneg_right e2 z0.le
  have a4 := mul_pos hp z0
  linarith [a1, a2, a3, a4]

end Unit

end Area

/-! ### Bolyai §43, in the planes of space -/

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

include hup in
/-- A plane of space, with three points of it off a line, is a plane geometry: A1–A9 and A11. -/
theorem plane_abs {P0 Q0 : P} (hPQ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col u v w) : (G.planeG P0 Q0).Abs ∧ (G.planeG P0 Q0).A9 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a11⟩ :=
    plane_absolute ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ u.2 v.2 w.2 n
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a11⟩, a9⟩

include hup hn in
/-- S holds in every plane of space if it holds in space (§14). -/
theorem plane_S (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col u v w) : (G.planeG P0 Q0).SPar := by
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
  obtain ⟨A, B, M, N, par, lt⟩ := hS
  obtain ⟨x, hx⟩ := bolyai_par_exists axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9
    axT.h11 n
  obtain ⟨X, bX, hX, l⟩ := bolyai_14_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn par lt (par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hx)
  have huw : u.1 ≠ w.1 := fun e => n (by
    have := Subtype.ext e; rw [this]; exact cll axT _ _)
  have hXp : G.Cong X P0 X Q0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bX) huw u.2 w.2
  have nX : ¬ G.Col w.1 X x.1 := fun k => (bolyai_par_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6
    axT.h7 axT.h8 hx).1 (c3 ax hX (by cb ax bX) (crr ax _ _) (by cp ax k))
  exact ⟨w, u, x, v, bolyai_par_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9
    axT.h11 hx, ⟨X, hXp⟩, bX, fun e => hX (congrArg Subtype.val e),
    lta_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (a := w) (b := u) (c := v) (d := ⟨X, hXp⟩) (e := w) (f := x) nX l⟩

/-- Equal angles have the same sine. -/
theorem sinOf_conga {X Y Z X' Y' Z' : P} {s : ℝ} (c : G.CongA X' Y' Z' X Y Z)
    (h : L.SinOf ax hup hn X Y Z s) : L.SinOf ax hup hn X' Y' Z' s := by
  obtain ⟨A', M', P0', Q0', P1', V1', C', D', U, W, t, a, e⟩ := h
  exact ⟨A', M', P0', Q0', P1', V1', C', D', U, W, t, conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c a, e⟩

omit ax in
theorem os_of_T {P0 Q0 : P} {u v x y : {X : P // G.Cong X P0 X Q0}}
    (os : (G.planeG P0 Q0).OS u v x y) : G.OS u.1 v.1 x.1 y.1 := by
  obtain ⟨z, ⟨n1, n2, p, c, b⟩, ⟨n3, -, q, c', b'⟩⟩ := os
  exact ⟨z.1, ⟨n1, n2, p.1, c, b⟩, ⟨n3, n2, q.1, c', b'⟩⟩

/-- **The equations of §31 hold in every plane**, for the lengths in units of i. -/
theorem plane_trig {P0 Q0 : P}
    (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) {i : ℝ} (hi : 0 < i)
    (h31 : ∀ {A B C : P}, G.Per A C B → A ≠ C → B ≠ C → ∀ {a b c : ℝ},
        a = (L.amFrame ax).len ax B C / i → b = (L.amFrame ax).len ax A C / i →
        c = (L.amFrame ax).len ax A B / i →
          Real.cosh c = Real.cosh a * Real.cosh b ∧
          (∃ sα cα sβ cβ, L.SinOf ax hup hn B A C sα ∧ L.CosOf ax hup hn B A C cα ∧
            L.SinOf ax hup hn A B C sβ ∧ L.CosOf ax hup hn A B C cβ) ∧
          ∀ {sα cα sβ cβ : ℝ}, L.SinOf ax hup hn B A C sα → L.CosOf ax hup hn B A C cα →
            L.SinOf ax hup hn A B C sβ → L.CosOf ax hup hn A B C cβ →
              (sα * Real.sinh c = Real.sinh a ∧ sβ * Real.sinh c = Real.sinh b) ∧
              (cα = Real.cosh a * sβ ∧ cβ = Real.cosh b * sα) ∧
              cα * cβ = Real.cosh c * (sα * sβ)) :
    Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i) := by
  set F := L.amFrame ax with hF
  have ne : ∀ {x y : {X : P // G.Cong X P0 X Q0}}, x ≠ y → x.1 ≠ y.1 := fun h e => h (Subtype.ext e)
  have sp : ∀ {x y : {X : P // G.Cong X P0 X Q0}}, x ≠ y → 0 < Real.sinh (F.len ax x.1 y.1 / i) :=
    fun h => sinh_pos_of_pos (div_pos (F.len_pos ax (ne h)) hi)
  refine ⟨fun h => div_pos (F.len_pos ax (ne h)) hi, fun e => ?_, fun e => ?_, fun b => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [F.len_cong ax e]
  · exact (F.cong_iff_len_eq ax).2 ((div_left_inj₀ hi.ne').1 e)
  · simp only [F.len_add ax b, add_div]
  · intro x y s h hs
    obtain ⟨Z, -, lZ⟩ := F.len_surj ax (mul_pos hs hi).le
    have hOZ : F.O ≠ Z := fun e => by
      rw [← e, F.len_self ax] at lZ
      linarith [mul_pos hs hi, lZ]
    obtain ⟨X, oX, eX⟩ := ray_pt ax (ne h).symm hOZ
    refine ⟨⟨X, in_of_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oX x.2 y.2⟩, out_T.2 oX, ?_⟩
    change F.len ax x.1 X / i = s
    rw [F.len_cong ax eX, lZ, mul_div_cancel_right₀ _ hi.ne']
  · intro A B C n p
    exact (h31 (per_of_T p) (ne (ncne axT n).1) (ne (ncne axT n).2.2.symm) rfl rfl rfl).1
  · intro A B C A' B' C' n p n' p' e
    have c := (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 ((Φ.conga_iff_ameas_eq axT h9
      (fun k => n' (by cp axT k)) (fun k => n (by cp axT k))).2 e)
    obtain ⟨-, ⟨s1, k1, s2, k2, g1, g2, g3, g4⟩, r⟩ :=
      h31 (per_of_T p) (ne (ncne axT n).1) (ne (ncne axT n).2.2.symm) rfl rfl rfl
    obtain ⟨-, ⟨s1', k1', s2', k2', g1', g2', g3', g4'⟩, r'⟩ :=
      h31 (per_of_T p') (ne (ncne axT n').1) (ne (ncne axT n').2.2.symm) rfl rfl rfl
    have I := (r g1 g2 g3 g4).1.1
    have I' := (r' (L.sinOf_conga ax hup hn c g1) g2' g3' g4').1.1
    rw [← I, ← I', mul_div_cancel_right₀ _ (sp (ncne axT n').2.1).ne',
      mul_div_cancel_right₀ _ (sp (ncne axT n).2.1).ne']
  · intro A B C A' B' C' n p n' p' e
    obtain ⟨-, ⟨s1, k1, s2, k2, g1, g2, g3, g4⟩, r⟩ :=
      h31 (per_of_T p) (ne (ncne axT n).1) (ne (ncne axT n).2.2.symm) rfl rfl rfl
    obtain ⟨-, ⟨s1', k1', s2', k2', g1', g2', g3', g4'⟩, r'⟩ :=
      h31 (per_of_T p') (ne (ncne axT n').1) (ne (ncne axT n').2.2.symm) rfl rfl rfl
    -- the complement of the angle at a, in the plane
    obtain ⟨g, pg, og⟩ := l10_15 axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 n
    have hAC := (ncne axT n).1
    have ng : ¬ (G.planeG P0 Q0).Col A C g := by obtain ⟨_, -, t⟩ := og; exact t.1
    have hgA := (ncne axT ng).2.1.symm
    have ra := ang_right axT h9 Φ pg hAC.symm hgA
    have rb := right_le axT h9 Φ p hAC (ncne axT n).2.2.symm
    have rp := Φ.ameas_pos axT h9 (A := A) (B := B) (C := C) (fun k => n (by cp axT k))
    have cm := ang_comm axT Φ (X := C) (Y := A) (Z := B) n
    have bt := ang_between axT h9 Φ n ng og (by simp only [ang] at *; linarith [ra, rb, rp])
    have ce : ang axT Φ B' A' C' = ang axT Φ B A g := by linarith [bt.1, ra, cm, e]
    have cg := (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 ((Φ.conga_iff_ameas_eq axT h9
      (fun k => n' (by cp axT k)) bt.2.1).2 ce)
    have sg := L.sinOf_conga ax hup hn (conga_symm ax.h1 ax.h2 cg) g1'
    have kos : L.CosOf ax hup hn B.1 A.1 C.1 s1' :=
      ⟨g.1, per_of_T pg, ne hgA, os_of_T og, sg⟩
    have I := r g1 kos g3 g4
    have I' := (r' g1' g2' g3' g4').1.1
    rw [← I', mul_div_cancel_right₀ _ (sp (ncne axT n').2.1).ne', I.2.1.1, mul_assoc, I.1.2]

include hup hn in
/-- **Bolyai, Appendix §43**: Δ = z·i².  Let i be the length of §30 (X = e^{x/i} in every L-frame).
In every plane of space S, an area μ (positive, equal on congruent triangles, additive) in which
small right triangles are flat (area : ½xy → 1) is
  μ (abc) = i² · z,  z = π − (sum of the angles) in radians,
for every triangle; and this function is such an area.  So all triangles are smaller than π i².
§42 makes μ a multiple of z.  The multiple is found in the small, not through Bolyai's strips
(§32): by §31 a right triangle with legs a, b (in units of i) has
sin z = sinh a · sinh b : (1 + cosh a · cosh b), so z : ½ab → 1.
Hypotheses: S, arc continuity and §27's two bounds, as in §31. -/
theorem bolyai_43 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame),
        (∀ {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B →
          (G.planeG P0 Q0).Per A C B →
          Real.sin (Real.pi / 2 * defect axT Φ A C B) =
            Real.sinh ((L.amFrame ax).len ax B.1 C.1 / i) *
              Real.sinh ((L.amFrame ax).len ax A.1 C.1 / i) /
            (1 + Real.cosh ((L.amFrame ax).len ax B.1 C.1 / i) *
              Real.cosh ((L.amFrame ax).len ax A.1 C.1 / i))) ∧
        (IsArea (G.planeG P0 Q0) (fun A B C => i ^ 2 * (Real.pi / 2 * defect axT Φ A B C)) ∧
          FlatSmall (G.planeG P0 Q0) (fun A B C => i ^ 2 * (Real.pi / 2 * defect axT Φ A B C))
            (fun X Y => (L.amFrame ax).len ax X.1 Y.1)) ∧
        ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
            {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
          FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
          (∀ A B C, ¬ (G.planeG P0 Q0).Col A B C → μ A B C = i ^ 2 * (Real.pi -
            Real.pi / 2 * (Φ.ameas axT B A C + Φ.ameas axT A B C + Φ.ameas axT A C B))) ∧
          ∀ A B C, μ A B C < Real.pi * i ^ 2 := by
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31 ax hup hn hS hArc hcb hsb
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  refine ⟨fun n p => trig_defect axT h9 Φ t hT n p, area_flat axT h9 Φ hi t hT, fun {μ} m hf => ?_⟩
  have e := area_unit axT h9 Φ hi t hT m hf
  have pi0 := Real.pi_pos
  have i2 := pow_pos hi 2
  refine ⟨fun A B C n => ?_, fun A B C => ?_⟩
  · rw [e, defect_nc axT Φ n]
    simp only [ang]
    ring
  · by_cases n : (G.planeG P0 Q0).Col A B C
    · rw [m.zero n]
      positivity
    · have a1 := Φ.ameas_pos axT h9 (A := B) (B := A) (C := C) n
      have a2 := Φ.ameas_nonneg axT A B C
      have a3 := Φ.ameas_nonneg axT A C B
      have z : defect axT Φ A B C < 2 := by
        rw [defect_nc axT Φ n]
        simp only [ang]
        linarith [a1, a2, a3]
      rw [e]
      have := mul_lt_mul_of_pos_left z (mul_pos i2 (half_pos pi0))
      linarith [this]

end LFrame

/-! ### Bolyai §32.IV: the area of the circle.  Real estimates -/

section Real

theorem sin_le_self {w : ℝ} (h : 0 ≤ w) : Real.sin w ≤ w := by
  by_cases h1 : w ≤ 1
  · have b := Real.sin_bound (x := w) (by rw [abs_of_nonneg h]; exact h1)
    rw [abs_of_nonneg h, abs_le] at b
    have w3 : 0 ≤ w ^ 3 := pow_nonneg h 3
    have w2 : w ^ 2 ≤ 1 := pow_le_one₀ h h1
    have w5 := mul_le_mul_of_nonneg_left w2 w3
    rw [show w ^ 3 * w ^ 2 = w ^ 5 by ring] at w5
    linarith only [b.2, w3, w5]
  · linarith [Real.sin_le_one w, not_le.1 h1]

theorem self_sub_le_sin {w : ℝ} (h : 0 ≤ w) (h1 : w ≤ 1) : w - w ^ 3 / 5 ≤ Real.sin w := by
  have b := Real.sin_bound (x := w) (by rw [abs_of_nonneg h]; exact h1)
  rw [abs_of_nonneg h, abs_le] at b
  have w3 : 0 ≤ w ^ 3 := pow_nonneg h 3
  have w2 : w ^ 2 ≤ 1 := pow_le_one₀ h h1
  have w5 := mul_le_mul_of_nonneg_left w2 w3
  rw [show w ^ 3 * w ^ 2 = w ^ 5 by ring] at w5
  linarith only [b.1, w3, w5]

theorem one_sub_le_cos {w : ℝ} (h : 0 ≤ w) (h1 : w ≤ 1) : 1 - w ^ 2 * (3 / 5) ≤ Real.cos w := by
  have b := Real.cos_bound (x := w) (by rw [abs_of_nonneg h]; exact h1)
  rw [abs_of_nonneg h, abs_le] at b
  have w3 : 0 ≤ w ^ 2 := pow_nonneg h 2
  have w2 : w ^ 2 ≤ 1 := pow_le_one₀ h h1
  have w5 := mul_le_mul_of_nonneg_left w2 w3
  rw [show w ^ 2 * w ^ 2 = w ^ 4 by ring] at w5
  linarith only [b.1, w3, w5]

/-- An acute angle with a small sine s lies between s and s + s³. -/
theorem angle_of_sin {w s : ℝ} (h : 0 < w) (hp : w < Real.pi / 2) (e : Real.sin w = s)
    (hs : s ≤ 1 / 2) : s ≤ w ∧ w ≤ s + s ^ 3 := by
  have lo := sin_le_self h.le
  rw [e] at lo
  have w1 : w ≤ 1 := by
    by_contra hc
    have m := Real.strictMonoOn_sin ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      ⟨by linarith [h, Real.pi_pos], hp.le⟩ (not_le.1 hc)
    have b := self_sub_le_sin (w := 1) zero_le_one le_rfl
    norm_num at b
    linarith [m, b, e, hs]
  have up := self_sub_le_sin h.le w1
  rw [e] at up
  have w3 : w ^ 3 ≤ w := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) h.le w1) h.le
    rw [show w ^ 3 = w * w ^ 2 by ring]; linarith [this]
  have g1 : w ≤ 5 / 4 * s := by linarith [up, w3]
  have g2 := pow_le_pow_left₀ h.le g1 3
  rw [mul_pow] at g2
  have s0 : 0 < s := by linarith [g1, h]
  have s3 := pow_pos s0 3
  refine ⟨lo, ?_⟩
  norm_num at g2
  linarith only [up, g2, s3]

/-- If 2 f(t/2) ≤ f(t) and f(t) : t → L, then L t ≤ f(t). -/
theorem half_lim {f : ℝ → ℝ} {L a : ℝ} (h : ∀ t, 0 < t → t ≤ a → 2 * f (t / 2) ≤ f t)
    (hl : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, 0 < t → t < δ → |f t - L * t| ≤ ε * t)
    (ha : 0 < a) : L * a ≤ f a := by
  have it : ∀ n : ℕ, 2 ^ n * f (a / 2 ^ n) ≤ f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have p : (0:ℝ) < 2 ^ n := by positivity
      have p1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have q := h (a / 2 ^ n) (by positivity) (div_le_self ha.le p1)
      rw [div_div, ← pow_succ] at q
      have := mul_le_mul_of_nonneg_left q p.le
      rw [show (2:ℝ) ^ (n + 1) * f (a / 2 ^ (n + 1)) = 2 ^ n * (2 * f (a / 2 ^ (n + 1))) by ring]
      linarith [this, ih]
  by_contra hc
  have g : 0 < (L * a - f a) / (2 * a) := div_pos (by linarith [not_le.1 hc]) (by linarith [ha])
  obtain ⟨δ, d0, H⟩ := hl _ g
  obtain ⟨n, hn⟩ := exists_nat_gt (a / δ)
  have l : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have p : (0:ℝ) < 2 ^ n := by positivity
  have e := H (a / 2 ^ n) (by positivity) (by
    rw [div_lt_iff₀ d0] at hn
    rw [div_lt_iff₀ p]
    have := mul_le_mul_of_nonneg_left l d0.le
    linarith [this, hn])
  rw [abs_le] at e
  have e1 := mul_le_mul_of_nonneg_left e.1 p.le
  have e2 : (2:ℝ) ^ n * -((L * a - f a) / (2 * a) * (a / 2 ^ n)) = -(L * a - f a) / 2 := by field_simp
  have e3 : (2:ℝ) ^ n * (f (a / 2 ^ n) - L * (a / 2 ^ n)) = 2 ^ n * f (a / 2 ^ n) - L * a := by
    field_simp
  rw [e2, e3] at e1
  linarith [e1, it n, not_le.1 hc]

/-- sin g = H sin t, t small: g is H t up to H³t³. -/
theorem out_small {H t g : ℝ} (hH : 1 ≤ H) (ht : 0 < t) (hs : H * t ≤ 1 / 2) (hg : 0 < g)
    (hp : g < Real.pi / 2) (e : Real.sin g = H * Real.sin t) : |g - H * t| ≤ H ^ 3 * t ^ 3 := by
  have t1 : t ≤ 1 := by nlinarith [hH, ht, hs]
  have a1 := mul_le_mul_of_nonneg_left (sin_le_self ht.le) (show 0 ≤ H by linarith [hH])
  have a2 := mul_le_mul_of_nonneg_left (self_sub_le_sin ht.le t1) (show 0 ≤ H by linarith [hH])
  have s0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_le_one ht t1
  have s1 : 0 ≤ H * Real.sin t := mul_nonneg (by linarith [hH]) s0.le
  obtain ⟨b1, b2⟩ := angle_of_sin hg hp e (by linarith [a1, hs])
  have c1 := pow_le_pow_left₀ s1 a1 3
  rw [mul_pow H t] at c1
  have c2 : H * t ^ 3 ≤ H ^ 3 * t ^ 3 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by norm_num)) (pow_pos ht 3).le
  have c3 : 0 < H ^ 3 * t ^ 3 := mul_pos (pow_pos (by linarith [hH]) 3) (pow_pos ht 3)
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, c3]

/-- tan g = H tan t, t small: g is H t up to 10 H³t³. -/
theorem in_small {H t g : ℝ} (hH : 1 ≤ H) (ht : 0 < t) (hs : H * t ≤ 1 / 4) (hg : 0 < g)
    (hp : g < Real.pi / 2) (e : Real.sin g * Real.cos t = H * Real.sin t * Real.cos g) :
    |g - H * t| ≤ 10 * (H ^ 3 * t ^ 3) := by
  have H0 : 0 < H := by linarith [hH]
  have t1 : t ≤ 1 / 4 := by nlinarith [hH, ht, hs]
  have st := sin_le_self ht.le
  have st' := self_sub_le_sin ht.le (by linarith [t1])
  have ct := one_sub_le_cos ht.le (by linarith [t1])
  have t2 : t ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ ht.le t1 2
    norm_num at this ⊢; exact this
  have cg0 : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨by linarith [hg, Real.pi_pos], hp⟩
  have cg1 := Real.cos_le_one g
  have ct1 := Real.cos_le_one t
  have s0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_le_one ht (by linarith [t1])
  have sg : 0 < Real.sin g := by
    have : 0 < Real.sin g * Real.cos t := by rw [e]; exact mul_pos (mul_pos H0 s0) cg0
    exact (pos_iff_pos_of_mul_pos this).2 (by linarith [ct, t2])
  -- sin g ≤ H t (1 + t²)
  have u1 : Real.sin g * Real.cos t ≤ H * t := by
    rw [e]
    have g1 := mul_le_mul_of_nonneg_left cg1 (mul_pos H0 s0).le
    have g2 := mul_le_mul_of_nonneg_left st H0.le
    linarith [g1, g2]
  have u2 : Real.sin g ≤ H * t * (1 + t ^ 2) := by
    have g0 : 1 ≤ Real.cos t * (1 + t ^ 2) := by
      have := mul_le_mul_of_nonneg_right ct (show 0 ≤ 1 + t ^ 2 by positivity)
      have t4 := mul_le_mul_of_nonneg_left t2 (sq_nonneg t)
      linarith only [this, t4, sq_nonneg t]
    have g1 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ 1 + t ^ 2 by positivity)
    have g2 := mul_le_mul_of_nonneg_left g0 sg.le
    linarith [g1, g2]
  have Ht := mul_pos H0 ht
  have u3 : Real.sin g ≤ 17 / 16 * (H * t) := by
    have := mul_le_mul_of_nonneg_left t2 Ht.le
    linarith [u2, this]
  obtain ⟨b1, b2⟩ := angle_of_sin hg hp rfl (by linarith [u3, hs])
  have c1 := pow_le_pow_left₀ sg.le u3 3
  have T : 0 < H ^ 3 * t ^ 3 := by positivity
  have c2 : H * t ^ 3 ≤ H ^ 3 * t ^ 3 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hH (by norm_num)) (pow_pos ht 3).le
  rw [mul_pow, mul_pow H t] at c1
  norm_num at c1
  -- g ≤ 5/4 H t, so cos g ≥ 1 - H²t²
  have d1 : g ≤ 5 / 4 * (H * t) := by
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Ht.le hs 2) Ht.le
    rw [show H * t * (H * t) ^ 2 = H ^ 3 * t ^ 3 by ring] at q
    norm_num at q
    linarith [b2, u3, c1, q]
  have d2 := one_sub_le_cos hg.le (by linarith [d1, hs])
  have d3 := pow_le_pow_left₀ hg.le d1 2
  rw [mul_pow] at d3
  norm_num at d3
  have d4 : 1 - (H * t) ^ 2 ≤ Real.cos g := by linarith [d2, d3, sq_nonneg (H * t)]
  have f1 : H * Real.sin t * Real.cos g ≤ Real.sin g := by
    rw [← e]; exact mul_le_of_le_one_right sg.le ct1
  have f2 := mul_le_mul_of_nonneg_left d4 (mul_pos H0 s0).le
  have f3 := mul_le_mul_of_nonneg_left st' H0.le
  have f4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left st H0.le) (sq_nonneg (H * t))
  rw [show H * t * (H * t) ^ 2 = H ^ 3 * t ^ 3 by ring] at f4
  rw [abs_le]
  constructor
  · linarith only [b1, f1, f2, f3, f4, c2, T]
  · linarith only [b2, u2, c1, c2, T]

/-- **An inscribed sector is at most its share**: tan g = H tan a gives g ≤ H a. -/
theorem in_bound {H a g : ℝ} (hH : 1 ≤ H) (ha : 0 < a) (hap : a < Real.pi / 2) (hg : 0 < g)
    (hp : g < Real.pi / 2) (e : Real.sin g * Real.cos a = H * Real.sin a * Real.cos g) :
    g ≤ H * a := by
  have pi0 := Real.pi_pos
  have ex : ∀ t, 0 < t → t < Real.pi / 2 → ∃ j, 0 < j ∧ j < Real.pi / 2 ∧
      Real.sin j * Real.cos t = H * Real.sin t * Real.cos j := by
    intro t h1 h2
    have c := Real.cos_pos_of_mem_Ioo ⟨by linarith [h1, pi0], h2⟩
    have s := Real.sin_pos_of_mem_Ioo ⟨h1, by linarith [h2, pi0]⟩
    set D := Real.sqrt ((H * Real.sin t) ^ 2 + Real.cos t ^ 2) with hD
    have q : 0 < (H * Real.sin t) ^ 2 + Real.cos t ^ 2 := by positivity
    have D0 : 0 < D := Real.sqrt_pos.2 q
    have D2 : D ^ 2 = (H * Real.sin t) ^ 2 + Real.cos t ^ 2 := Real.sq_sqrt q.le
    have hs0 : 0 < H * Real.sin t / D := by positivity
    have hs1 : H * Real.sin t / D < 1 := by
      rw [div_lt_one D0]
      exact lt_of_pow_lt_pow_left₀ 2 D0.le (by rw [D2]; linarith [pow_pos c 2])
    have j0 := Real.arcsin_pos.2 hs0
    have j1 := Real.arcsin_lt_pi_div_two.2 hs1
    have cj := Real.cos_pos_of_mem_Ioo ⟨by linarith [j0, pi0], j1⟩
    have sj := Real.sin_arcsin (by linarith [hs0]) hs1.le
    have cj' : Real.cos (Real.arcsin (H * Real.sin t / D)) = Real.cos t / D := by
      have r := Real.sin_sq_add_cos_sq (Real.arcsin (H * Real.sin t / D))
      rw [sj] at r
      have k : (Real.cos t / D) ^ 2 = 1 - (H * Real.sin t / D) ^ 2 := by
        rw [div_pow, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity), D2]
        ring
      exact (pow_left_inj₀ cj.le (by positivity) two_ne_zero).1 (by rw [k]; linarith [r])
    exact ⟨_, j0, j1, by rw [sj, cj']; ring⟩
  classical
  let J : ℝ → ℝ := fun t => if h : 0 < t ∧ t < Real.pi / 2 then (ex t h.1 h.2).choose else 0
  have hJ : ∀ t, 0 < t → t < Real.pi / 2 → 0 < J t ∧ J t < Real.pi / 2 ∧
      Real.sin (J t) * Real.cos t = H * Real.sin t * Real.cos (J t) := by
    intro t h1 h2
    have e : J t = (ex t h1 h2).choose := by
      change (if h : 0 < t ∧ t < Real.pi / 2 then _ else _) = _
      split
      · rfl
      · rename_i h
        exact absurd ⟨h1, h2⟩ h
    rw [e]; exact (ex t h1 h2).choose_spec
  -- comparison: the larger tangent has the larger angle
  have cmp : ∀ {t x y : ℝ}, 0 < t → t < Real.pi / 2 → 0 < x → x < Real.pi / 2 → 0 < y →
      y < Real.pi / 2 → Real.sin x * Real.cos t = H * Real.sin t * Real.cos x →
      H * Real.sin t * Real.cos y ≤ Real.sin y * Real.cos t → x ≤ y := by
    intro t x y t0 t1 x0 x1 y0 y1 ex ey
    have ct := Real.cos_pos_of_mem_Ioo ⟨by linarith [t0, pi0], t1⟩
    have cx := Real.cos_pos_of_mem_Ioo ⟨by linarith [x0, pi0], x1⟩
    by_contra hc
    have hc' := not_le.1 hc
    have s := Real.sin_pos_of_mem_Ioo (x := x - y) ⟨by linarith [hc'], by linarith [x1, y0, pi0]⟩
    rw [Real.sin_sub] at s
    have k := mul_pos s ct
    have k1 := mul_le_mul_of_nonneg_right ey cx.le
    rw [show (Real.sin x * Real.cos y - Real.cos x * Real.sin y) * Real.cos t =
      Real.sin x * Real.cos t * Real.cos y - Real.cos x * Real.sin y * Real.cos t by ring, ex] at k
    linarith [k, k1]
  obtain ⟨j0, j1, je⟩ := hJ a ha hap
  have eg : g ≤ J a := cmp ha hap hg hp j0 j1 e je.ge
  refine _root_.le_trans eg ?_
  have lim := half_lim (f := fun t => -J t) (L := -H) (a := a) (fun t t0 t1' => by
    have t1 : t < Real.pi / 2 := lt_of_le_of_lt t1' hap
    obtain ⟨x0, x1, x2⟩ := hJ t t0 t1
    obtain ⟨y0, y1, y2⟩ := hJ (t / 2) (by linarith [t0]) (by linarith [t0, t1])
    suffices h : J t ≤ 2 * J (t / 2) by linarith [h]
    by_cases b : 2 * J (t / 2) < Real.pi / 2
    · refine cmp t0 t1 x0 x1 (by linarith [y0]) b x2 ?_
      have sh := Real.sin_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [t0], by linarith [t1, pi0]⟩
      have sj := Real.sin_pos_of_mem_Ioo (x := J (t / 2)) ⟨y0, by linarith [y1, pi0]⟩
      have cj := Real.cos_pos_of_mem_Ioo (x := J (t / 2)) ⟨by linarith [y0, pi0], y1⟩
      have ht : t = 2 * (t / 2) := by ring
      rw [ht, Real.sin_two_mul, Real.cos_two_mul', Real.sin_two_mul, Real.cos_two_mul', ← ht]
      set p := Real.sin (t / 2)
      set q := Real.cos (t / 2)
      set u := Real.sin (J (t / 2))
      set v := Real.cos (J (t / 2))
      have key : 2 * u * v * (q ^ 2 - p ^ 2) - H * (2 * p * q) * (v ^ 2 - u ^ 2) =
          2 * u * p * (H * (u * q) - v * p) := by linear_combination 2 * v * q * y2
      have pos : 0 ≤ H * (u * q) - v * p := by
        rw [y2]
        have : 1 ≤ H * H := by nlinarith [hH]
        have := mul_le_mul_of_nonneg_right this (mul_pos sh cj).le
        linarith [this]
      have := mul_nonneg (mul_pos (mul_pos two_pos sj) sh).le pos
      linarith [key, this]
    · linarith [x1, not_lt.1 b])
    (fun ε hε => by
      have K0 : 0 < 10 * H ^ 3 := by positivity
      refine ⟨min (1 / (4 * H)) (min 1 (ε / (10 * H ^ 3))), by positivity, fun t t0 t1 => ?_⟩
      have m1 := lt_of_lt_of_le t1 (min_le_left _ _)
      have m2 := lt_of_lt_of_le t1 (_root_.le_trans (min_le_right _ _) (min_le_left _ _))
      have m3 := lt_of_lt_of_le t1 (_root_.le_trans (min_le_right _ _) (min_le_right _ _))
      rw [lt_div_iff₀ (by positivity)] at m1 m3
      obtain ⟨x0, x1, x2⟩ := hJ t t0 (by linarith [m2, Real.two_le_pi])
      have b := in_small hH t0 (by linarith [m1]) x0 x1 x2
      rw [show -J t - -H * t = -(J t - H * t) by ring, abs_neg]
      refine _root_.le_trans b ?_
      have t2 : t ^ 2 ≤ t := by
        have := mul_le_mul_of_nonneg_left m2.le t0.le
        rw [pow_two]; linarith [this]
      have := mul_le_mul_of_nonneg_left t2 (mul_pos K0 t0).le
      have := mul_le_mul_of_nonneg_right m3.le t0.le
      rw [show 10 * (H ^ 3 * t ^ 3) = 10 * H ^ 3 * t * t ^ 2 by ring]
      linarith) ha
  linarith [lim]

/-- **A circumscribed sector is at least its share**: sin g = H sin a gives H a ≤ g. -/
theorem out_bound {H a g : ℝ} (hH : 1 ≤ H) (ha : 0 < a) (hap : a < Real.pi / 2) (hg : 0 < g)
    (hp : g < Real.pi / 2) (e : Real.sin g = H * Real.sin a) : H * a ≤ g := by
  have pi0 := Real.pi_pos
  have H0 : 0 < H := by linarith [hH]
  have mono : ∀ {x y : ℝ}, 0 < x → x < Real.pi / 2 → 0 < y → y < Real.pi / 2 →
      Real.sin x ≤ Real.sin y → x ≤ y := fun {x y} x0 x1 y0 y1 h =>
    (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [x0, pi0], x1.le⟩ ⟨by linarith [y0, pi0], y1.le⟩).1 h
  let J : ℝ → ℝ := fun t => Real.arcsin (H * Real.sin t)
  have hs : ∀ t, 0 < t → t ≤ a → 0 < J t ∧ J t < Real.pi / 2 ∧ Real.sin (J t) = H * Real.sin t := by
    intro t t0 t1
    have s0 := Real.sin_pos_of_mem_Ioo (x := t) ⟨t0, by linarith [t1, hap, pi0]⟩
    have s1 := (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [t0, pi0], by linarith [t1, hap]⟩
      ⟨by linarith [ha, pi0], hap.le⟩).2 t1
    have g1 : Real.sin g < 1 := by
      have := Real.strictMonoOn_sin ⟨by linarith [hg, pi0], hp.le⟩ ⟨by linarith [pi0], le_rfl⟩ hp
      rwa [Real.sin_pi_div_two] at this
    have k0 := mul_pos H0 s0
    have k1 : H * Real.sin t < 1 := by linarith [mul_le_mul_of_nonneg_left s1 H0.le, e, g1]
    exact ⟨Real.arcsin_pos.2 k0, Real.arcsin_lt_pi_div_two.2 k1,
      Real.sin_arcsin (by linarith [k0]) k1.le⟩
  obtain ⟨j0, j1, je⟩ := hs a ha le_rfl
  have eg : J a ≤ g := mono j0 j1 hg hp (by rw [je, e])
  refine _root_.le_trans ?_ eg
  refine half_lim (f := J) (fun t t0 t1 => ?_) (fun ε hε => ?_) ha
  · obtain ⟨x0, x1, x2⟩ := hs t t0 t1
    obtain ⟨y0, y1, y2⟩ := hs (t / 2) (by linarith [t0]) (by linarith [t0, t1])
    have sh := Real.sin_pos_of_mem_Ioo (x := t / 2) ⟨by linarith [t0], by linarith [t1, hap, pi0]⟩
    have e2 : Real.sin (J t) = 2 * Real.sin (J (t / 2)) * Real.cos (t / 2) := by
      rw [x2, y2, show Real.sin t = Real.sin (2 * (t / 2)) by ring_nf, Real.sin_two_mul]
      ring
    have b : 2 * J (t / 2) < Real.pi / 2 := by
      by_contra hc
      have hc' := not_lt.1 hc
      have p4 := Real.sin_two_mul (Real.pi / 4)
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at p4
      have sp := Real.sin_pos_of_mem_Ioo (x := Real.pi / 4) ⟨by linarith [pi0], by linarith [pi0]⟩
      have s1 := (Real.strictMonoOn_sin.le_iff_le (a := Real.pi / 4) (b := J (t / 2))
        ⟨by linarith [pi0], by linarith [pi0]⟩ ⟨by linarith [y0, pi0], y1.le⟩).2 (by linarith [hc'])
      have c1 : Real.cos (Real.pi / 4) ≤ Real.cos (t / 2) := by
        rw [← Real.sin_pi_div_two_sub, ← Real.sin_pi_div_two_sub]
        exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [pi0], by linarith [pi0]⟩
          ⟨by linarith [t1, hap, pi0], by linarith [t0]⟩).2 (by linarith [t1, hap])
      have c4 := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4) ⟨by linarith [pi0], by linarith [pi0]⟩
      have k := mul_le_mul s1 c1 c4.le (_root_.le_trans sp.le s1)
      have l : Real.sin (J t) < 1 := by
        have := Real.strictMonoOn_sin ⟨by linarith [x0, pi0], x1.le⟩ ⟨by linarith [pi0], le_rfl⟩ x1
        rwa [Real.sin_pi_div_two] at this
      linarith [k, l, e2, p4]
    refine mono (by linarith [y0]) b x0 x1 ?_
    have jt : t / 2 ≤ J (t / 2) := mono (by linarith [t0]) (by linarith [t0, t1, hap]) y0 y1 (by
      rw [y2]; exact le_mul_of_one_le_left sh.le hH)
    have c1 : Real.cos (J (t / 2)) ≤ Real.cos (t / 2) := by
      rw [← Real.sin_pi_div_two_sub, ← Real.sin_pi_div_two_sub]
      exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [y1, pi0], by linarith [y0]⟩
        ⟨by linarith [t1, hap, pi0], by linarith [t0]⟩).2 (by linarith [jt])
    rw [Real.sin_two_mul, e2]
    exact mul_le_mul_of_nonneg_left c1 (by rw [y2]; positivity)
  · refine ⟨min (1 / (2 * H)) (min 1 (min a (ε / H ^ 3))), by positivity, fun t t0 t1 => ?_⟩
    have m1 := lt_of_lt_of_le t1 (min_le_left _ _)
    have q := lt_of_lt_of_le t1 (min_le_right _ _)
    have m2 := lt_of_lt_of_le q (min_le_left _ _)
    have q' := lt_of_lt_of_le q (min_le_right _ _)
    have m4 := lt_of_lt_of_le q' (min_le_left _ _)
    have m3 := lt_of_lt_of_le q' (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at m1 m3
    obtain ⟨x0, x1, x2⟩ := hs t t0 m4.le
    refine _root_.le_trans (out_small hH t0 (by linarith [m1]) x0 x1 x2) ?_
    have t2 : t ^ 2 ≤ t := by
      have := mul_le_mul_of_nonneg_left m2.le t0.le
      rw [pow_two]; linarith [this]
    have K0 : 0 < H ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left t2 (mul_pos K0 t0).le
    have := mul_le_mul_of_nonneg_right m3.le t0.le
    rw [show H ^ 3 * t ^ 3 = H ^ 3 * t * t ^ 2 by ring]
    linarith

end Real

section Disc

/-! ### The circle between its inscribed and circumscribed polygons -/

theorem cosh_surj {K : ℝ} (hK : 1 < K) : ∃ c, 0 < c ∧ Real.cosh c = K := by
  have h : K ≤ Real.cosh (2 * K) := by
    have a := Real.add_one_le_exp K
    have b := Real.exp_pos (-(2 * K))
    have e : Real.exp (2 * K) = Real.exp K * Real.exp K := by rw [← Real.exp_add]; ring_nf
    have m := mul_le_mul a a (by linarith [hK]) (Real.exp_pos K).le
    rw [Real.cosh_eq, e]
    nlinarith [m, b, sq_nonneg K]
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 * K by linarith [hK])
    Real.continuous_cosh.continuousOn ⟨by rw [Real.cosh_zero]; exact hK.le, h⟩
  refine ⟨c, lt_of_le_of_ne hc.1 (fun k => ?_), e⟩
  rw [← k, Real.cosh_zero] at e
  linarith [e, hK]

theorem cosh_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : Real.cosh x = Real.cosh y) : x = y := by
  have key : ∀ {x y : ℝ}, 0 < x → x < y → Real.cosh x < Real.cosh y := by
    intro x y hx h
    have b := Real.cosh_pos x
    have c1 := LFrame.sinh_pos_of_pos (show 0 < y - x by linarith [h])
    have s := LFrame.sinh_pos_of_pos hx
    have k := Real.cosh_add (y - x) x
    rw [sub_add_cancel] at k
    have l : 1 ≤ Real.cosh (y - x) := by
      nlinarith [Real.cosh_sq (y - x), Real.cosh_pos (y - x), sq_nonneg (Real.sinh (y - x))]
    have m := mul_le_mul_of_nonneg_right l b.le
    linarith [k, m, mul_pos c1 s]
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (key hx h).ne
  · exact h
  · exact absurd e (key hy h).ne'

theorem one_lt_cosh {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  nlinarith [Real.cosh_sq x, Real.cosh_pos x, pow_pos (LFrame.sinh_pos_of_pos hx) 2]

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {d : P → P → ℝ} (t : Trig G (ang ax Φ) d)
include ax h9 t

/-- The cosine: cos α · sinh c = cosh a · sinh b. -/
theorem trig_cos (hS : G.SPar) {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    Real.cos (Real.pi / 2 * ang ax Φ B A C) * Real.sinh (d A B) =
      Real.cosh (d B C) * Real.sinh (d A C) := by
  have r := right_range ax h9 Φ hS n p
  obtain ⟨A', B', C', n', p', e'⟩ := right_exists ax h9 Φ
    (show 0 < 1 - ang ax Φ B A C by linarith [r.2.1, r.2.2])
    (show 1 - ang ax Φ B A C < 1 by linarith [r.1])
  have k := t.compl n p n' p' e'
  have s := trig_sin ax h9 Φ t hS n' p'
  have sc' := trig_sinh_pos ax Φ t (ncne ax n').2.1
  rw [s, mul_div_cancel_right₀ _ sc'.ne', e', show Real.pi / 2 * (1 - ang ax Φ B A C) =
    Real.pi / 2 - Real.pi / 2 * ang ax Φ B A C by ring, Real.sin_pi_div_two_sub] at k
  exact k

/-- **A right triangle seen from a**: let a be the angle at a and g = a + z (z the defect), in
radians; g is the complement of the angle at b.  Then tan g = cosh c · tan a, sin g = cosh b · sin a. -/
theorem sector (hS : G.SPar) {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) {a g : ℝ}
    (ea : a = Real.pi / 2 * ang ax Φ B A C) (eg : g = a + Real.pi / 2 * defect ax Φ A C B) :
    0 < a ∧ a < g ∧ g < Real.pi / 2 ∧ g = Real.pi / 2 - Real.pi / 2 * ang ax Φ A B C ∧
      Real.sin g * Real.cos a = Real.cosh (d A B) * Real.sin a * Real.cos g ∧
      Real.sin g = Real.cosh (d A C) * Real.sin a := by
  have pi0 := Real.pi_pos
  have r := right_range ax h9 Φ hS n p
  have D := defect_right ax h9 Φ hS n p
  have e1 := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  rw [e1] at D
  have g' : g = Real.pi / 2 - Real.pi / 2 * ang ax Φ A B C := by rw [eg, ea, D.1]; ring
  have nB : ¬ G.Col B C A := fun k => n (by cp ax k)
  have pB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have s1 := trig_sin ax h9 Φ t hS n p
  have s2 := trig_sin ax h9 Φ t hS nB pB
  have c1 := trig_cos ax h9 Φ t hS n p
  have c2 := trig_cos ax h9 Φ t hS nB pB
  have cm : ∀ X Y : P, d X Y = d Y X := fun X Y => t.cong (ax.h1 X Y)
  rw [cm B A] at s2 c2
  have k2 := t.pyth n p
  have sc := (trig_sinh_pos ax Φ t (ncne ax n).2.1).ne'
  have a0 : 0 < a := by rw [ea]; exact mul_pos (half_pos pi0) r.1
  have ag : a < g := by rw [eg]; linarith [mul_pos (half_pos pi0) D.2]
  have gp : g < Real.pi / 2 := by rw [g']; linarith [mul_pos (half_pos pi0) r.2.1]
  have sg : Real.sin g = Real.cos (Real.pi / 2 * ang ax Φ A B C) := by
    rw [g', Real.sin_pi_div_two_sub]
  have cg : Real.cos g = Real.sin (Real.pi / 2 * ang ax Φ A B C) := by
    rw [g', Real.cos_pi_div_two_sub]
  refine ⟨a0, ag, gp, g', ?_, ?_⟩
  · rw [sg, cg, ea]
    apply mul_right_cancel₀ sc
    apply mul_right_cancel₀ sc
    set x := Real.cos (Real.pi / 2 * ang ax Φ B A C)
    set y := Real.cos (Real.pi / 2 * ang ax Φ A B C)
    set u := Real.sin (Real.pi / 2 * ang ax Φ B A C)
    set v := Real.sin (Real.pi / 2 * ang ax Φ A B C)
    rw [show y * x * Real.sinh (d A B) * Real.sinh (d A B) =
        (y * Real.sinh (d A B)) * (x * Real.sinh (d A B)) by ring,
      show Real.cosh (d A B) * u * v * Real.sinh (d A B) * Real.sinh (d A B) =
        Real.cosh (d A B) * ((u * Real.sinh (d A B)) * (v * Real.sinh (d A B))) by ring,
      c1, c2, ← s1, ← s2, k2]
    ring
  · rw [sg, ea]
    apply mul_right_cancel₀ sc
    rw [c2, mul_assoc, ← s1]

/-- A right triangle with a given hypotenuse and angle. -/
theorem right_hyp {w x : ℝ} (h0 : 0 < w) (h1 : w < 1) (hx : 0 < x) :
    ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ ang ax Φ B A C = w ∧ d A B = x := by
  obtain ⟨A, B0, C0, n, p, e⟩ := right_exists ax h9 Φ h0 h1
  obtain ⟨B, oB, eB⟩ := t.lay (ncne ax n).2.1 hx
  have ac := acute_of_ang ax Φ h9 (A := B0) (B := A) (C := C0) (fun k => n (by cp ax k))
    (by rw [e]; exact h1)
  obtain ⟨C, oC, cC, pC, nC⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (X := B0) (Y := A) (Z := C0) (Pp := B) n ac oB
  have n' : ¬ G.Col A C B := fun k => nC (c3 ax oC.1.symm (cll ax _ _) (by cp ax cC) k)
  exact ⟨A, B, C, n', pC A (cll ax _ _),
    by rw [← ang_out ax Φ (fun k => n (by cp ax k)) oB oC]; exact e, eB⟩

/-- **A right triangle with given angles** a and ½π − g (radians), a < g: it exists in S. -/
theorem right_angles (hS : G.SPar) {a g : ℝ} (h0 : 0 < a) (hag : a < g) (hg : g < Real.pi / 2) :
    ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ Real.pi / 2 * ang ax Φ B A C = a ∧
      a + Real.pi / 2 * defect ax Φ A C B = g := by
  have pi0 := Real.pi_pos
  have sa := Real.sin_pos_of_mem_Ioo ⟨h0, by linarith [hag, hg, pi0]⟩
  have ca := Real.cos_pos_of_mem_Ioo (x := a) ⟨by linarith [h0, pi0], by linarith [hag, hg]⟩
  have cg := Real.cos_pos_of_mem_Ioo (x := g) ⟨by linarith [h0, hag, pi0], hg⟩
  have df := Real.sin_pos_of_mem_Ioo (x := g - a) ⟨by linarith [hag], by linarith [h0, hg, pi0]⟩
  rw [Real.sin_sub] at df
  have K1 : 1 < Real.sin g * Real.cos a / (Real.sin a * Real.cos g) := by
    rw [one_lt_div (mul_pos sa cg)]; linarith [df]
  obtain ⟨c, c0, ec⟩ := cosh_surj K1
  obtain ⟨A, B, C, n, p, eA, eB⟩ := right_hyp ax h9 Φ t (w := 2 / Real.pi * a) (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_one pi0]; linarith [hag, hg]) c0
  have ea : a = Real.pi / 2 * ang ax Φ B A C := by rw [eA]; field_simp
  obtain ⟨-, q1, q2, -, q4, -⟩ := sector ax h9 Φ t hS n p ea rfl
  set g' := a + Real.pi / 2 * defect ax Φ A C B
  refine ⟨A, B, C, n, p, ea.symm, ?_⟩
  rw [eB, ec] at q4
  have z : Real.sin (g' - g) = 0 := by
    rw [Real.sin_sub]
    field_simp [ca.ne'] at q4
    linear_combination q4
  have := Real.injOn_sin ⟨by linarith [q1, h0, hg], by linarith [q2, h0, hag]⟩
    (⟨by linarith [pi0], by linarith [pi0]⟩ : (0:ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (z.trans Real.sin_zero.symm)
  change g' = g
  linarith [this]

omit t in
/-- Doubling a right triangle over its leg ac: an isosceles triangle with twice the angle at a and
twice the area. -/
theorem iso_of_right {μ : P → P → P → ℝ} (m : IsArea G μ) {A B C : P} (n : ¬ G.Col A C B)
    {Q : P} (mQ : G.Midpoint C B Q) (eQ : G.Cong A B A Q) : ¬ G.Col B A Q ∧
      ang ax Φ B A Q = 2 * ang ax Φ B A C ∧ μ A B Q = 2 * μ A C B := by
  have hCB := (ncne ax n).2.2
  have hQC : Q ≠ C := half_ne ax mQ hCB.symm
  have hBQ : B ≠ Q := fun k => hCB (by rw [← k] at mQ; exact (ax.h6 _ _ mQ.1).symm)
  have nT : ¬ G.Col A B Q := fun k => n (c3 ax hBQ (by cp ax k) (by cb ax mQ.1) (cll ax _ _))
  have s1 := ang_split ax h9 Φ nT mQ.1 hCB hQC.symm
  have s2 := ang_cong ax Φ (X := C) (Y := A) (Z := Q) (X' := C) (Y' := A) (Z' := B)
    (fun k => nT (c3 ax hQC.symm (by cp ax k) (by cb ax mQ.1) (crr ax _ _)))
    (cong_refl ax.h1 ax.h2 _ _) (by cg ax eQ) (by cg ax (mQ.2))
  have s3 := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have a1 := madd ax m A mQ.1
  have a2 := mcongr ax m (cong_refl ax.h1 ax.h2 A C) (show G.Cong A Q A B by cg ax eQ)
    (show G.Cong C Q C B by cg ax (mQ.2))
  have a3 := mflip ax m A B C
  exact ⟨fun k => nT (by cp ax k), by linarith [s1, s2, s3], by linarith [a1, a2, a3]⟩


omit ax h9 t in
/-- The area of an inscribed polygon, cut at the centre: isosceles triangles with legs r, their
angles at the centre together 4R. -/
def InPoly (T : Tarski P) (α μ : P → P → P → ℝ) (l : P → P → ℝ) (r a : ℝ) : Prop :=
  ∃ (n : ℕ) (O A B : ℕ → P), (∀ k ∈ Finset.range n, ¬ T.Col (A k) (O k) (B k) ∧
    l (O k) (A k) = r ∧ T.Cong (O k) (A k) (O k) (B k)) ∧
    ∑ k ∈ Finset.range n, α (A k) (O k) (B k) = 4 ∧
    a = ∑ k ∈ Finset.range n, μ (O k) (A k) (B k)

/-- The area of a circumscribed polygon, cut at the centre by the radii to the points of contact
and the lines to the vertices: right triangles with the leg r, their angles at the centre
together 4R. -/
def OutPoly (T : Tarski P) (α μ : P → P → P → ℝ) (l : P → P → ℝ) (r a : ℝ) : Prop :=
  ∃ (n : ℕ) (O A B : ℕ → P), (∀ k ∈ Finset.range n, ¬ T.Col (O k) (A k) (B k) ∧
    T.Per (O k) (A k) (B k) ∧ l (O k) (A k) = r) ∧
    ∑ k ∈ Finset.range n, α (A k) (O k) (B k) = 4 ∧
    a = ∑ k ∈ Finset.range n, μ (O k) (A k) (B k)

/-- **The area of the circle of radius r**: the number not less than any inscribed polygon and not
greater than any circumscribed one (Archimedes). -/
def DiscArea (T : Tarski P) (α μ : P → P → P → ℝ) (l : P → P → ℝ) (r c : ℝ) : Prop :=
  (∀ a, InPoly T α μ l r a → a ≤ c) ∧ ∀ a, OutPoly T α μ l r a → c ≤ a

end Disc

section DiscArea

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {μ : P → P → P → ℝ}
  (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))
include ax h9 hi t hμ

/-- An isosceles triangle with legs r is at most its share of the circle. -/
theorem in_piece (hS : G.SPar) {O A B : P} {r : ℝ} (hr : 0 < r) (n : ¬ G.Col A O B)
    (e : l O A = r) (c : G.Cong O A O B) :
    μ O A B ≤ i ^ 2 * (Real.cosh (r / i) - 1) * (Real.pi / 2 * ang ax Φ A O B) := by
  have m := defect_isArea ax h9 Φ hS
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
  have hAB := (ncne ax n).2.1
  have hMA : M ≠ A := fun e => hAB (by rw [e] at mM; exact ax.h3 _ _ _ (by cg ax (mM.2)))
  have nM : ¬ G.Col O M A := fun k => n (c3 ax hMA.symm (cll ax _ _) (by cp ax k) (by cb ax mM.1))
  have pM : G.Per O M A := ⟨B, mM, c⟩
  obtain ⟨-, a1, a2⟩ := iso_of_right ax h9 Φ m nM mM c
  obtain ⟨b1, b2, b3, -, b5, -⟩ := sector ax h9 Φ t hS nM pM rfl rfl
  have b := in_bound (one_lt_cosh (div_pos hr hi)).le b1 (by linarith [b2, b3])
    (by linarith [b1, b2]) b3 (by simp only [e] at b5; exact b5)
  rw [hμ, a2, a1]
  have i2 := pow_pos hi 2
  have := mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * i ^ 2 by linarith [i2])
  linarith [this]

/-- A right triangle with the leg r is at least its share of the circle. -/
theorem out_piece (hS : G.SPar) {O A B : P} {r : ℝ} (hr : 0 < r) (n : ¬ G.Col O A B)
    (p : G.Per O A B) (e : l O A = r) :
    i ^ 2 * (Real.cosh (r / i) - 1) * (Real.pi / 2 * ang ax Φ A O B) ≤ μ O A B := by
  obtain ⟨b1, b2, b3, -, -, b6⟩ := sector ax h9 Φ t hS n p rfl rfl
  have b := out_bound (one_lt_cosh (div_pos hr hi)).le b1 (by linarith [b2, b3])
    (by linarith [b1, b2]) b3 (by simp only [e] at b6; exact b6)
  rw [ang_comm ax Φ (X := A) (Y := O) (Z := B) n, hμ]
  have := mul_le_mul_of_nonneg_left b (pow_pos hi 2).le
  linarith [this]

/-- Regular inscribed polygons come as near as we please. -/
theorem in_regular (hS : G.SPar) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 3 ≤ N)
    (hH : Real.cosh (r / i) * (Real.pi / N) ≤ 1 / 4) :
    ∃ a, InPoly G (ang ax Φ) μ l r a ∧ |a - 2 * Real.pi * i ^ 2 * (Real.cosh (r / i) - 1)| ≤
      20 * Real.pi * i ^ 2 * Real.cosh (r / i) ^ 3 * (Real.pi / N) ^ 2 := by
  have N3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ) < N := by linarith [N3]
  obtain ⟨A, B, C, n, p, eA, eB⟩ := right_hyp ax h9 Φ t (w := 2 / N) (by positivity)
    (by rw [div_lt_one N0]; linarith [N3]) (div_pos hr hi)
  have m := defect_isArea ax h9 Φ hS
  obtain ⟨Q, mQ, eQ⟩ := id p
  obtain ⟨nT, a1, a2⟩ := iso_of_right ax h9 Φ m n mQ eQ
  have ea : Real.pi / N = Real.pi / 2 * ang ax Φ B A C := by rw [eA]; field_simp
  obtain ⟨b1, b2, b3, -, b5, -⟩ := sector ax h9 Φ t hS n p ea rfl
  have b := in_small (one_lt_cosh (div_pos hr hi)).le b1 hH (by linarith [b1, b2]) b3
    (by rw [eB] at b5; exact b5)
  refine ⟨_, ⟨N, fun _ => A, fun _ => B, fun _ => Q, fun _ _ => ⟨nT, ?_, eQ⟩, ?_, rfl⟩, ?_⟩
  · exact (div_left_inj₀ hi.ne').1 eB
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, a1, eA]; field_simp; norm_num
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ, a2]
    have e : (N:ℝ) * (i ^ 2 * (Real.pi / 2 * (2 * defect ax Φ A C B))) -
        2 * Real.pi * i ^ 2 * (Real.cosh (r / i) - 1) = 2 * N * i ^ 2 *
        (Real.pi / N + Real.pi / 2 * defect ax Φ A C B - Real.cosh (r / i) * (Real.pi / N)) := by
      field_simp; ring
    have k : 0 < 2 * N * i ^ 2 := by positivity
    rw [e, abs_mul, abs_of_pos k]
    have q := mul_le_mul_of_nonneg_left b k.le
    refine _root_.le_trans q (_root_.le_of_eq ?_)
    field_simp; ring

/-- Regular circumscribed polygons come as near as we please. -/
theorem out_regular (hS : G.SPar) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 3 ≤ N)
    (hH : Real.cosh (r / i) * (Real.pi / N) ≤ 1 / 4) :
    ∃ a, OutPoly G (ang ax Φ) μ l r a ∧ |a - 2 * Real.pi * i ^ 2 * (Real.cosh (r / i) - 1)| ≤
      20 * Real.pi * i ^ 2 * Real.cosh (r / i) ^ 3 * (Real.pi / N) ^ 2 := by
  have pi0 := Real.pi_pos
  have N3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ) < N := by linarith [N3]
  set H := Real.cosh (r / i) with hHd
  have H1 : 1 < H := one_lt_cosh (div_pos hr hi)
  have a0 : 0 < Real.pi / N := div_pos pi0 N0
  have a1 : Real.pi / N ≤ 1 / 4 := by nlinarith [H1, a0, hH]
  have s0 : 0 < Real.sin (Real.pi / N) := Real.sin_pos_of_pos_of_le_one a0 (by linarith [a1])
  have s1 : H * Real.sin (Real.pi / N) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (sin_le_self a0.le) (show 0 ≤ H by linarith [H1])
    linarith [this, hH]
  have s2 : Real.sin (Real.pi / N) < H * Real.sin (Real.pi / N) := lt_mul_of_one_lt_left s0 H1
  have sG := Real.sin_arcsin (x := H * Real.sin (Real.pi / N)) (by linarith [s0, s2]) (by linarith [s1])
  have G0 := Real.arcsin_pos.2 (show 0 < H * Real.sin (Real.pi / N) by linarith [s0, s2])
  have G1 := Real.arcsin_lt_pi_div_two.2 (show H * Real.sin (Real.pi / N) < 1 by linarith [s1])
  set g := Real.arcsin (H * Real.sin (Real.pi / N))
  have ag : Real.pi / N < g :=
    (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [a0, pi0], by linarith [a1, Real.two_le_pi]⟩
      ⟨by linarith [G0, pi0], G1.le⟩).1 (by rw [sG]; exact s2)
  obtain ⟨A, B, C, n, p, ea, eg⟩ := right_angles ax h9 Φ t hS a0 ag G1
  obtain ⟨-, -, -, -, -, b6⟩ := sector ax h9 Φ t hS n p ea.symm eg.symm
  have leg : l A C = r := by
    have : Real.cosh (l A C / i) = Real.cosh (r / i) := by
      rw [sG] at b6
      exact (mul_right_cancel₀ s0.ne' b6).symm
    exact (div_left_inj₀ hi.ne').1 (cosh_inj (t.pos (ncne ax n).1) (div_pos hr hi) this)
  have b := out_small H1.le a0 (by linarith [hH]) G0 G1 sG
  have an : ang ax Φ C A B = 2 / N := by
    rw [ang_comm ax Φ n]
    have : Real.pi / 2 * ang ax Φ B A C = Real.pi / 2 * (2 / N) := by rw [ea]; field_simp
    exact mul_left_cancel₀ (half_pos pi0).ne' this
  refine ⟨_, ⟨2 * N, fun _ => A, fun _ => C, fun _ => B, fun _ _ => ⟨n, p, leg⟩, ?_, rfl⟩, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, an]; push_cast; field_simp; norm_num
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ]
    have e : ((2 * N : ℕ) : ℝ) * (i ^ 2 * (Real.pi / 2 * defect ax Φ A C B)) -
        2 * Real.pi * i ^ 2 * (H - 1) = 2 * N * i ^ 2 * (g - H * (Real.pi / N)) := by
      rw [← eg]; push_cast; field_simp; ring
    have k : 0 < 2 * N * i ^ 2 := by positivity
    rw [e, abs_mul, abs_of_pos k]
    have q := mul_le_mul_of_nonneg_left b k.le
    have z : 2 * N * i ^ 2 * (H ^ 3 * (Real.pi / N) ^ 3) =
        2 * Real.pi * i ^ 2 * H ^ 3 * (Real.pi / N) ^ 2 := by field_simp
    have w : 0 < Real.pi * i ^ 2 * H ^ 3 * (Real.pi / N) ^ 2 := by positivity
    linarith [q, z, w]

/-- **Bolyai, Appendix §32.IV**: the circle of radius r has the area
πi²(e^{r/i} − 2 + e^{−r/i}) = 4πi² sinh²(r/2i), and no other number lies between its inscribed and
its circumscribed polygons. -/
theorem disc_area (hS : G.SPar) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    DiscArea G (ang ax Φ) μ l r c ↔
      c = Real.pi * i ^ 2 * (Real.exp (r / i) - 2 + Real.exp (-(r / i))) := by
  have pi0 := Real.pi_pos
  have form : Real.pi * i ^ 2 * (Real.exp (r / i) - 2 + Real.exp (-(r / i))) =
      2 * Real.pi * i ^ 2 * (Real.cosh (r / i) - 1) := by rw [Real.cosh_eq]; ring
  rw [form]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have g := abs_pos.2 (sub_ne_zero.2 hne)
    set H := Real.cosh (r / i) with hHd
    set K := 20 * Real.pi * i ^ 2 * H ^ 3 with hK
    have K0 : 0 < K := by positivity
    set D := |c - 2 * Real.pi * i ^ 2 * (H - 1)|
    obtain ⟨N, hN⟩ := exists_nat_gt (3 + 4 * H * Real.pi + K * Real.pi / D + Real.pi)
    have q1 : 0 < 4 * H * Real.pi := by positivity
    have q2 : 0 < K * Real.pi / D := by positivity
    have N3 : (3:ℝ) < N := by linarith [hN, q1, q2, pi0]
    have N0 : (0:ℝ) < N := by linarith [N3]
    have N3' : 3 ≤ N := by exact_mod_cast N3.le
    have c1 : H * (Real.pi / N) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ N0]; linarith [hN, q1, q2, pi0]
    have c2 : Real.pi / N ≤ 1 := by rw [div_le_one N0]; linarith [hN, q1, q2]
    have c3 : K * (Real.pi / N) < D := by
      rw [← mul_div_assoc, div_lt_iff₀ N0]
      have : K * Real.pi / D < N := by linarith [hN, q1, pi0]
      rw [div_lt_iff₀ g] at this
      linarith [this]
    have c4 : K * (Real.pi / N) ^ 2 ≤ K * (Real.pi / N) := by
      apply mul_le_mul_of_nonneg_left _ K0.le
      have := mul_le_mul_of_nonneg_left c2 (div_pos pi0 N0).le
      rw [pow_two]; linarith [this]
    obtain ⟨x, hx, ex⟩ := in_regular ax h9 Φ hi t hμ hS hr N3' c1
    obtain ⟨y, hy, ey⟩ := out_regular ax h9 Φ hi t hμ hS hr N3' c1
    have k1 := h1 x hx
    have k2 := h2 y hy
    rw [abs_le] at ex ey
    have : D ≤ K * (Real.pi / N) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [k1, k2, ex.1, ey.2]
    linarith [this, c3, c4]
  · intro e
    rw [e]
    constructor
    · rintro a ⟨n, O, A, B, h, s, rfl⟩
      refine _root_.le_trans (Finset.sum_le_sum fun k hk =>
        in_piece ax h9 Φ hi t hμ hS hr (h k hk).1 (h k hk).2.1 (h k hk).2.2) ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, s]
      exact _root_.le_of_eq (by ring)
    · rintro a ⟨n, O, A, B, h, s, rfl⟩
      refine _root_.le_trans ?_ (Finset.sum_le_sum fun k hk =>
        out_piece ax h9 Φ hi t hμ hS hr (h k hk).1 (h k hk).2.1 (h k hk).2.2)
      rw [← Finset.mul_sum, ← Finset.mul_sum, s]
      exact _root_.le_of_eq (by ring)

/-- **□ = πi²**: triangles come as near to πi² as we please. -/
theorem tri_near (hS : G.SPar) {ε : ℝ} (hε : 0 < ε) :
    ∃ A B C : P, ¬ G.Col A B C ∧ Real.pi * i ^ 2 - ε < μ A B C := by
  have pi0 := Real.pi_pos
  obtain ⟨a, a0, a1, a2⟩ : ∃ a : ℝ, 0 < a ∧ a < Real.pi / 4 ∧ 4 * i ^ 2 * a < ε := by
    refine ⟨min (Real.pi / 8) (ε / (8 * i ^ 2)), lt_min (by linarith [pi0]) (by positivity), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [pi0])
    · have := min_le_right (Real.pi / 8) (ε / (8 * i ^ 2))
      rw [le_div_iff₀ (by positivity)] at this
      linarith [this, hε]
  obtain ⟨A, B, C, n, p, -, eg⟩ := right_angles ax h9 Φ t hS a0
    (show a < Real.pi / 2 - a by linarith [a1]) (by linarith [a0])
  have m := defect_isArea ax h9 Φ hS
  obtain ⟨Q, mQ, eQ⟩ := id p
  obtain ⟨nT, -, e2⟩ := iso_of_right ax h9 Φ m n mQ eQ
  refine ⟨A, B, Q, fun k => nT (by cp ax k), ?_⟩
  rw [hμ, e2, show Real.pi / 2 * (2 * defect ax Φ A C B) = Real.pi - 4 * a by linarith [eg]]
  linarith [a2]

/-- **The circle squared** (§43): there is a triangle with the angles R, ½R, ¼R; eight of it make
πi², and so does the circle of radius 2i log ½(1 + √5). -/
theorem circle_squared (hS : G.SPar) :
    (∃ A B C : P, ¬ G.Col A C B ∧ ang ax Φ A C B = 1 ∧ ang ax Φ B A C = 1 / 2 ∧
      ang ax Φ A B C = 1 / 4 ∧ 8 * μ A C B = Real.pi * i ^ 2) ∧
    DiscArea G (ang ax Φ) μ l (2 * i * Real.log ((1 + Real.sqrt 5) / 2)) (Real.pi * i ^ 2) := by
  have pi0 := Real.pi_pos
  constructor
  · obtain ⟨A, B, C, n, p, ea, eg⟩ := right_angles ax h9 Φ t hS
      (show 0 < Real.pi / 4 by linarith [pi0]) (show Real.pi / 4 < 3 * Real.pi / 8 by linarith [pi0])
      (by linarith [pi0])
    obtain ⟨-, -, -, b4, -, -⟩ := sector ax h9 Φ t hS n p ea.symm eg.symm
    have h2 := (half_pos pi0).ne'
    refine ⟨A, B, C, n, ang_right ax h9 Φ p (ncne ax n).1 (ncne ax n).2.2.symm,
      mul_left_cancel₀ h2 (by linarith [ea]), mul_left_cancel₀ h2 (by linarith [b4]), ?_⟩
    rw [hμ, show Real.pi / 2 * defect ax Φ A C B = Real.pi / 8 by linarith [eg]]
    ring
  · have s5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have s0 := Real.sqrt_nonneg 5
    have s1 : 1 < (1 + Real.sqrt 5) / 2 := by nlinarith [s5, s0]
    have f0 : 0 < (1 + Real.sqrt 5) / 2 := by linarith [s1]
    rw [disc_area ax h9 Φ hi t hμ hS (mul_pos (by linarith [hi]) (Real.log_pos s1))]
    have e : 2 * i * Real.log ((1 + Real.sqrt 5) / 2) / i =
        Real.log ((1 + Real.sqrt 5) / 2) + Real.log ((1 + Real.sqrt 5) / 2) := by field_simp; ring
    rw [e, Real.exp_neg, Real.exp_add, Real.exp_log f0]
    have k : (1 + Real.sqrt 5) / 2 * ((1 + Real.sqrt 5) / 2) = (3 + Real.sqrt 5) / 2 := by
      linear_combination s5 / 4
    have k' : ((3 + Real.sqrt 5) / 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
      linear_combination -s5 / 4
    rw [k, k']
    ring

end DiscArea

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §32.IV and the end of §43: the circle in S, squared.**  Let i be the length
of §30 and μ an area in a plane of S, flat in the small (so μ = i²z, `bolyai_43`).  Then:
* **⊙r = πi²(e^{r/i} − 2 + e^{−r/i})**: this is the one number not less than any polygon inscribed in
  the circle of radius r and not greater than any circumscribed one;
* **□ = πi²** is the limit of the triangles: all are smaller, and some come as near as we please;
* there is a triangle with the angles R, ½R, ¼R, **eight of it make □**, and the circle of radius
  2i log ½(1 + √5) has the same area: "habeturque aut Axioma XI Euclidis verum, aut quadratura
  circuli geometrica".
Hypotheses as in §31 and §43. -/
theorem bolyai_43_circle (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
        {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
          {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
        FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
        (∀ {r : ℝ}, 0 < r → ∀ c : ℝ, DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ
          (fun X Y => (L.amFrame ax).len ax X.1 Y.1) r c ↔
            c = Real.pi * i ^ 2 * (Real.exp (r / i) - 2 + Real.exp (-(r / i)))) ∧
        ((∀ A B C, μ A B C < Real.pi * i ^ 2) ∧
          ∀ {ε : ℝ}, 0 < ε → ∃ A B C, ¬ (G.planeG P0 Q0).Col A B C ∧
            Real.pi * i ^ 2 - ε < μ A B C) ∧
        (∃ A B C, ¬ (G.planeG P0 Q0).Col A C B ∧ Φ.ameas axT A C B = 1 ∧
          Φ.ameas axT B A C = 1 / 2 ∧ Φ.ameas axT A B C = 1 / 4 ∧ 8 * μ A C B = Real.pi * i ^ 2) ∧
        DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
          (2 * i * Real.log ((1 + Real.sqrt 5) / 2)) (Real.pi * i ^ 2) := by
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31 ax hup hn hS hArc hcb hsb
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {μ} m hf => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  have e := area_unit axT h9 Φ hi t hT m hf
  have sq := circle_squared axT h9 Φ hi t e hT
  refine ⟨fun hr c => disc_area axT h9 Φ hi t e hT hr c, ⟨fun A B C => ?_, fun hε =>
    tri_near axT h9 Φ hi t e hT hε⟩, sq.1, sq.2⟩
  by_cases n : (G.planeG P0 Q0).Col A B C
  · rw [m.zero n]
    have := Real.pi_pos
    positivity
  · have a1 := Φ.ameas_pos axT h9 (A := B) (B := A) (C := C) n
    have a2 := Φ.ameas_nonneg axT A B C
    have a3 := Φ.ameas_nonneg axT A C B
    have z : defect axT Φ A B C < 2 := by
      rw [defect_nc axT Φ n]
      simp only [ang]
      linarith [a1, a2, a3]
    rw [e]
    have := mul_lt_mul_of_pos_left z (mul_pos (pow_pos hi 2) (half_pos Real.pi_pos))
    linarith [this]

end LFrame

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
open Bolyai.Absolute.Tarski in
#print axioms LFrame.bolyai_43
open Bolyai.Absolute.Tarski in
#print axioms LFrame.bolyai_43_circle
