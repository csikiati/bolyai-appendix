import Bolyai.OnF

/-!
# F is Euclid's plane (§21)

`bolyai_21_F`: in absolute space the surface F of an axis, with its L-lines as lines and its chords
as distances (`geomF`), satisfies all of Tarski's axioms of the plane, Axiom XI included.  It is not
assumed whether space is Σ or S.  With `bolyai_37` every construction of Euclid's plane can be
carried out on F with ordinary ruler and compass.

* `cross`, `hit`: order on F is the order in which the axes cross a chord.  Pasch's axiom and
  Dedekind's come from those of space in this way (`F_a7`, `F_a11`).
* `F_a4`, `F_a5`: extending an L-line, and side–angle–side by an isometry of space.
* Axiom XI: were F an S, it would hold three points on no line and on no circle (`no_circle_S`).
  But the planes bisecting two chords from a point meet (§10), so three points of F on no L-line
  are always on a circle of F (`F_circle`).  So F is a Σ, and there Axiom XI holds in Tarski's form
  (`a10_of_sigma`: the parallel to bc through t meets both sides of the angle).
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### In the plane: Σ is Axiom XI, and circles through three points -/

section PlaneXI

variable (ax : G.Abs) (h9 : G.A9)
include ax h9

/-- In Σ a parallel runs both ways: if tn ∥ db, then the opposite ray tn' is parallel to the
opposite ray dc. -/
theorem sigma_opp (hS : ¬ G.SPar) {T N N' D B C : P} (h : G.BolyaiPar T N D B) (bN : G.Bet N T N')
    (hN' : N' ≠ T) (bC : G.Bet B D C) (hC : C ≠ D) : G.BolyaiPar T N' D C := by
  obtain ⟨Φ⟩ := aframe_exists ax
  have nDB : ¬ G.Col D B T := h.1
  have nDC : ¬ G.Col D C T := fun k => nDB (c3 ax hC.symm (cll ax _ _) (by cb ax bC) k)
  obtain ⟨N2, h2⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nDC
  obtain ⟨n1, o1⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  obtain ⟨n2, o2⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h2
  have nN' : ¬ G.Col D T N' := fun k => n1 (by
    have k1 : G.Col T N' D := by cp ax k
    have k2 : G.Col T N' N := by cb ax bN
    exact c3 ax hN'.symm k1 (cll ax _ _) k2)
  have s1 := par_sum_eq ax h9 Φ hS h
  have s2 := par_sum_eq ax h9 Φ hS h2
  have u1 := Φ.ameas_supp ax h9 (A := B) (B := D) (C := T) (D := C) (fun k => nDB (by cp ax k)) bC hC
  have u2 := Φ.ameas_supp ax h9 (A := N) (B := T) (C := D) (D := N') (fun k => n1 (by cp ax k)) bN hN'
  have c1 := ang_comm ax Φ (X := T) (Y := D) (Z := B) (fun k => nDB (by cp ax k))
  have c2 := ang_comm ax Φ (X := D) (Y := T) (Z := N) (fun k => n1 (by cp ax k))
  have k0 : G.CongA D T N2 D T N' := (Φ.conga_iff_ameas_eq ax h9 (fun k => n2 (by cp ax k))
    (fun k => nN' (by cp ax k))).2 (by simp only [ang] at *; linarith [s1, s2, u1, u2, c1, c2])
  -- n₂ and n' are on the side of c
  have nB : ¬ G.Col D T B := fun k => nDB (by cp ax k)
  have t1 : G.TS D T B C := ⟨nB, fun k => nDC (by cp ax k), D, cll ax _ _, bC⟩
  have t2 : G.TS D T N N' := ⟨n1, nN', T, crr ax _ _, bN⟩
  have os : G.OS D T N2 N' := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o2
    ⟨N, l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t1 (os_symm o1))) (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nDC (by cp ax k))), ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2⟩
  exact bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h2 (conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 k0 (os_swap ax.h3 ax.h4 ax.h6 ax.h7 os))

/-- One side of A10: with tn ∥ db and d between a and t, the ray ab meets the ray tn beyond b. -/
theorem xi_side {A B D T N : P} (bT : G.Bet A D T) (hAD : A ≠ D) (n : ¬ G.Col D B A)
    (h : G.BolyaiPar T N D B) : ∃ X, G.Bet A B X ∧ G.Out T X N := by
  have hAT : A ≠ T := fun e => hAD (by rw [← e] at bT; exact ax.h6 _ _ bT)
  obtain ⟨K, hK⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 n
  have nT : ¬ G.Col A K T := fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hK
    (c3 ax hAT (cll ax _ _) (by cp ax k) (by cb ax bT)) (cll ax _ _)
  have hKN := bolyai_7 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hK h nT
  obtain ⟨i, no⟩ := par_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hK (orefl ax (ncne ax n).1.symm)
  have nDK := (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hK).1
  have i' := inangle_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nDK (by cp ax k)) i (⟨hAD.symm, hAT.symm, Or.inl bT⟩ : G.Out A D T)
  obtain ⟨X, r1, r2⟩ := hKN.2.2.2 B i' no
  have hXA : X ≠ A := fun e => by
    rcases r2 with k | k
    · exact hAT (e.symm.trans k)
    · exact bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 hKN (cll ax _ _) (by
        rw [e] at k; have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k; cp ax this)
  have o1 : G.Out A X B := r1.resolve_left hXA
  have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
  have hXT : X ≠ T := fun e => n (by
    rw [e] at c1
    have := c3 ax hAT (by cb ax bT : G.Col A T D) c1 (cll ax _ _)
    exact this)
  have o2 : G.Out T X N := r2.resolve_left hXT
  have c2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2
  -- x is on the side of t of the line db
  have os : G.OS D B T X := os_of_disjoint ax h9 (fun U k1 k2 => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
    (c3 ax hXT.symm (cll ax _ _) c2 k2) k1) (fun k => h.1 k)
    (fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h (by cp ax c2) k)
  have t : G.TS D B A X := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7
    ⟨n, h.1, D, cll ax _ _, bT⟩) os)
  obtain ⟨-, -, U, cU, bU⟩ := t
  have hU : U = B := l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ncne ax n).1 hXA.symm n cU (crr ax _ _) (by cb ax bU) c1
  rw [hU] at bU
  exact ⟨X, bU, o2⟩

/-- **In Σ Axiom XI holds in Tarski's form** (A10): through a point t inside an angle there is a line
that meets both sides; here the parallel to bc through t. -/
theorem a10_of_sigma (hS : ¬ G.SPar) : G.A10 := by
  intro A B C D T bT bD hAD
  by_cases hDT : D = T
  · rw [← hDT]; exact ⟨B, C, betr ax _ _, betr ax _ _, bD⟩
  by_cases hDB : D = B
  · refine ⟨T, C, by rw [← hDB]; exact bT, betr ax _ _, betl ax _ _⟩
  by_cases hDC : D = C
  · refine ⟨B, T, betr ax _ _, by rw [← hDC]; exact bT, betr ax _ _⟩
  by_cases n : G.Col D B A
  · -- everything on one line
    have line : ∀ {B C : P}, G.Bet B D C → G.Out D T B → ∃ X, G.Bet A B X ∧ G.Bet X T C := by
      intro B C bD o
      rcases o.2.2 with b | b
      · exact ⟨B, betr ax _ _, bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax b) bD⟩
      · exact ⟨T, bs ax (bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs ax b) (bs ax bT)), betl ax _ _⟩
    have cT : G.Col T D B := by
      have k1 : G.Col A D B := by cp ax n
      have := c3 ax hAD (by cb ax bT : G.Col A D T) (crr ax _ _) k1
      exact this
    by_cases b : G.Bet T D B
    · have o : G.Out D T C := out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm hDT) (Ne.symm hDC) (Ne.symm hDB) b (bs ax bD)
      obtain ⟨Y, y1, y2⟩ := line (bs ax bD) o
      exact ⟨B, Y, betr ax _ _, y1, bs ax y2⟩
    · obtain ⟨X, x1, x2⟩ := line bD (out_of_col ax.h3 ax.h4 ax.h6 ax.h7 (Ne.symm hDT) (Ne.symm hDB) cT b)
      exact ⟨X, C, x1, betr ax _ _, x2⟩
  have nT : ¬ G.Col D B T := fun k => n (c3 ax hDT (cll ax _ _) (by cp ax k) (by cb ax bT))
  have nC : ¬ G.Col D C A := fun k => n (c3 ax hDC (cll ax _ _) (by cb ax bD) k)
  obtain ⟨N, h⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nT
  obtain ⟨N', bN, hN'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 N T
  have h' := sigma_opp ax h9 hS h bN hN'.symm bD (Ne.symm hDC)
  obtain ⟨X, x1, x2⟩ := xi_side ax h9 bT hAD n h
  obtain ⟨Y, y1, y2⟩ := xi_side ax h9 bT hAD nC h'
  exact ⟨X, Y, x1, y1, bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm y2) (bs ax
    (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm x2) bN)))⟩

/-- **In S there are three points on no line and on no circle** (b ≏ a and c ≏ a: the perpendicular
bisectors of ab and ac are parallel). -/
theorem no_circle_S (hS : G.SPar) :
    ∃ A B C : P, ¬ G.Col A B C ∧ ¬ ∃ F, G.Cong F A F B ∧ G.Cong F A F C := by
  -- the perpendicular bisector of ab is parallel to am and holds all points equally far from a and b
  have bis : ∀ {A M B N : P}, G.Corr B N A M → ∃ D X, G.Midpoint D A B ∧ G.BolyaiPar D X A M ∧
      ∀ F, G.Cong F A F B → G.Col D X F := by
    intro A M B N h
    have sA := bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 h.1
    have hAB := h.2.1
    obtain ⟨D, mD⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
    have hDA : D ≠ A := fun e => hAB (by rw [e] at mD; exact ax.h3 _ _ _ (by have := mD.2; cg ax this))
    have cD : G.Col A B D := by cb ax mD.1
    have nD : ¬ G.Col D A M := fun k => h.1.1 (c3 ax hDA (crr ax _ _) k (by cp ax cD))
    obtain ⟨X, pX, oX⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nD
    have nX : ¬ G.Col D A X := by obtain ⟨_, -, u⟩ := oX; exact u.1
    have hXD := (ncne ax nX).2.1.symm
    have p2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX
    have os2 : G.OS A B X M := os_sameline ax hDA hAB (crr ax _ _) (by cp ax cD) (os_symm oX)
    have r := bolyai_8 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 sA (conga_symm ax.h1 ax.h2 h.2) mD p2 hXD os2
    refine ⟨D, X, mD, bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 r, fun F e => ?_⟩
    have := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (⟨B, mD, e⟩ : G.Per F D A) p2 hDA
    cp ax this
  -- b ≏ a and its mirror image c in am
  obtain ⟨A, M, U, hU⟩ : ∃ A M U : P, ¬ G.Col A M U := by
    obtain ⟨A, M, U, k1, k2, k3⟩ := ax.h8
    exact ⟨A, M, U, fun k => k.elim k1 (fun k => k.elim k2 k3)⟩
  obtain ⟨V, hV⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hU
  obtain ⟨B, N, -, q, k⟩ := corr_point ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hV)
  have cB : G.Corr B N A M := ⟨bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 q, k⟩
  have hAM := (ncne ax hU).1
  obtain ⟨C, rB⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A M B
  obtain ⟨N', rN⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A M N
  have rA := reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (cll ax A M)
  have rM := reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (crr ax A M)
  have cC := reflectL_corr ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rB rN rA rM cB
  have hBC : B ≠ C := fun e => cB.1.1 (by rw [← e] at rB; exact col_of_reflectL ax.h6 rB)
  refine ⟨A, B, C, bolyai_16_S ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 hS cB cC hBC, ?_⟩
  rintro ⟨F, e1, e2⟩
  obtain ⟨D, X, mD, pD, aD⟩ := bis cB
  obtain ⟨E, Y, mE, pE, aE⟩ := bis cC
  have f1 := aD F e1
  have f2 := aE F e2
  by_cases kE : G.Col D X E
  · -- e is the mirror image of d, so the line de meets am
    obtain ⟨D', rD⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A M D
    have mD' : G.Midpoint D' A C := ⟨reflectL_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rA rD rB mD.1,
      cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rA rD)) (cong_trans ax.h1 ax.h2 mD.2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM rD rB))⟩
    have eD : D' = E := l7_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mD' mE
    rw [eD] at rD
    obtain ⟨Z, cZ, mZ, -⟩ := rD
    have hDE : D ≠ E := fun e => by
      rw [← e] at mZ
      have : D = Z := ax.h6 _ _ mZ.1
      exact pD.1 (by rw [this]; exact cZ)
    exact bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 pD (c3 ax hDE (cll ax _ _) (by
      exact c3 ax pD.2.1.symm (cll ax _ _) kE (crr ax _ _)) (by cb ax mZ.1)) cZ
  · exact bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (bolyai_7 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 pD pE kE) f1 f2

end PlaneXI

/-! ### §21: F satisfies the axioms of Euclid's plane -/

section FAxioms

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {A M : P} (hAM : A ≠ M)
include ax hup hn

/-- The axes of two points of F do not meet. -/
theorem axes_disj {X N Y K U : P} (h : IsAxis G A M X N) (h' : IsAxis G A M Y K) (hXY : X ≠ Y)
    (c1 : G.Col X N U) (c2 : G.Col Y K U) : False := by
  have c := isAxis_corr ax hup hn h h' hXY
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Y K X
  exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h1 h2 h3 c.1 c1 c2

/-- F is the F of each of its axes (§12). -/
theorem F_base {X N Y : P} (h : IsAxis G A M X N) : G.FSurf A M Y ↔ G.FSurf X N Y := by
  rcases h with ⟨e1, e2⟩ | c
  · rw [e1, e2]
  · exact bolyai_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c Y

/-- Every point of space is on the axis of a point of F. -/
theorem axis_hit (U : P) : ∃ (t : {X : P // G.FSurf A M X}) (N : P), IsAxis G A M t.1 N ∧
    G.Col t.1 N U := by
  by_cases k : G.Col A M U
  · exact ⟨⟨A, Or.inl rfl⟩, M, Or.inl ⟨rfl, rfl⟩, k⟩
  · obtain ⟨S, D, R, p, cD, c⟩ := corr_off3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn k
    have cR := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p cD c.1
    exact ⟨⟨D, Or.inr ⟨R, c⟩⟩, R, Or.inr c, c3 ax p.2.1.symm cD cR (cll ax _ _)⟩

/-- **Betweenness on F is betweenness across the axes**: if t' is between x' and z' and these points
are on the axes of t, x, z, then t is between x and z on F. -/
theorem cross {x t z : {X : P // G.FSurf A M X}} {Nx Nt Nz X' T' Z' : P}
    (ix : IsAxis G A M x.1 Nx) (it : IsAxis G A M t.1 Nt) (iz : IsAxis G A M z.1 Nz)
    (cx : G.Col x.1 Nx X') (ct : G.Col t.1 Nt T') (cz : G.Col z.1 Nz Z') (b : G.Bet X' T' Z') :
    (geomF G A M).Bet x t z := by
  by_cases e1 : t = x
  · exact Or.inl e1
  by_cases e2 : t = z
  · exact Or.inr (Or.inl e2)
  have side : ∀ {y : {X : P // G.FSurf A M X}} {N Y' : P}, IsAxis G A M y.1 N → G.Col y.1 N Y' →
      t ≠ y → G.OS t.1 Nt y.1 Y' := by
    intro y N Y' i cy e
    have c := isAxis_corr ax hup hn it i (fun k => e (Subtype.ext k))
    obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn y.1 N t.1
    exact line_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h1 h2 h3 (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 h2 h3 c.1) c.1 cy
  have t0 : G.TS t.1 Nt X' Z' :=
    ⟨fun k => axes_disj ax hup hn it ix (fun k => e1 (Subtype.ext k)) k cx,
      fun k => axes_disj ax hup hn it iz (fun k => e2 (Subtype.ext k)) k cz, T', ct, b⟩
  exact Or.inr (Or.inr ⟨Nt, it, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t0
    (os_symm (side ix cx e1)))) (os_symm (side iz cz e2)))⟩)

omit hup hn in
/-- The axis of a point between x and z on F crosses the chord xz. -/
theorem hit {x p z : {X : P // G.FSurf A M X}} (b : (geomF G A M).Bet x p z) :
    ∃ N U, IsAxis G A M p.1 N ∧ G.Col p.1 N U ∧ G.Bet x.1 U z.1 := by
  obtain ⟨N, i⟩ := isAxis_exists p.2
  rcases b with e | e | ⟨K, k, -, -, U, cU, bU⟩
  · exact ⟨N, p.1, i, cll ax _ _, by rw [e]; exact betl ax _ _⟩
  · exact ⟨N, p.1, i, cll ax _ _, by rw [e]; exact betr ax _ _⟩
  · exact ⟨K, U, k, cU, bU⟩

omit hup hn in
theorem fbet_symm {x y z : {X : P // G.FSurf A M X}} (b : (geomF G A M).Bet x y z) :
    (geomF G A M).Bet z y x := by
  rcases b with e | e | ⟨K, k, t⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr ⟨K, k, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t⟩)

include hAM

/-- A second point of F. -/
theorem F_other (x : {X : P // G.FSurf A M X}) : ∃ y : {X : P // G.FSurf A M X}, y ≠ x := by
  by_cases e : x.1 = A
  · obtain ⟨E, nE⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM
    obtain ⟨_, D, R, -, -, c⟩ := corr_off3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nE
    exact ⟨⟨D, Or.inr ⟨R, c⟩⟩, fun k => c.1.1 (by
      have : D = A := (congrArg Subtype.val k).trans e
      rw [this]; exact cll ax _ _)⟩
  · exact ⟨⟨A, Or.inl rfl⟩, fun k => e (congrArg Subtype.val k).symm⟩

/-- If a is as far from u as from v (all on F), so is every point of its axis. -/
theorem axis_equi {a u v : {X : P // G.FSurf A M X}} {N : P} (i : IsAxis G A M a.1 N)
    (e : G.Cong a.1 u.1 a.1 v.1) (hu : a ≠ u) : G.Cong N u.1 N v.1 := by
  have h1 : a.1 ≠ u.1 := fun k => hu (Subtype.ext k)
  have h2 : a.1 ≠ v.1 := fun k => h1 (by rw [← k] at e; exact ax.h3 _ _ _ e)
  obtain ⟨L1, a1, a2, a3⟩ := frame_of ax hup hn hAM i u.2 h1
  obtain ⟨L2, b1, b2, b3⟩ := frame_of ax hup hn hAM i v.2 h2
  obtain ⟨φ, iso, hA, ray, -, hE⟩ := L1.frame_transport ax hup hn L2 (by rw [a1, a3, b1, b3]; exact e)
  rw [a1, b1] at hA; rw [b1, a2, b2] at ray; rw [a3, b3] at hE
  have eN : φ N = N := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ray (by
    have := iso.1 a.1 N; rw [hA] at this; exact cong_symm ax.h1 ax.h2 this)
  have := iso.1 N u.1
  rwa [eN, hE] at this

/-- The point beyond b at a given distance is unique. -/
theorem ext_unique {a b x y : {X : P // G.FSurf A M X}} (hab : a ≠ b) (h1 : (geomF G A M).Bet a b x)
    (h2 : (geomF G A M).Bet a b y) (e : G.Cong b.1 x.1 b.1 y.1) : x = y := by
  rcases h1 with k | k | ⟨N, i, t⟩
  · exact absurd k.symm hab
  · rw [← k] at e ⊢
    exact Subtype.ext (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e))
  rcases h2 with k | k | ⟨K, j, t'⟩
  · exact absurd k.symm hab
  · rw [← k] at e ⊢
    exact Subtype.ext (ax.h3 _ _ _ e).symm
  have o := isAxis_out ax hup hn hAM j i
  have t2 : G.TS b.1 N a.1 y.1 := ts_sameline ax (isAxis_ne hAM j) (isAxis_ne hAM i) (cll ax _ _)
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) t'
  have os : G.OS b.1 N x.1 y.1 := ⟨a.1, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2⟩
  have hbx : b.1 ≠ x.1 := fun k => t.2.1 (by rw [← k]; exact cll ax _ _)
  obtain ⟨L, a1, a2, a3⟩ := frame_of ax hup hn hAM i x.2 hbx
  have s1 : L.Side x.1 := ⟨by rw [← a3]; exact L.hE, Or.inr (by rw [a1, a2, a3]; exact os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t.2.1)⟩
  have s2 : L.Side y.1 := ⟨⟨by rw [a1, a2]; exact (F_base ax hup hn i).1 y.2,
    os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 L.hAM L.hA L.hM L.hE.2 (os_symm (by rw [a1, a2, a3]; exact os))⟩,
    Or.inr (by rw [a1, a2, a3]; exact os)⟩
  exact Subtype.ext (L.side_cong_eq ax hup hn s1 s2 (by rw [a1]; exact e))

/-- A4 on F: an L-line runs on beyond b by any chord. -/
theorem F_a4 : (geomF G A M).A4 := by
  have key : ∀ a b c d : {X : P // G.FSurf A M X}, a ≠ b → ∃ e, (geomF G A M).Bet a b e ∧
      (geomF G A M).Cong b e c d := by
    intro a b c d hab
    by_cases hcd : c = d
    · exact ⟨b, Or.inr (Or.inl rfl), by rw [hcd]; exact cong_null ax.h3 ax.h4 _ _⟩
    obtain ⟨N, i⟩ := isAxis_exists b.2
    obtain ⟨L, a1, a2, a3⟩ := frame_of ax hup hn hAM i a.2 (fun k => hab (Subtype.ext k.symm))
    obtain ⟨X, sX, eX⟩ := L.side_at ax hup hn (C := c.1) (D := d.1)
    have hX : X ≠ L.A := fun k => hcd (Subtype.ext (by
      rw [k] at eX; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eX)))
    have os := sX.2.resolve_left hX
    rw [a1, a2, a3] at os
    rw [a1] at eX
    obtain ⟨X2, r⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b.1 N X
    have fX : G.FSurf A M X := (F_base ax hup hn i).2 (by have := sX.1.1; rwa [a1, a2] at this)
    have f2 : G.FSurf A M X2 := reflect_axis_F ax hup hn i r fX
    obtain ⟨_, -, nX⟩ := id os
    refine ⟨⟨X2, f2⟩, Or.inr (Or.inr ⟨N, i, ?_⟩), ?_⟩
    · obtain ⟨U, cU, mU, -⟩ := r
      have t : G.TS b.1 N X X2 := ⟨nX.1, fun k => nX.1 (half_col ax (isAxis_ne hAM i) cU k
        ⟨bs ax mU.1, by have := mU.2; cg ax this⟩), U, cU, mU.1⟩
      exact l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t (os_symm os)
    · obtain ⟨U, -, -, k⟩ := r
      have := k b.1 (cll ax _ _)
      exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 this) eX
  intro a b c d
  by_cases h : a = b
  · obtain ⟨y, hy⟩ := F_other ax hup hn hAM b
    obtain ⟨e, -, k⟩ := key y b c d hy
    exact ⟨e, Or.inl h.symm, k⟩
  · exact key a b c d h

/-- A5 on F (side–angle–side): an isometry of space takes a, b and their axes to a', b'; the third
point goes to c', the fourth to d' or to its mirror image in the plane of the axes. -/
theorem F_a5 : (geomF G A M).A5 := by
  intro a b c d a' b' c' d' hab b1 b2 e1 e2 e3 e4
  have e1' : G.Cong a.1 b.1 a'.1 b'.1 := e1
  have e2' : G.Cong b.1 c.1 b'.1 c'.1 := e2
  have e3' : G.Cong a.1 d.1 a'.1 d'.1 := e3
  have e4' : G.Cong b.1 d.1 b'.1 d'.1 := e4
  change G.Cong c.1 d.1 c'.1 d'.1
  have hab' : a' ≠ b' := fun k => hab (Subtype.ext (by
    rw [k] at e1'; exact ax.h3 _ _ _ e1'))
  obtain ⟨N, i⟩ := isAxis_exists a.2
  obtain ⟨N', i'⟩ := isAxis_exists a'.2
  obtain ⟨L1, a1, a2, a3⟩ := frame_of ax hup hn hAM i b.2 (fun k => hab (Subtype.ext k))
  obtain ⟨L2, c1, c2, c3'⟩ := frame_of ax hup hn hAM i' b'.2 (fun k => hab' (Subtype.ext k))
  obtain ⟨φ, iso, hA, ray, -, hE⟩ := L1.frame_transport ax hup hn L2 (by rw [a1, a3, c1, c3']; exact e1')
  rw [a1, c1] at hA; rw [c1, a2, c2] at ray; rw [a3, c3'] at hE
  -- φ keeps F
  have fF : ∀ {X}, G.FSurf A M X → G.FSurf A M (φ X) := fun {X} h => by
    have h1 := LFrame.iso_fsurf iso ((F_base ax hup hn i).1 h)
    rw [hA] at h1
    refine (F_base ax hup hn i').2 (h1.imp id (fun ⟨K, k⟩ => ⟨K, corr_out ax k ray⟩))
  let f : {X : P // G.FSurf A M X} → {X : P // G.FSurf A M X} := fun x => ⟨φ x.1, fF x.2⟩
  have b3 : (geomF G A M).Bet a' b' (f c) := by
    rcases b1 with k | k | ⟨K, j, t⟩
    · exact absurd k.symm hab
    · refine Or.inr (Or.inl (Subtype.ext ?_))
      change b'.1 = φ c.1
      rw [← k]; exact hE.symm
    · obtain ⟨n1, n2, U, cU, bU⟩ := t
      have k1 := iso.2.1 _ _ _ _ (isAxis_corr ax hup hn j i (fun k => hab (Subtype.ext k.symm)))
      rw [hA, hE] at k1
      obtain ⟨K', j', o⟩ := isAxis_trans ax hup hn i' (corr_out ax k1 ray)
      have t2 : G.TS b'.1 (φ K) a'.1 (φ c.1) := by
        refine ⟨fun k => n1 (LFrame.iso_col_rev ax iso ?_), fun k => n2 (LFrame.iso_col_rev ax iso ?_),
          φ U, ?_, ?_⟩
        · rw [hA, hE]; exact k
        · rw [hE]; exact k
        · have := LFrame.iso_col ax iso cU; rwa [hE] at this
        · have := LFrame.iso_bet ax iso bU; rwa [hA] at this
      exact Or.inr (Or.inr ⟨K', j', ts_sameline ax o.1.symm (isAxis_ne hAM j') (cll ax _ _)
        (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; exact this) t2⟩)
  have ec : f c = c' := ext_unique ax hup hn hAM hab' b3 b2 (by
    have := iso.1 b.1 c.1
    rw [hE] at this
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 this) e2')
  have ec' : φ c.1 = c'.1 := congrArg Subtype.val ec
  have g1 : G.Cong c.1 d.1 c'.1 (φ d.1) := by have := iso.1 c.1 d.1; rwa [ec'] at this
  have g2 : G.Cong a'.1 (φ d.1) a'.1 d'.1 := by
    have := iso.1 a.1 d.1; rw [hA] at this
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 this) e3'
  have g3 : G.Cong b'.1 (φ d.1) b'.1 d'.1 := by
    have := iso.1 b.1 d.1; rw [hE] at this
    exact cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 this) e4'
  by_cases hd : φ d.1 = d'.1
  · rw [← hd]; exact g1
  have had : a' ≠ f d := fun k => hd (by
    have k' : a'.1 = φ d.1 := congrArg Subtype.val k
    rw [← k'] at g2 ⊢; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 g2))
  have hN := axis_equi ax hup hn hAM (u := f d) (v := d') i' g2 had
  exact cong_trans ax.h1 ax.h2 g1 (plane_of_colF ax hup hn hAM hd (axial_of g2 hN i') hab' (Or.inl b2) g2 g3)

omit hup hn hAM in
/-- A6 on F. -/
theorem F_a6 : (geomF G A M).A6 := by
  intro x y b
  rcases b with e | e | ⟨_, _, t⟩
  · exact e.symm
  · exact e.symm
  · exact (ts_irrefl ax.h6 t).elim

/-- A9 on F: the points of F equally far from x and y are those of one axial plane. -/
theorem F_a9 : (geomF G A M).A9 := by
  intro a b c x y hxy e1 e2 e3
  obtain ⟨N, i⟩ := isAxis_exists a.2
  have hax : a ≠ x := fun k => hxy (Subtype.ext (by
    have e1' : G.Cong a.1 x.1 a.1 y.1 := e1
    rw [← k] at e1' ⊢; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 e1')))
  exact colF_of_plane ax hup hn hAM (fun k => hxy (Subtype.ext k))
    (axial_of e1 (axis_equi ax hup hn hAM i e1 hax) i) a b c e1 e2 e3

omit hAM in
/-- A7 on F (Pasch): the axes of x and y cross the chords ac and bc; Pasch for the chords gives a
point, and its axis meets F in the point sought. -/
theorem F_a7 : (geomF G A M).A7 := by
  intro a b c x y h1 h2
  obtain ⟨Nx, U, ix, cU, bU⟩ := hit ax h1
  obtain ⟨Ny, V, iy, cV, bV⟩ := hit ax h2
  obtain ⟨Z, z1, z2⟩ := ax.h7 _ _ _ _ _ bU bV
  obtain ⟨t, Nt, it, ct⟩ := axis_hit ax hup hn (A := A) (M := M) Z
  obtain ⟨Na, ia⟩ := isAxis_exists a.2
  obtain ⟨Nb, ib⟩ := isAxis_exists b.2
  exact ⟨t, cross ax hup hn ix it ib cU ct (cll ax _ _) z1,
    cross ax hup hn iy it ia cV ct (cll ax _ _) z2⟩

/-- A8 on F: three points on no L-line. -/
theorem F_a8 : (geomF G A M).A8 := by
  obtain ⟨E, nE⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM
  obtain ⟨P0, Q0, hPQ, hA, hM, hE⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M E
  obtain ⟨E2, nE2⟩ : ∃ E2, ¬ G.Cong E2 P0 E2 Q0 := ⟨P0, fun k => hPQ (by
    exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 k))⟩
  obtain ⟨S1, D1, R1, p1, k1, c1⟩ := corr_off3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nE
  obtain ⟨S2, D2, R2, p2, k2, c2⟩ := corr_off3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
    (fun k => nE2 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hAM hA hM) : ¬ G.Col A M E2)
  have hD1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k1 p1.2.1.symm hE (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hE p1)
  let a : {X : P // G.FSurf A M X} := ⟨A, Or.inl rfl⟩
  let b : {X : P // G.FSurf A M X} := ⟨D1, Or.inr ⟨R1, c1⟩⟩
  let c : {X : P // G.FSurf A M X} := ⟨D2, Or.inr ⟨R2, c2⟩⟩
  have hab : a ≠ b := fun k => c1.1.1 (by
    have e : A = D1 := congrArg Subtype.val k
    exact e ▸ cll ax A M)
  have n : ¬ (geomF G A M).Col a b c := fun k => nE2 (by
    have h2 : G.Cong D2 P0 D2 Q0 := plane_of_colF ax hup hn hAM hPQ (Or.inl ⟨hA, hM⟩) hab k hA hD1
    have hR := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM h2 c2.1
    have kR := omega_on_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn p2 k2 c2.1
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c3 ax p2.2.1.symm k2 kR (cll ax _ _)) c2.1.2.1.symm h2 hR)
  exact ⟨a, b, c, fun k => n (Or.inl k), fun k => n (Or.inr (Or.inl k)), fun k => n (Or.inr (Or.inr k))⟩

/-- A11 on F (Dedekind), from A11 for the points where the axes cross one chord. -/
theorem F_a11 : (geomF G A M).A11 := by
  rintro X Y ⟨a, h⟩
  have t1 : (geomF G A M).A1 := fun x y => ax.h1 x.1 y.1
  have t2 : (geomF G A M).A2 := fun _ _ _ _ _ _ p q => ax.h2 _ _ _ _ _ _ p q
  have t3 : (geomF G A M).A3 := fun _ _ _ p => Subtype.ext (ax.h3 _ _ _ p)
  have t4 := F_a4 ax hup hn hAM
  have t5 := F_a5 ax hup hn hAM
  have t6 : (geomF G A M).A6 := F_a6 ax
  have t7 : (geomF G A M).A7 := F_a7 ax hup hn
  by_cases hX : ∃ x ∈ X, x ≠ a
  swap
  · refine ⟨a, fun x hx y _ => Or.inl ?_⟩
    by_contra k; exact hX ⟨x, hx, fun e => k e.symm⟩
  obtain ⟨x0, hx0, nx0⟩ := hX
  by_cases hY : ∃ y0, y0 ∈ Y
  swap
  · exact ⟨a, fun x _ y hy => absurd ⟨y, hy⟩ hY⟩
  obtain ⟨y0, hy0⟩ := hY
  have hay : a ≠ y0 := fun e => nx0 (by
    have := h x0 hx0 y0 hy0; rw [← e] at this; exact (t6 _ _ this).symm)
  obtain ⟨Na, ia⟩ := isAxis_exists a.2
  obtain ⟨Ny, iy⟩ := isAxis_exists y0.2
  let I : Set {X : P // G.FSurf A M X} → Set P := fun Z =>
    {U | ∃ z ∈ Z, ∃ N, IsAxis G A M z.1 N ∧ G.Col z.1 N U ∧ G.Bet a.1 U y0.1}
  obtain ⟨B, hB⟩ := ax.h11 (I X) (I Y) ⟨a.1, by
    rintro U ⟨x, hx, Nx, ix, cU, bU⟩ V ⟨y, hy, Nv, iv, cV, bV⟩
    rcases l5_3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 bU bV with k | k
    · exact k
    · -- then x = y, and the two crossing points are one
      have k1 := cross ax hup hn ia iv ix (cll ax _ _) cV cU k
      have k2 := h x hx y hy
      have e : y = x := bet_antisymm t6 t7 (fbet_symm ax k2) (fbet_symm ax k1)
      rw [e] at iv cV
      have cV' : G.Col x.1 Nx V := by
        have o := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (isAxis_out ax hup hn hAM iv ix)
        exact c3 ax (isAxis_ne hAM iv) (cll ax _ _) o cV
      have hay' : a.1 ≠ y0.1 := fun k => hay (Subtype.ext k)
      have n : ¬ G.Col x.1 Nx a.1 ∨ ¬ G.Col x.1 Nx y0.1 := by
        by_contra kk
        have kk' : G.Col x.1 Nx a.1 ∧ G.Col x.1 Nx y0.1 := by
          constructor
          · by_contra q; exact kk (Or.inl q)
          · by_contra q; exact kk (Or.inr q)
        by_cases q : x.1 = a.1
        · exact axes_disj ax hup hn ix iy (fun r => hay' (q.symm.trans r)) kk'.2 (cll ax _ _)
        · exact axes_disj ax hup hn ix ia q kk'.1 (cll ax _ _)
      have eUV : U = V := by
        rcases n with n | n
        · exact l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (isAxis_ne hAM ix) hay' n cU cV' (by cb ax bU) (by cb ax bV)
        · exact l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (isAxis_ne hAM ix) hay'.symm n cU cV' (by cb ax bU) (by cb ax bV)
      rw [eUV]; exact betr ax _ _⟩
  obtain ⟨b, Nb, ib, cb'⟩ := axis_hit ax hup hn (A := A) (M := M) B
  have yI : y0.1 ∈ I Y := ⟨y0, hy0, Ny, iy, cll ax _ _, betr ax _ _⟩
  -- b lies between every x and y₀
  have low : ∀ x ∈ X, (geomF G A M).Bet x b y0 := fun x hx => by
    obtain ⟨Nx, U, ix, cU, bU⟩ := hit ax (h x hx y0 hy0)
    exact cross ax hup hn ix ib iy cU cb' (cll ax _ _) (hB U ⟨x, hx, Nx, ix, cU, bU⟩ _ yI)
  refine ⟨b, fun x hx y hy => ?_⟩
  rcases l5_1 t1 t2 t3 t4 t5 t6 t7 nx0.symm (h x0 hx0 y hy) (h x0 hx0 y0 hy0) with k | k
  · obtain ⟨Nx, U, ix, cU, bU⟩ := hit ax (h x hx y0 hy0)
    obtain ⟨Nv, V, iv, cV, bV⟩ := hit ax k
    exact cross ax hup hn ix ib iv cU cb' cV
      (hB U ⟨x, hx, Nx, ix, cU, bU⟩ V ⟨y, hy, Nv, iv, cV, bV⟩)
  · exact bet_exch3 t1 t2 t3 t4 t5 t6 t7 (low x hx)
      (bet_trans_right t3 t4 t6 t7 (h x hx y0 hy0) k)

/-- An axial plane that contains a point of an axis contains the point of F on it. -/
theorem axial_hit {P0 Q0 U X N : P} (hPQ : P0 ≠ Q0) (a : G.Axial A M P0 Q0) (hU : G.Cong U P0 U Q0)
    (i : IsAxis G A M X N) (cU : G.Col X N U) : G.Cong X P0 X Q0 := by
  rcases i with ⟨e1, e2⟩ | c
  · rw [e1, e2] at cU
    rw [e1]
    rcases a with ⟨a, -⟩ | ⟨V, W, v, w, p⟩
    · exact a
    · obtain ⟨S, q, cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (LFrame.par_swap ax hup hn p) cU
      exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c3 ax hAM cU cS (cll ax _ _)) q.2.1.symm hU (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 v w hU q)
  · obtain ⟨S, q, cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1 cU
    have hS : G.Cong S P0 S Q0 := by
      rcases a with ⟨a, m⟩ | ⟨V, W, v, w, p⟩
      · exact par_closed_am ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a m U S hU q
      · exact par_closed_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hPQ v w p U S hU q
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c3 ax c.1.2.1.symm cU cS (cll ax _ _)) q.2.1.symm hU hS

/-- **Three points of F on no L-line are on a circle of F** (§10: the planes bisecting xy and xz
meet). -/
theorem F_circle {x y z : {X : P // G.FSurf A M X}} (n : ¬ (geomF G A M).Col x y z) :
    ∃ f, (geomF G A M).Cong f x f y ∧ (geomF G A M).Cong f x f z := by
  have hxy : x ≠ y := fun e => n (by rw [e]; exact Or.inl (Or.inl rfl))
  have hxz : x ≠ z := fun e => n (by rw [e]; exact Or.inr (Or.inl (Or.inr (Or.inl rfl))))
  obtain ⟨N, i⟩ := isAxis_exists x.2
  obtain ⟨Ky, iy⟩ := isAxis_exists y.2
  obtain ⟨Kz, iz⟩ := isAxis_exists z.2
  have cy := isAxis_corr ax hup hn iy i (fun k => hxy (Subtype.ext k.symm))
  have cz := isAxis_corr ax hup hn iz i (fun k => hxz (Subtype.ext k.symm))
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn x.1 N y.1
  have nz : ¬ G.Cong z.1 P0 z.1 Q0 := fun k =>
    n (colF_of_plane ax hup hn hAM hPQ (axial_of h1 h2 i) x y z h1 h3 k)
  obtain ⟨F0, e1, e2⟩ := bisectMeet_of_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
    (bisectMeetRight_holds ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn) x.1 N y.1 Ky z.1 Kz P0 Q0 hPQ h1 h2 h3 nz cy cz
  obtain ⟨f, K, j, cF⟩ := axis_hit ax hup hn (A := A) (M := M) F0
  -- the plane bisecting a chord from x holds the axis through each of its points
  have key : ∀ {w : {X : P // G.FSurf A M X}} {Kw : P}, x ≠ w → G.Corr w.1 Kw x.1 N →
      G.Cong F0 x.1 F0 w.1 → G.Cong f.1 x.1 f.1 w.1 := by
    intro w Kw hw c e
    obtain ⟨P1, Q1, hPQ1, g1, g2, g3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn x.1 N w.1
    obtain ⟨D, X, -, -, dD, dX, p, -⟩ := corr_bisector ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ1 g1 g2 g3 c
    have hx := isAxis_ne hAM i
    have hxw : x.1 ≠ w.1 := fun k => hw (Subtype.ext k)
    have a1 : G.Axial x.1 N x.1 w.1 := Or.inr ⟨D, X, dD, dX, p⟩
    by_cases k : f.1 = x.1
    · refine axial_hit ax hup hn hx hxw a1 e (N := N) (Or.inl ⟨k, rfl⟩) ?_
      rw [k] at j cF ⊢
      exact c3 ax (isAxis_ne hAM j) (cll ax _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (isAxis_out ax hup hn hAM j i)) cF
    · exact axial_hit ax hup hn hx hxw a1 e (N := K) (Or.inr (isAxis_corr ax hup hn j i k)) cF
  exact ⟨f, key hxy cy e1, key hxz cz e2⟩

/-- **Bolyai, Appendix §21: F is Euclid's plane.**  "Patet exhinc Axioma XI. et omnia, quae in
Geometria Trigonometriaque (plana) asseruntur, absolute constare in F, rectarum vices lineis L
subeuntibus".  In absolute space, whether Σ or S holds, the surface F, with its L-lines as lines and
its chords as distances, satisfies all of Tarski's axioms of the plane, Axiom XI included. -/
theorem bolyai_21_F : (geomF G A M).IsSigma := by
  have t : (geomF G A M).IsAbsolute := ⟨fun x y => ax.h1 x.1 y.1,
    fun _ _ _ _ _ _ p q => ax.h2 _ _ _ _ _ _ p q, fun _ _ _ p => Subtype.ext (ax.h3 _ _ _ p),
    F_a4 ax hup hn hAM, F_a5 ax hup hn hAM, F_a6 ax, F_a7 ax hup hn, F_a8 ax hup hn hAM,
    F_a9 ax hup hn hAM, F_a11 ax hup hn hAM⟩
  have axF : (geomF G A M).Abs := ⟨t.a1, t.a2, t.a3, t.a4, t.a5, t.a6, t.a7, t.a8, t.a11⟩
  refine ⟨t, a10_of_sigma axF t.a9 (fun hS => ?_)⟩
  obtain ⟨x, y, z, n, no⟩ := no_circle_S axF t.a9 hS
  exact no (F_circle ax hup hn hAM n)

end FAxioms

end Tarski
end Bolyai.Absolute
