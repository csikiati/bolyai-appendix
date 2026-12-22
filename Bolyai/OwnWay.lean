import Bolyai.FigSeven
import Bolyai.ByLimit

/-!
# §31 II and the first part of §37, entirely in Bolyai's way

"Ex §27. sequitur cos α : sin β = 1 : sin u; ex §29 autem fit 1 : sin u = ½(A + A⁻¹)."

* `F_rect`: the perpendiculars from n to the sides of a right angle become a rectangle on F;
* `rho_pyth`: so ○cn² = ○hn² + ○kn², that is sin² + cos² = 1, on F;
* `sin_par`: sin u · ½(A + A⁻¹) = 1 from §29 and §30 alone, with nothing of §31;
* `LFrame.bolyai_31_II`: §31 II from §27 and §29, no other proof used;
* `rc3_dih`: an angle of two half-planes laid off at another edge with ruler and compass;
* `bolyai_37_fig7_all`: every step of Fig. 7 constructed from a, m, b, n and a point off the plane.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### sin² + cos² = 1, on F -/

section FPyth

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- A line parallel to am is the axis of a point of F. -/
theorem F_line {A M U V : P} (hAM : A ≠ M) (p : G.BolyaiPar U V A M) : ∃ (t : {X : P // G.FSurf A M X}) (Nt : P),
    IsAxis G A M t.1 Nt ∧ G.Col t.1 Nt U ∧ G.Col t.1 Nt V := by
  obtain ⟨t, Nt, i, cU⟩ := axis_hit ax hup hn (A := A) (M := M) U
  have ne := isAxis_ne hAM i
  have htb : t.1 ≠ A := fun e => p.1 (by
    have o := isAxis_out ax hup hn hAM (X := A) (N := M) (N' := Nt) (Or.inl ⟨rfl, rfl⟩) (by rw [e] at i; exact i)
    have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    rw [e] at cU
    exact c3 ax o.2.1.symm (cll ax _ _) (by cp ax o') cU)
  have c := (isAxis_corr ax hup hn i (Or.inl ⟨rfl, rfl⟩ : IsAxis G A M A M) htb).1
  obtain ⟨S', p', cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c cU
  have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn p' p
  have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  exact ⟨t, Nt, i, cU, c3 ax o.1.symm (c3 ax ne cU cS (cll ax _ _)) (c3 ax ne cU cS (crr ax _ _)) (by cp ax o')⟩

/-- **A right angle of F**: if n and n′ are mirror images in an axial plane, and h, the midpoint of nn′, is on the axis of
d, then on F the angle xdn is right, for each point x of F in that plane. -/
theorem F_right {A M P0 Q0 H N' Nd : P} (hAM : A ≠ M) {n d x : {X : P // G.FSurf A M X}} (id : IsAxis G A M d.1 Nd)
    (cH : G.Col d.1 Nd H) (mH : G.Midpoint H n.1 N') (hd : G.Cong d.1 P0 d.1 Q0) (hNd : G.Cong Nd P0 Nd Q0)
    (hx : G.Cong x.1 P0 x.1 Q0) (eq : ∀ W, G.Cong W P0 W Q0 → G.Cong W n.1 W N') : (geomF G A M).Per x d n := by
  have ne := isAxis_ne hAM id
  have f : G.FSurf A M N' := reflect_axis_F ax hup hn id ⟨H, cH, mH, fun W k => eq W (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k ne hd hNd)⟩ n.2
  obtain ⟨K, iK⟩ := isAxis_exists n.2
  obtain ⟨K', iK'⟩ := isAxis_exists f
  refine ⟨⟨N', f⟩, ⟨cross ax hup hn (z := ⟨N', f⟩) iK id iK' (cll ax _ _) cH (cll ax _ _) mH.1, ?_⟩, eq _ hx⟩
  have := eq _ hd
  change G.Cong n.1 d.1 d.1 N'
  cg ax this

end FPyth

section FRect

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- The foot h of n on ca: with the mirror image n′ of n in h, each point of the plane cmh is as far from n as from n′. -/
theorem mirror_plane (hup : G.Upper3) {C A M N H P0 Q0 : P} (hCA : C ≠ A) (nN : ¬ G.Col C A N) (cH : G.Col C A H) (hH : H ≠ C)
    (hMC : M ≠ C) (fH : ∀ U, G.Col C A U → G.Per U H N) (norm : ∀ W, G.Col C A W → G.Per M C W) (pN : G.Per M C N)
    (hPQ : P0 ≠ Q0) (rC : G.Cong C P0 C Q0) (rM : G.Cong M P0 M Q0) (rH : G.Cong H P0 H Q0)
    (all : ∀ N', G.Midpoint H N N' → G.Per M C N') :
    ∃ N', G.Midpoint H N N' ∧ N ≠ N' ∧ ∀ W, G.Cong W P0 W Q0 → G.Cong W N W N' := by
  obtain ⟨N', m, e⟩ := fH C (cll ax _ _)
  have hNH : N ≠ H := fun k => nN (by rw [k]; exact cH)
  have hNN : N ≠ N' := fun k => hNH (by have b := m.1; rw [← k] at b; exact ax.h6 _ _ b)
  have eM : G.Cong M N M N' := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pN (all N' m) (cong_refl ax.h1 ax.h2 _ _) e
  have eH : G.Cong H N H N' := by have := m.2; cg ax this
  have n : ¬ G.Col C M H := fun k => by
    have p := norm H cH
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p (by cp ax k) with q | q
    · exact hMC q
    · exact hH q
  have _ := hCA
  exact ⟨N', m, hNN, fun W hW => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ rC rM rH e eM eH n hW⟩

include hup hn in
/-- One side of the rectangle: the plane cmx, the point d of F on the parallel through the foot x, and the mirror image of n. -/
theorem leg_point {C M N Pc A0 X R S : P} (hPc : G.BolyaiPar N Pc C M) (nN : ¬ G.Col C A0 N) (cX : G.Col C A0 X) (hX : X ≠ C)
    (fX : ∀ U, G.Col C A0 U → G.Per U X N) (hMC : M ≠ C) (norm : ∀ W, G.Cong W R W S → G.Per M C W) (rC : G.Cong C R C S)
    (rA : G.Cong A0 R A0 S) (rN : G.Cong N R N S) : ∃ (d : {X : P // G.FSurf N Pc X}) (Nd J P0 Q0 : P), P0 ≠ Q0 ∧
      IsAxis G N Pc d.1 Nd ∧ G.Col d.1 Nd X ∧ G.CircFig X J N d.1 ∧ (G.Cong C P0 C Q0 ∧ G.Cong M P0 M Q0 ∧ G.Cong X P0 X Q0) ∧
      (G.Cong d.1 P0 d.1 Q0 ∧ G.Cong Nd P0 Nd Q0) ∧
      ∃ N', G.Midpoint X N N' ∧ N ≠ N' ∧ ∀ W, G.Cong W P0 W Q0 → G.Cong W N W N' := by
  have hCA := (ncne ax nN).1
  have inR : ∀ {W}, G.Col C A0 W → G.Cong W R W S := fun k => plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hCA rC rA
  have hNX : N ≠ X := fun k => nN (by rw [k]; exact cX)
  have nX : ¬ G.Col C M X := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm _ (inR cX)) (by cp ax k) with q | q
    · exact hMC q
    · exact hX q
  obtain ⟨P0, Q0, hPQ, kC, kM, kX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C M X
  obtain ⟨N', m, hNN, eq⟩ := mirror_plane ax hup hCA nN cX hX hMC fX (fun W k => norm W (inR k)) (norm N rN) hPQ kC kM kX
    (fun N' m => norm N' (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl m.1) hNX rN (inR cX)))
  have kN : ¬ G.Cong N P0 N Q0 := fun k => hNN (by
    have := eq N k
    exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 this)))
  obtain ⟨J, hJ⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn nX
  have kJ := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 kC kM kX hJ
  have hXJ : X ≠ J := hJ.2.1.symm
  have nJ : ¬ G.Col X J N := fun k => kN (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hXJ kX kJ)
  have p1 := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hJ hPc nJ
  obtain ⟨d, Nd, id, c1, c2⟩ := F_line ax hup hn hPc.2.1.symm p1
  have ne := isAxis_ne hPc.2.1.symm id
  have l1 : G.Col X J d.1 := c3 ax ne c1 c2 (cll ax _ _)
  have l2 : G.Col X J Nd := c3 ax ne c1 c2 (crr ax _ _)
  obtain ⟨P1, Q1, hPQ1, t1, t2, t3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn N Pc X
  exact ⟨d, Nd, J, P0, Q0, hPQ, id, c1, ⟨⟨N', m, eq J kJ⟩, nJ, l1, Pc, par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ1 t1 t2 t3 p1, d.2⟩,
    ⟨kC, kM, kX⟩, ⟨plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 l1 hXJ kX kJ, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 l2 hXJ kX kJ⟩, N', m, hNN, eq⟩

include hup hn in
/-- **The rectangle on F** ("Δlo ced", §25): cg ⊥ ca, and n in the angle acg has the feet h on ca and k on cg.  On the F
of the parallels to the perpendicular cm of the plane there are n and the points e, d, d′ of the axes through c, h, k; the
triangles have right angles at d and d′, and ne² = nd² + nd′². -/
theorem F_rect {C A G' N H K M Pc : P} (p : G.Per A C G') (hA : A ≠ C) (hG : G' ≠ C) (os : G.OS C A N G') (oH : G.Out C H A)
    (oK : G.Out C K G') (fH : ∀ U, G.Col C A U → G.Per U H N) (fK : ∀ U, G.Col C G' U → G.Per U K N) (hMC : M ≠ C)
    (pA : G.Per A C M) (pG : G.Per G' C M) (hPc : G.BolyaiPar N Pc C M) :
    ∃ n e d d' : {X : P // G.FSurf N Pc X}, n.1 = N ∧ G.CircFig C M N e.1 ∧ (∃ J, G.CircFig H J N d.1) ∧
      (∃ J, G.CircFig K J N d'.1) ∧ (geomF G N Pc).Per e d n ∧ (geomF G N Pc).Per e d' n ∧ (geomF G N Pc).Per d e d' ∧
      (geomF G N Pc).OS d e n d' ∧ (∃ Ne, IsAxis G N Pc e.1 Ne ∧ G.Col e.1 Ne C) ∧ ∃ Nd, IsAxis G N Pc d.1 Nd ∧ G.Col d.1 Nd H := by
  have nN : ¬ G.Col C A N := by obtain ⟨_, a, -⟩ := os; exact a.1
  have nG : ¬ G.Col C A G' := by obtain ⟨_, -, a⟩ := os; exact a.1
  obtain ⟨R, S, hRS, rC, rA, rG⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C A G'
  have rN : G.Cong N R N S := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hA.symm rC rA rG os
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have cK := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK
  have rH := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cH) hA.symm rC rA
  have rK := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cK) hG.symm rC rG
  -- the perpendicular cm of the plane
  have norm : ∀ W, G.Cong W R W S → G.Per M C W := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS rC rA rG (fun k => nG (by cp ax k)) hMC
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG)
  have off : ∀ {W}, G.Cong W R W S → W ≠ C → ¬ G.Col C M W := fun rW hW k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm _ rW) (by cp ax k) with q | q
    · exact hMC q
    · exact hW q
  have hNC : N ≠ C := (ncne ax nN).2.1.symm
  have nCG : ¬ G.Col C G' N := fun k => by
    -- then n would be on cg, and k = n; but n is inside the angle: its foot h on ca is not c
    have q : G.Per C H N := fH C (cll ax _ _)
    have p1 : G.Per N C A := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hG (by cp ax k)
    have p2 : G.Per N C H := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1) hA (by cp ax cH))
    exact oH.1 (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q) p2)
  -- the parallels
  have hNP : N ≠ Pc := hPc.2.1.symm
  obtain ⟨hF, F9, -⟩ := F_plane ax hup hn hNP
  obtain ⟨T1, T2, hT, t1, t2, t3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C M N
  obtain ⟨e, Ne, ie, e1, e2⟩ := F_line ax hup hn hNP (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hT t1 t2 t3 hPc)
  have he := isAxis_ne hNP ie
  have toC : ∀ {Z}, G.Col e.1 Ne Z → G.Col C M Z := fun k => c3 ax he e1 e2 k
  have ofC : ∀ {Z}, G.Col C M Z → G.Col e.1 Ne Z := fun k =>
    c3 ax hMC.symm (toC (cll ax _ _)) (toC (crr ax _ _)) k
  obtain ⟨d, Nd, J, P1, Q1, hPQ1, id, d1, fd, ⟨kC, kM, kH⟩, ⟨kd, kNd⟩, N1, m1, hN1, eq1⟩ :=
    leg_point ax hup hn hPc nN (by cp ax cH) oH.1 fH hMC norm rC rA rN
  obtain ⟨d', Nd', J', P2, Q2, hPQ2, id', d1', fd', ⟨lC, lM, lK⟩, ⟨ld, lNd⟩, N2, m2, hN2, eq2⟩ :=
    leg_point ax hup hn hPc nCG (by cp ax cK) oK.1 fK hMC norm rC rG rN
  have ke := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toC (cll ax _ _)) hMC.symm kC kM
  have kNe := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toC (crr ax _ _)) hMC.symm kC kM
  have le := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toC (cll ax _ _)) hMC.symm lC lM
  let n : {X : P // G.FSurf N Pc X} := ⟨N, Or.inl rfl⟩
  have q1 : (geomF G N Pc).Per e d n := F_right ax hup hn hNP (n := n) id d1 m1 kd kNd ke eq1
  have q2 : (geomF G N Pc).Per e d' n := F_right ax hup hn hNP (n := n) id' d1' m2 ld lNd le eq2
  -- hc is perpendicular to the plane cmk
  have pHC : ∀ W, G.Cong W P2 W Q2 → G.Per H C W := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ2 lC lM lK (fun k => off rK oK.1 (by cp ax k)) oH.1
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm H rH)) (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hG (by cp ax cK))) hA (by cp ax cH))
  -- the mirror image of d′ in cm
  have hed' : e ≠ d' := fun k => off rK oK.1 (toC (by
    have i2 := id'
    have x := d1'
    rw [← k] at i2 x
    have o := isAxis_out ax hup hn hNP ie i2
    have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact c3 ax (isAxis_ne hNP i2) (cll ax _ _) (by cp ax o') x))
  obtain ⟨F0, cF, fF⟩ := foot_ex ax d'.1 C M
  obtain ⟨D2, m3, eD⟩ := fF C (cll ax _ _)
  have hF0 : d'.1 ≠ F0 := fun k => axes_disj ax hup hn ie id' (fun x => hed' (Subtype.ext x)) (ofC (by rw [k]; exact cF)) (cll ax _ _)
  have lF := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cF hMC.symm lC lM
  have lD := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl m3.1) hF0 ld lF
  have eM : G.Cong M d'.1 M D2 := by
    obtain ⟨D3, m4, e4⟩ := fF M (crr ax _ _)
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m4 m3] at e4
  have eH : G.Cong H d'.1 H D2 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (pHC _ ld) (pHC _ lD) (cong_refl ax.h1 ax.h2 _ _) eD
  have eq3 : ∀ W, G.Cong W P1 W Q1 → G.Cong W d'.1 W D2 := fun W hW => plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 kC kM kH eD eM eH (off rH oH.1) hW
  have q3 : (geomF G N Pc).Per d e d' := F_right ax hup hn hNP (n := d') ie (ofC cF) m3 ke kNe kd eq3
  -- n and d′ are on one side of ed
  have hed : e ≠ d := fun k => off rH oH.1 (toC (by
    have i2 := id
    have x := d1
    rw [← k] at i2 x
    have o := isAxis_out ax hup hn hNP ie i2
    have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact c3 ax (isAxis_ne hNP i2) (cll ax _ _) (by cp ax o') x))
  have ax1 := axial_of kd kNd id
  have kN : ¬ G.Cong N P1 N Q1 := fun k => hN1 (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (eq1 N k)))
  have kd' : ¬ G.Cong d'.1 P1 d'.1 Q1 := fun k => hF0 (by
    have x := ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 (eq3 _ k))
    have b := m3.1
    rw [← x] at b
    exact ax.h6 _ _ b)
  have kK : ¬ G.Cong K P1 K Q1 := fun k => kd' (axial_hit ax hup hn hNP hPQ1 ax1 k id' d1')
  have kA : G.Cong A P1 A Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cH) oH.1.symm kC kH
  have o1 : G.OSP P1 Q1 N K := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hA.symm kC kA kN kK (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os (cll ax _ _) (out_symm oK))
  have o2 : G.OSP P1 Q1 d'.1 K := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 he ke kNe kd' kK (F_side ax hup hn hNP ie id' d1' hed')
  have o3 : G.OSP P1 Q1 N d'.1 := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ1 kC kM kH (off rH oH.1) o1 (by obtain ⟨Z, a, b⟩ := o2; exact ⟨Z, b, a⟩)
  have c1 : ¬ (geomF G N Pc).Col d e n := fun k => kN (plane_of_colF ax hup hn hNP hPQ1 ax1 hed.symm k kd ke)
  have c2 : ¬ (geomF G N Pc).Col d e d' := fun k => kd' (plane_of_colF ax hup hn hNP hPQ1 ax1 hed.symm k kd ke)
  have fin : (geomF G N Pc).OS d e n d' := by
    rcases ts_or_os hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 hF.h8 F9 c1 c2 with ⟨-, -, t, ct, bt⟩ | o
    · exfalso
      have kt := plane_of_colF ax hup hn hNP hPQ1 ax1 hed.symm ct kd ke
      obtain ⟨Nt, U, it, cU, bU⟩ := hit ax bt
      exact osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ1 kC kM kH (off rH oH.1) o3
        ⟨kN, kd', U, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cU (isAxis_ne hNP it) kt (isAxis_in ax hup hn hPQ1 ax1 kt it), bU⟩
    · exact o
  exact ⟨n, e, d, d', rfl, ⟨norm N rN, off rN hNC, toC (cll ax _ _) , Pc, hPc, e.2⟩, ⟨J, fd⟩, ⟨J', fd'⟩, q1, q2, q3, fin, ⟨Ne, ie, e1⟩, Nd, id, d1⟩

include hup hn in
/-- The perpendicular of the plane, and the parallel to it through n. -/
theorem F_rect_axis {C A G' N : P} (nG : ¬ G.Col C A G') (os : G.OS C A N G') : ∃ M Pc, M ≠ C ∧ G.Per A C M ∧ G.Per G' C M ∧
    G.BolyaiPar N Pc C M := by
  obtain ⟨R, S, hRS, rC, rA, rG⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C A G'
  have hCA := (ncne ax nG).1
  have nN : ¬ G.Col C A N := by obtain ⟨_, a, -⟩ := os; exact a.1
  have rN : G.Cong N R N S := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hCA rC rA rG os
  obtain ⟨M, hMC, pA, pG⟩ := hn C A G'
  have norm := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS rC rA rG (fun k => nG (by cp ax k)) hMC (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG)
  obtain ⟨Pc, hPc⟩ := par_exists3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (A := C) (M := M) (E := N) (fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm _ rN) (by cp ax k) with q | q
    · exact hMC q
    · exact (ncne ax nN).2.1 q.symm)
  exact ⟨M, Pc, hMC, pA, pG, hPc⟩

end FRect

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- The length Γ of the unit arc is positive. -/
theorem arcGamma_pos (hS : G.SPar) : 0 < L.arcGamma ax hup hn := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  obtain ⟨i, hi, -, hr, -⟩ := L.bolyai_30_S ax hup hn hS
  obtain ⟨M', E, f1⟩ := circ_exists ax hup hn L.hAM
  have r := hr f1
  rw [← Real.exp_neg, ← Real.sinh_eq] at r
  have s := sinh_pos_of_pos (div_pos ((L.amFrame ax).len_pos ax L.hAM) hi)
  have a : 0 < L.arcGamma ax hup hn * L.arc ax hup hn E L.M := by
    change 0 < L.arcLen ax hup hn E L.M
    rw [r]; exact mul_pos hi s
  by_contra k
  push Not at k
  have hne : E ≠ L.M := fun k => by
    obtain ⟨-, m, c, -⟩ := f1
    exact m (by rw [← k]; exact c)
  linarith [mul_nonpos_of_nonpos_of_nonneg k (L.arc_pos ax hup hn hArc hne).le]

/-- **The arcs are a length on F**, a multiple of any other one. -/
theorem F_arc_len (hS : G.SPar) {N Pc : P} (hNP : N ≠ Pc) (hF : (geomF G N Pc).Abs) (F : (geomF G N Pc).Frame) :
    ∃ k : ℝ, 0 < k ∧ ∀ {x y : {X : P // G.FSurf N Pc X}}, x ≠ y → L.arcLen ax hup hn x.1 y.1 = k * F.len hF x y := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have Γ0 := L.arcGamma_pos ax hup hn hS
  classical
  let l : {X : P // G.FSurf N Pc X} → {X : P // G.FSurf N Pc X} → ℝ := fun x y => if x = y then 0 else L.arcLen ax hup hn x.1 y.1
  have lv : ∀ {x y}, x ≠ y → l x y = L.arcLen ax hup hn x.1 y.1 := fun h => by simp [l, h]
  have l0 : ∀ x, l x x = 0 := fun x => by simp [l]
  have m : IsLen (geomF G N Pc) l := by
    refine ⟨fun {x y z} b => ?_, fun {x y z w} c => ?_, fun {x y} h => ?_, l0⟩
    · by_cases h1 : y = x
      · rw [h1, l0, zero_add]
      by_cases h2 : y = z
      · rw [h2, l0, add_zero]
      have h3 : x ≠ z := fun k => h1 (by rw [← k] at b; exact (hF.h6 _ _ b).symm)
      rw [lv h3, lv (Ne.symm h1), lv h2]
      exact L.F_arc_add ax hup hn hS hNP b h1 h2
    · by_cases h1 : x = y
      · have h2 : z = w := hF.h3 _ _ _ (by rw [h1] at c; exact cong_symm hF.h1 hF.h2 c)
        rw [h1, h2, l0, l0]
      · have h2 : z ≠ w := fun k => h1 (hF.h3 _ _ _ (by rw [k] at c; exact c))
        rw [lv h1, lv h2]
        unfold arcLen
        rw [L.arc_congr ax hup hn hArc c]
    · rw [lv h]; exact mul_pos Γ0 (L.arc_pos ax hup hn hArc (fun k => h (Subtype.ext k)))
  obtain ⟨k, k0, hk⟩ := len_prop hF F m
  exact ⟨k, k0, fun h => by rw [← hk, lv h]⟩

/-- **sin² + cos² = 1**: in the figure of `F_rect`, ○cn² = ○hn² + ○kn². -/
theorem rho_pyth (hS : G.SPar) {C A G' N H K : P} (p : G.Per A C G') (hA : A ≠ C) (hG : G' ≠ C) (os : G.OS C A N G')
    (oH : G.Out C H A) (oK : G.Out C K G') (fH : ∀ U, G.Col C A U → G.Per U H N) (fK : ∀ U, G.Col C G' U → G.Per U K N) :
    L.rho ax hup hn C N ^ 2 = L.rho ax hup hn H N ^ 2 + L.rho ax hup hn K N ^ 2 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  obtain ⟨M, Pc, hMC, pA, pG, hPc⟩ := F_rect_axis ax hup hn (by obtain ⟨_, -, t⟩ := os; exact t.1) os
  have hNP : N ≠ Pc := hPc.2.1.symm
  obtain ⟨n, e, d, d', en, f1, ⟨J, f2⟩, ⟨J', f3⟩, q1, q2, q3, o, -⟩ := F_rect ax hup hn p hA hG os oH oK fH fK hMC pA pG hPc
  obtain ⟨hF, h9, nS⟩ := F_plane ax hup hn hNP
  obtain ⟨Φ⟩ := aframe_exists hF
  let F : (geomF G N Pc).Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs hF Φ.bA, Φ.hAp, (ncne hF Φ.nE).1⟩
  obtain ⟨k, k0, hk⟩ := L.F_arc_len ax hup hn hS hNP hF F
  -- the rectangle
  have c := lambert_eq hF h9 nS (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 q1) q3 q2 o
  have py := pyth_plane hF h9 Φ F nS q2
  have ec := F.len_cong hF c
  rw [← ec] at py
  have ne : ∀ {K J : P} {t : {X : P // G.FSurf N Pc X}}, G.CircFig K J N t.1 → t ≠ n := fun f k => by
    obtain ⟨-, m, c, -⟩ := f
    exact m (by rw [← en, ← k]; exact c)
  have v : ∀ {K J : P} {t : {X : P // G.FSurf N Pc X}}, G.CircFig K J N t.1 → L.rho ax hup hn K N = k / L.arcGamma ax hup hn * F.len hF t n := fun {K J t} f => by
    have a := hk (ne f)
    rw [en, arcLen, L.rho_circ ax hup hn hArc f] at a
    rw [div_mul_eq_mul_div, eq_div_iff (L.arcGamma_pos ax hup hn hS).ne', ← a]; ring
  rw [v f1, v f2, v f3]
  linear_combination (k / L.arcGamma ax hup hn) ^ 2 * py

/-- **"Ex §29 fit 1 : sin u = ½(A + A⁻¹)"**, in Bolyai's way: let cn ∥ am, ac ⊥ am, and u the angle acn.  By §30 (from §29)
½(A − A⁻¹) = cos u : sin u, and sin² u + cos² u = 1 on F, so ½(A + A⁻¹) · sin u = 1.  Nothing of §31 is used. -/
theorem sin_par (hS : G.SPar) {A M C N : P} (p : G.Per M A C) (h : G.BolyaiPar C N A M) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {D : P} (bD : G.Bet Lg.A D Lg.M) (_ : D ≠ Lg.A) (hDM : D ≠ Lg.M),
      Lg.bigX ax hup hn D bD hDM = Real.exp ((L.amFrame ax).len ax Lg.A D / i)) ∧
    ∀ {u : ℝ}, L.SinOf ax hup hn N C A u → u * Real.cosh ((L.amFrame ax).len ax A C / i) = 1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  obtain ⟨i, hi, hX, hr, hz⟩ := L.bolyai_30_S ax hup hn hS
  refine ⟨i, hi, hX, fun {u} hu => ?_⟩
  obtain ⟨G', H, K, f⟩ := parFig_exists ax hup hn hS p h
  have f' := f
  obtain ⟨-, hCA, -, pG, hG, os, oH, oK, fH, fK⟩ := f
  have hAC : A ≠ C := hCA.symm
  obtain ⟨M', E, fc⟩ := circ_exists ax hup hn hAC
  have t := hz f' fc
  have py := L.rho_pyth ax hup hn hS pG hAC hG os oH oK fH fK
  rw [hr fc, ← Real.exp_neg, ← Real.sinh_eq] at t
  have nN : ¬ G.Col C A N := by obtain ⟨_, a, -⟩ := os; exact a.1
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have hNH : N ≠ H := fun k => nN (by rw [k]; cp ax cH)
  have hNC : N ≠ C := (ncne ax nN).2.1.symm
  -- sin u
  have s : u * L.rho ax hup hn C N = L.rho ax hup hn H N := by
    obtain ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
    exact L.sinOf_rho ax hup hn hS hArc (fH C (cll ax _ _)) oH.1.symm hNH ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t,
      conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax hNC) oH (orefl ax hY) (orefl ax hZ), e⟩
  have rC := L.rho_pos ax hup hn hArc hNC.symm
  have rH := L.rho_pos ax hup hn hArc hNH.symm
  have u0 : 0 < u := by
    by_contra q
    push Not at q
    nlinarith
  have t' : Real.sinh ((L.amFrame ax).len ax A C / i) * L.rho ax hup hn H N = L.rho ax hup hn K N :=
    mul_left_cancel₀ hi.ne' (by linear_combination t)
  have e : (u * Real.cosh ((L.amFrame ax).len ax A C / i)) ^ 2 = 1 := by
    refine mul_right_cancel₀ (pow_pos rC 2).ne' ?_
    rw [← t', ← s] at py
    rw [mul_pow, Real.cosh_sq]
    linear_combination -py
  have c0 := mul_pos u0 (Real.cosh_pos ((L.amFrame ax).len ax A C / i))
  exact (sq_eq_sq₀ c0.le zero_le_one).1 (by rw [e, one_pow])

/-- **Bolyai, Appendix §31, II, entirely in his way**: "Ex §27. sequitur (si βm ||| γn sit) cos α : sin β = 1 : sin u; ex §29
autem fit 1 : sin u = ½(A + A⁻¹); itaque cos α : sin β = ½(A + A⁻¹) = ½(e^{a/i} + e^{−a/i})".  The first step is the limit of
§27 (`kappa_sin_limit`), the second is `sin_par`; neither uses an equation of §31. -/
theorem bolyai_31_II (hS : G.SPar) {A B C N : P} (p : G.Per A C B) (hAC : A ≠ C) (hBC : B ≠ C) (h : G.BolyaiPar B N C A) :
    ∃ i : ℝ, 0 < i ∧ (∀ (Lg : G.LFrame) {D : P} (bD : G.Bet Lg.A D Lg.M) (_ : D ≠ Lg.A) (hDM : D ≠ Lg.M),
      Lg.bigX ax hup hn D bD hDM = Real.exp ((L.amFrame ax).len ax Lg.A D / i)) ∧
      ∀ {a u cα sβ : ℝ}, a = (L.amFrame ax).len ax B C / i → L.SinOf ax hup hn N B C u → L.CosOf ax hup hn B A C cα →
        L.SinOf ax hup hn A B C sβ → cα * u = sβ ∧ 1 / u = 1 / 2 * (Real.exp a + Real.exp (-a)) ∧
          cα = 1 / 2 * (Real.exp a + Real.exp (-a)) * sβ := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have hcb := fun L' : G.LFrame => L'.chordBound_S ax hup hn hS
  have hsb := fun U V : P => summitBound ax hup hn (L.amFrame ax) U V
  have p' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  have hAB : A ≠ B := fun e => hAC (by rw [← e] at p; exact per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  obtain ⟨i, hi, hX, H⟩ := L.sin_par ax hup hn hS p h
  refine ⟨i, hi, hX, fun {a u cα sβ} ha h1 h2 h3 => ?_⟩
  have k := L.kappa_sin_limit ax hup hn hS h p' h1
  have c := L.cosOf_rho ax hup hn hS hArc hcb hsb p hAC hBC h2
  have s := L.sinOf_rho ax hup hn hS hArc p' hBC hAC h3
  have a1 : L.rho ax hup hn A B = L.rho ax hup hn B A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
  have a2 : L.rho ax hup hn A C = L.rho ax hup hn C A := L.rho_congr ax hup hn hArc (ax.h1 _ _)
  rw [a1, a2] at c
  have l : cα * u = sβ := mul_right_cancel₀ (L.rho_pos ax hup hn hArc hAB.symm).ne' (by
    linear_combination u * c - s + L.rho ax hup hn C A * k)
  have e : 1 / 2 * (Real.exp a + Real.exp (-a)) = Real.cosh a := by rw [Real.cosh_eq]; ring
  have q := H h1
  rw [(L.amFrame ax).len_comm ax C B, ← ha] at q
  have u0 : u ≠ 0 := fun z => by rw [z, zero_mul] at q; exact zero_ne_one q
  rw [e]
  refine ⟨l, by rw [div_eq_iff u0]; linarith, ?_⟩
  linear_combination Real.cosh a * l - cα * q

end LFrame

section RcDih

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {S : Set P}
include ax hup hn

/-- A perpendicular to ok at o, constructed on the side of a constructed point x. -/
theorem rc3_perp_side {O K X : P} (o : RC3 G S O) (k : RC3 G S K) (x : RC3 G S X) (n : ¬ G.Col O K X) :
    ∃ U, RC3 G S U ∧ U ≠ O ∧ (∀ W, G.Col O K W → G.Per W O U) ∧ G.OS O K X U := by
  have hOK := (ncne ax n).1
  obtain ⟨P0, Q0, hPQ, rO, rK, rX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O K X
  obtain ⟨U, u, rU, nU, pU⟩ := rc3_perp ax hup hPQ o k x n rO rK rX
  have hUO := (ncne ax nU).2.1.symm
  have all : ∀ {U}, G.Per K O U → ∀ W, G.Col O K W → G.Per W O U := fun p W c => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hOK.symm (by cp ax c)
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ (u := ⟨O, rO⟩) (v := ⟨K, rK⟩) (w := ⟨X, rX⟩) n
  have t1 : ¬ (G.planeG P0 Q0).Col ⟨O, rO⟩ ⟨K, rK⟩ ⟨X, rX⟩ := n
  have t2 : ¬ (G.planeG P0 Q0).Col ⟨O, rO⟩ ⟨K, rK⟩ ⟨U, rU⟩ := nU
  rcases ts_or_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 t1 t2 with ⟨-, -, T, cT, bT⟩ | h
  · obtain ⟨V, m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O U
    have cV : G.Col O U V := by cb ax m.1
    have hVO : V ≠ O := fun e => hUO (by have := m.2; rw [e] at this; exact ax.h3 _ _ _ this)
    have nV : ¬ G.Col O K V := fun c => nU (c3 ax hVO.symm (cll ax _ _) (by cp ax c) (by cp ax cV))
    refine ⟨V, rc3_reflect ax u o m, hVO, all (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU) hUO cV)), U, ?_, ?_⟩
    · exact ⟨n, nU, T.1, cT, bT⟩
    · exact ⟨nV, nU, O, cll ax _ _, bs ax m.1⟩
  · exact ⟨U, u, hUO, all pU, LFrame.os_of_T h⟩

/-- A length laid off on a ray, constructed. -/
theorem rc3_lay {O X C D : P} (o : RC3 G S O) (x : RC3 G S X) (c : RC3 G S C) (d : RC3 G S D) (hXO : X ≠ O) (hCD : C ≠ D) :
    ∃ Y, RC3 G S Y ∧ G.Out O Y X ∧ G.Cong O Y C D := by
  have _ := hup
  have _ := hn
  obtain ⟨Y, oY, e⟩ := LFrame.ray_pt ax hXO hCD
  have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  exact ⟨Y, .lc o x o c d hXO.symm (by cp ax this) e, oY, e⟩

/-- **An angle of two half-planes, laid off at another edge with ruler and compass** (Euclid I.23, in the planes
perpendicular to the edges): on the side of e of the plane otb there is a constructed d with ∠(otb, otd) = ∠(cpx, cpy). -/
theorem rc3_dih {C P' X Y O T B E P0 Q0 : P} {θ : ℝ} (rc : RC3 G S C) (rp : RC3 G S P') (rx : RC3 G S X) (ry : RC3 G S Y)
    (sol : Solid4 G C P' X Y) (hθ : IsDih G C P' X Y θ) (o : RC3 G S O) (t : RC3 G S T) (b : RC3 G S B) (e : RC3 G S E)
    (n : ¬ G.Col O T B) (hPQ : P0 ≠ Q0) (kO : G.Cong O P0 O Q0) (kT : G.Cong T P0 T Q0) (kB : G.Cong B P0 B Q0)
    (kE : ¬ G.Cong E P0 E Q0) : ∃ D, RC3 G S D ∧ G.OSP P0 Q0 E D ∧ IsDih G O T B D θ := by
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  have hOT := (ncne ax n).1
  -- the plane angle at c
  obtain ⟨U, ru, hU, pU, sU⟩ := rc3_perp_side ax hup hn rc rp rx (sol.ncol ax hn)
  obtain ⟨V, rv, hV, pV, sV⟩ := rc3_perp_side ax hup hn rc rp ry (sol.swap23.ncol ax hn)
  have a1 := (dih_at ax hup hn pf sol pU pV sU sV).1 hθ
  have n1 := dih_ncol ax hup hn sol sU sV
  -- the first arm at o
  obtain ⟨U0, ru0, hU0, pU0, sU0⟩ := rc3_perp_side ax hup hn o t b n
  obtain ⟨U1, r1, o1, e1⟩ := rc3_lay ax hup hn o ru0 rc ru hU0 hU.symm
  have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
  have pU1 : ∀ W, G.Col O T W → G.Per W O U1 := fun W k => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pU0 W k)) hU0 (by cp ax c1))
  have sU1 : G.OS O T B U1 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 sU0 (cll ax _ _) (out_symm o1)
  have kU1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOT kO kT kB (os_symm sU1)
  -- the plane perpendicular to ot at o
  have nE : ¬ G.Col O T E := fun k => kE (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOT kO kT)
  have nc : ∀ R S' : P, R ≠ S' → ∃ E, RC3 G S E ∧ ¬ G.Cong E R E S' := fun R S' h => by
    by_contra q
    push Not at q
    exact kE (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup h (q O o) (q T t) (q B b) kO kT kB n (q E e))
  obtain ⟨V0, P1, Q1, X1, X2, cV0, hV0, hPQ1, x1, x2, nX, lO, l1, l2, iff⟩ := rc3_normal_plane ax hup hn nc o t hOT o
  have on : ∀ {W}, G.Per T O W → G.Cong W P1 W Q1 := fun {W} p => (iff W).2 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hOT.symm (by cp ax cV0))
  have off : ∀ {W}, G.Cong W P1 W Q1 → ∀ Z, G.Col O T Z → G.Per Z O W := fun {W} k Z cZ =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ((iff W).1 k) hV0 (c3 ax hOT (cll ax _ _) (by cp ax cV0) cZ)
  have l3 := on (pU1 T (crr ax _ _))
  -- a point of it on the side of e
  obtain ⟨R, S', -, m1, m2, m3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O T E
  obtain ⟨Q, -, pQ, hQ, sQ⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOT m1 m2 m3 nE
  have lQ := on (pQ T (crr ax _ _))
  have offP : ∀ {W}, G.OS O T E W → ¬ G.Cong W P0 W Q0 := fun s k => kE (os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOT kO kT k s)
  have kQ := offP sQ
  have nQ : ¬ G.Col O U1 Q := fun k => kQ (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k o1.1.symm kO kU1)
  -- the second arm
  obtain ⟨F, g, sF⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := U) (B := C) (C := V) (D := U1) (E := O) (Pp := Q) n1 o1.1 nQ
  have lF := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o1.1.symm lO l3 lQ sF
  obtain ⟨V1, o2, e2⟩ := LFrame.ray_pt ax g.2.2.2.1 hV.symm
  have c2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2
  have lV1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax c2) g.2.2.2.1.symm lO lF
  have eUV : G.Cong U V U1 V1 := g.2.2.2.2 U V U1 V1 (orefl ax hU) (orefl ax hV) (orefl ax o1.1) o2 (by cg ax e1) (by cg ax e2)
  have rV1 : RC3 G S V1 := .cc hPQ1 o x1 x2 nX lO l1 l2 o rc rv r1 ru rv lO l3 lV1 o1.1.symm e2 (by cg ax eUV)
  have sV1 : G.OS O U1 Q V1 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm sF) (cll ax _ _) (out_symm o2)
  have nV1 : ¬ G.Col O U1 V1 := by obtain ⟨_, -, q⟩ := sV1; exact q.1
  have kV1 : ¬ G.Cong V1 P0 V1 Q0 := fun k => kQ (os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o1.1.symm kO kU1 k sV1)
  have s1 : G.OSP P0 Q0 E Q := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOT kO kT kE kQ sQ
  have s2 : G.OSP P0 Q0 Q V1 := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o1.1.symm kO kU1 kQ kV1 sV1
  have nTV : ¬ G.Col O T V1 := fun k => kV1 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOT kO kT)
  refine ⟨V1, rV1, osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ kO kT kB n s1 s2, O, U1, V1, cll ax _ _, pU1, off lV1, sU1, os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nTV, ?_⟩
  obtain ⟨a, ha⟩ := isAng_exists ax hup hn nV1
  rwa [isAng_conga ax pf n1 nV1 (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax hU) (orefl ax hV) (orefl ax o1.1) o2) a1 ha]

/-- **Bolyai, Appendix §37, first part, by Fig. 7 with ruler and compass**: "In am ||| bn reperitur tale a, ut sit am ≏ bn".
Let am ∥ bn, and t a point outside their plane.  From a, m, b, n, t every step of the figure is constructed: the parallel gt
(§34) with bg ⊥ gt, the point c, the parallel cp (§34), the half-plane tgd (`rc3_dih`), the line dq (§36), and ba ⊥ dq. -/
theorem bolyai_37_fig7_all {A M B N T P0 Q0 : P} (h : G.BolyaiPar B N A M) (hPQ : P0 ≠ Q0) (rA : G.Cong A P0 A Q0)
    (rM : G.Cong M P0 M Q0) (rB : G.Cong B P0 B Q0) (rT : ¬ G.Cong T P0 T Q0) (cA : RC3 G S A) (cM : RC3 G S M)
    (cB : RC3 G S B) (cN : RC3 G S N) (cT : RC3 G S T) :
    ∃ A', RC3 G S A' ∧ G.Col A M A' ∧ ∃ W, G.Col A M W ∧ G.Corr A' W B N := by
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  have rN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rA rM rB h
  have hBN : B ≠ N := h.2.1.symm
  have nT : ¬ G.Col B N T := fun k => rT (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hBN rB rN)
  -- the parallel through t, and the foot g of b
  obtain ⟨T', cT', pT⟩ := rc3_par ax hup hn cB cN cT nT
  have hTT := pT.2.1.symm
  obtain ⟨R1, S1, hRS1, u1, u2, u3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B N T
  have dis : ∀ {Z}, G.Col T T' Z → ¬ G.Col B N Z := fun k1 k2 => par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS1 u1 u2 u3 pT k1 k2
  have nB : ¬ G.Col T T' B := fun k => dis k (cll ax _ _)
  obtain ⟨G0, cg, fG⟩ := foot_ex ax B T T'
  have cG := rc3_foot ax hup hn cT cT' cB nB cg fG
  -- gt₁ ∥ bn is on the same line
  obtain ⟨T1, cT1, hT⟩ := rc3_par ax hup hn cB cN cG (dis cg)
  obtain ⟨S', p', cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn pT cg
  have oS := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn p' hT)
  have c1 : G.Col T T' T1 := c3 ax p'.2.1.symm (c3 ax hTT cg cS (cll ax _ _)) (c3 ax hTT cg cS (crr ax _ _)) (by cp ax oS)
  have hGT : G0 ≠ T1 := hT.2.1.symm
  have rG : ¬ G.Cong G0 P0 G0 Q0 := fun k => rT (by
    have k1 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rB rN k hT
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (c3 ax hTT cg c1 (cll ax _ _)) hGT k k1)
  have rT1 : ¬ G.Cong T1 P0 T1 Q0 := fun k => rG (par_off3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (P0 := P0) (Q0 := Q0) (A := B) (M := N)
    (fun X Y hX p => par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rB rN hX p) hT (crr ax _ _) k)
  have pG : G.Per B G0 T1 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fG T1 c1)
  -- c and cp
  obtain ⟨C, mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 G0 B
  have cC := rc3_reflect ax cB cG mC
  have hBG : B ≠ G0 := fun e => dis cg (by rw [← e]; exact cll ax _ _)
  have hCG : C ≠ G0 := fun e => hBG (by have := mC.2; rw [e] at this; exact ax.h3 _ _ _ this)
  have nBG : ¬ G.Col G0 T1 B := fun k => nB (c3 ax hGT (c3 ax hTT cg c1 (cll ax _ _)) (c3 ax hTT cg c1 (crr ax _ _)) k)
  have nC : ¬ G.Col G0 T1 C := fun k => nBG (c3 ax hCG.symm (cll ax _ _) (by cp ax k) (by cb ax mC.1))
  obtain ⟨P', cP, hP⟩ := rc3_par ax hup hn cG cT1 cC nC
  -- the plane tgb, and the angle at c
  obtain ⟨P1, Q1, hPQ1, kG, kT, kB⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn G0 T1 B
  have kN : G.Cong N P1 N Q1 := by
    obtain ⟨R2, S2, hRS2, w1, w2, w3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B N G0
    exact par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 kG kT kB (par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hRS2 w1 w2 w3 hT)
  have kA : ¬ G.Cong A P1 A Q1 := fun k => rG (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 kB kN k rB rN rA (fun q => par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ rA rM rB h q (cll ax _ _)) kG)
  have kC := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mC.1) hBG kB kG
  have kP := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 kG kT kC hP
  have nCB : ¬ G.Col C P' B := fun k => by
    obtain ⟨R2, S2, hRS2, w1, w2, w3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn G0 T1 C
    have hBC : B ≠ C := fun e => hBG (by have b := mC.1; rw [← e] at b; exact ax.h6 _ _ b)
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS2 w1 w2 w3 hP (Z := G0) (c3 ax hBC.symm (cll ax _ _) (by cp ax k) (by cb ax mC.1)) (cll ax _ _)
  have sol : Solid4 G C P' B A := fun ⟨_, _, hh, a1, a2, a3, a4⟩ => kA (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hh a1 a2 a3 kC kP kB nCB a4)
  obtain ⟨θ, hθ⟩ := dih_exists ax hup hn pf sol
  obtain ⟨D, cD, oD, hD⟩ := rc3_dih ax hup hn cC cP cB cA sol hθ cG cT1 cB cA nBG hPQ1 kG kT kB kA
  exact bolyai_37_fig7_rc ax hup hn h hPQ rA rM rB rT1 hT pG mC hP hPQ1 kG kT kB hθ oD hD cA cM cB cG cT1 cD

end RcDih

end Tarski
end Bolyai.Absolute
