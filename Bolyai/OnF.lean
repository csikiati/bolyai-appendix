import Bolyai.Free

/-!
# Constructions in space and on F (§36, §37, §38)

* `RC3`: constructible in space with ruler and compass.  A plane may be used only through three
  constructed points; plane constructions carry over (`rc3_of_rc`).
* **§36**: `bolyai_36_line` (the common point of a line and a plane), `bolyai_36_meets` (when the
  ray cp meets the plane: "si haec in bcq cadat"), `bolyai_36_planes` (the common line of two
  planes).  `rc3_normal` is Euclid XI.11.
* **§37**: `corr37`: on am ∥ bn the point f with fw ≏ bn.  The mirror line of §5 is constructed,
  from the incenter of a, b and the two parallels; Bolyai uses his Fig. 7, a plane outside and §36.
  `geomF` is F as a geometry: its lines are the L-lines (`colF_of_plane`, `plane_of_colF`),
  its distances the chords.  `bolyai_37`: what ruler and compass construct on F is constructed in
  space: lines of F are cut as planes (§36), a circle of F lies in the plane perpendicular
  to the axis of its centre (§18, `disc_foot`).
* **§38**: `LFrame.bolyai_38`: X = 1 : sin nbq for x = jh; `LFrame.bolyai_38_two`: a constructed
  distance with X = 2.

§36 and §37 hold in absolute space, whether Σ or S holds; §38 assumes S.  Nothing else is assumed.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Constructions in space, and §36 -/

/-- **Constructible in space with ruler and compass** from the points of S: the given points; the
common point of two lines, each through two constructed points; the points of such a line at the
distance of two constructed points from a third; and in the plane of three constructed points the
common points of two circles about constructed centres with constructed radii.  A plane is used only
through three constructed points; that lines and planes, planes and planes may be cut is §36. -/
inductive RC3 (G : Tarski P) (S : Set P) : P → Prop
  | given {X : P} : X ∈ S → RC3 G S X
  | ll {A B C D X : P} : RC3 G S A → RC3 G S B → RC3 G S C → RC3 G S D → A ≠ B → C ≠ D →
      ¬ (G.Col A B C ∧ G.Col A B D) → G.Col A B X → G.Col C D X → RC3 G S X
  | lc {A B O C D X : P} : RC3 G S A → RC3 G S B → RC3 G S O → RC3 G S C → RC3 G S D → A ≠ B →
      G.Col A B X → G.Cong O X C D → RC3 G S X
  | cc {P0 Q0 U V W O C D O' C' D' X : P} : P0 ≠ Q0 → RC3 G S U → RC3 G S V → RC3 G S W →
      ¬ G.Col U V W → G.Cong U P0 U Q0 → G.Cong V P0 V Q0 → G.Cong W P0 W Q0 →
      RC3 G S O → RC3 G S C → RC3 G S D → RC3 G S O' → RC3 G S C' → RC3 G S D' →
      G.Cong O P0 O Q0 → G.Cong O' P0 O' Q0 → G.Cong X P0 X Q0 → O ≠ O' → G.Cong O X C D →
      G.Cong O' X C' D' → RC3 G S X

/-- The constructed points of a plane. -/
def InPl (G : Tarski P) (S : Set P) (P0 Q0 : P) : Set {X : P // G.Cong X P0 X Q0} :=
  {x | RC3 G S x.1}

/-- **Plane constructions are constructions of space**, in the plane of three constructed points. -/
theorem rc3_of_rc {S : Set P} {P0 Q0 U V W : P} (hPQ : P0 ≠ Q0) (u : RC3 G S U) (v : RC3 G S V)
    (w : RC3 G S W) (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) {x : {X : P // G.Cong X P0 X Q0}}
    (r : RC (G.planeG P0 Q0) (InPl G S P0 Q0) x) : RC3 G S x.1 := by
  induction r with
  | given h => exact h
  | ll _ _ _ _ h1 h2 h3 h4 h5 a b c d =>
    exact .ll a b c d (fun e => h1 (Subtype.ext e)) (fun e => h2 (Subtype.ext e)) h3 h4 h5
  | lc _ _ _ _ _ h1 h2 h3 a b o c d => exact .lc a b o c d (fun e => h1 (Subtype.ext e)) h2 h3
  | @cc O _ _ O' _ _ X _ _ _ _ _ _ h1 h2 h3 o c d o' c' d' =>
    exact .cc hPQ u v w n hU hV hW o c d o' c' d' O.2 O'.2 X.2 (fun e => h1 (Subtype.ext e)) h2 h3

section Space

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {S : Set P}
include ax

theorem rc3_reflect {M A B : P} (a : RC3 G S A) (m : RC3 G S M) (h : G.Midpoint M A B) :
    RC3 G S B := by
  by_cases e : A = M
  · rw [e] at h
    rw [← ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 h.2)]
    exact m
  · exact .lc a m m m a e (by cb ax h.1) (by cg ax (h.2))

/-- Two right angles at b with the leg cb in common and equal hypotenuses have equal other legs. -/
theorem leg_cong {C B Y Y' : P} (p : G.Per C B Y) (p' : G.Per C B Y') (e : G.Cong C Y C Y') :
    G.Cong B Y B Y' := by
  -- on one line through b, such points are equal or symmetric about b
  have key : ∀ {T T' V : P}, V ≠ B → G.Col B V T → G.Col B V T' → G.Per C B V → G.Cong C T C T' →
      T ≠ T' → G.Midpoint B T T' := by
    intro T T' V hV c1 c2 q e hT
    obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 T T'
    have cK : G.Col B V K := c3 ax hT
      (c3 ax hV.symm c1 c2 (cll ax _ _)) (c3 ax hV.symm c1 c2 (crr ax _ _)) (by cb ax mK.1)
    have hTK : T ≠ K := fun k => hT (by rw [← k] at mK; exact ax.h3 _ _ _ (by have := mK.2; cg ax this))
    have q1 : G.Per B K C := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (⟨T', mK, e⟩ : G.Per C K T)) hTK
      (c3 ax hV.symm cK c1 (cll ax _ _))
    have q2 : G.Per K B C := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q) hV cK
    have eK : B = K := per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1)
    rw [eK]; exact mK
  by_cases hY : Y = B
  · by_cases hY' : Y' = B
    · rw [hY, hY']; exact cong_refl ax.h1 ax.h2 _ _
    · exact absurd ((key hY' (cll ax _ _) (crr ax _ _) p' (by rw [← hY]; exact e) (Ne.symm hY')).2)
        (fun k => hY' (ax.h3 _ _ _ (by cg ax k)))
  by_cases hY' : Y' = B
  · exact absurd ((key hY (cll ax _ _) (crr ax _ _) p (by rw [← hY']; cg ax e) (Ne.symm hY)).2)
      (fun k => hY (ax.h3 _ _ _ (by cg ax k)))
  obtain ⟨Y1, o1, e1⟩ := LFrame.ray_pt ax hY (Ne.symm hY')
  have c1 : G.Col B Y Y1 := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1; cp ax this
  have q1 : G.Per C B Y1 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hY c1)
  have e2 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 q1 p' (cong_refl ax.h1 ax.h2 _ _) e1
  by_cases h : Y = Y1
  · rw [h]; exact e1
  · have m := key hY (crr ax _ _) c1 p (ctr ax e (by cg ax e2)) h
    exact absurd m.1 (fun b => not_bet_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o1) b)

/-- If cb is perpendicular to a plane and co to its line oy, then bo is perpendicular to oy. -/
theorem perp3 {P0 Q0 C B O Y : P} (hO : G.Cong O P0 O Q0) (hY : G.Cong Y P0 Y Q0) (hYO : Y ≠ O)
    (pB : ∀ X, G.Cong X P0 X Q0 → G.Per C B X) (e : G.Per Y O C) : G.Per Y O B := by
  obtain ⟨Y', mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O Y
  have hY' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (A := Y) (B := O) (X := Y') (by cb ax mY.1) hYO hY hO
  have eC : G.Cong C Y C Y' := by
    obtain ⟨Y2, m2, e2⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 e
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mY] at e2; exact e2
  exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨Y', mY, leg_cong ax (pB Y hY) (pB Y' hY') eC⟩

include hup hn

/-- Euclid I.12 in space: the foot of the perpendicular from a constructed point to a line. -/
theorem rc3_foot {U V D B : P} (u : RC3 G S U) (v : RC3 G S V) (d : RC3 G S D)
    (n : ¬ G.Col U V D) (cB : G.Col U V B) (p : ∀ W, G.Col U V W → G.Per W B D) : RC3 G S B := by
  obtain ⟨P0, Q0, hPQ, hU, hV, hD⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn U V D
  have hUV := (ncne ax n).1
  have hB := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hUV hU hV
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨U, hU⟩ ⟨V, hV⟩ ⟨D, hD⟩ from n)
  exact rc3_of_rc hPQ u v d n hU hV hD (rc_foot axT h9 (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) (D := ⟨D, hD⟩)
    (B := ⟨B, hB⟩) (.given u) (.given v) (fun e => hUV (congrArg Subtype.val e)) (.given d) cB
    (fun W k => per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W.1 k)))

omit hn in
/-- Euclid I.11 in space: a perpendicular to ac at a in the plane of a, c, e. -/
theorem rc3_perp {P0 Q0 A C E : P} (hPQ : P0 ≠ Q0) (a : RC3 G S A) (cc : RC3 G S C)
    (e : RC3 G S E) (n : ¬ G.Col A C E) (hA : G.Cong A P0 A Q0) (hC : G.Cong C P0 C Q0)
    (hE : G.Cong E P0 E Q0) :
    ∃ X, RC3 G S X ∧ G.Cong X P0 X Q0 ∧ ¬ G.Col A C X ∧ G.Per C A X := by
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨C, hC⟩ ⟨E, hE⟩ from n)
  obtain ⟨X, r, nX, pX⟩ := rc_perp axT h9 (S := InPl G S P0 Q0) (A := ⟨A, hA⟩) (C := ⟨C, hC⟩)
    (.given a) (.given cc) (fun k => (ncne ax n).1 (congrArg Subtype.val k))
  exact ⟨X.1, rc3_of_rc hPQ a cc e n hA hC hE r, X.2, nX, per_of_T pX⟩

/-- Euclid I.10 in space. -/
theorem rc3_mid {A B E M : P} (a : RC3 G S A) (b : RC3 G S B) (e : RC3 G S E)
    (n : ¬ G.Col A B E) (m : G.Midpoint M A B) : RC3 G S M := by
  obtain ⟨P0, Q0, hPQ, hA, hB, hE⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A B E
  have hM := plane_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 m.1 hA hB
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨B, hB⟩ ⟨E, hE⟩ from n)
  exact rc3_of_rc hPQ a b e n hA hB hE (rc_mid axT h9 (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) (M := ⟨M, hM⟩)
    (.given a) (.given b) m)

/-- **Euclid XI.11**: the perpendicular from a constructed point c to the plane of three constructed
points; its foot b is constructed. -/
theorem rc3_normal {P0 Q0 U V W C : P} (hPQ : P0 ≠ Q0) (u : RC3 G S U) (v : RC3 G S V)
    (w : RC3 G S W) (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) (rC : RC3 G S C) (nC : ¬ G.Cong C P0 C Q0) :
    ∃ B, RC3 G S B ∧ G.Cong B P0 B Q0 ∧ ∀ X, G.Cong X P0 X Q0 → G.Per C B X := by
  have hUV := (ncne ax n).1
  have nUVC : ¬ G.Col U V C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hUV hU hV)
  obtain ⟨D, cD, pD⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nUVC
  have d := rc3_foot ax hup hn u v rC nUVC cD pD
  have hD := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cD hUV hU hV
  -- a point u' ≠ d of the line uv
  obtain ⟨U', u', cU', hU'⟩ : ∃ U', RC3 G S U' ∧ G.Col U V U' ∧ U' ≠ D := by
    by_cases e : U = D
    · exact ⟨V, v, crr ax _ _, fun k => hUV (e.trans k.symm)⟩
    · exact ⟨U, u, cll ax _ _, e⟩
  have hU'0 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cU' hUV hU hV
  have nD : ¬ G.Col D U' W := fun k => n (by
    have k1 := c3 ax hUV cD cU' (cll ax _ _)
    have k2 := c3 ax hUV cD cU' (crr ax _ _)
    exact c3 ax hU'.symm k1 k2 k)
  obtain ⟨E, e, hE, nE, pE⟩ := rc3_perp ax hup hPQ d u' w nD hD hU'0 hW
  have hDE := (ncne ax nE).2.1
  have nDEC : ¬ G.Col D E C := fun k => nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hDE hD hE)
  obtain ⟨B, cB, pB⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nDEC
  have b := rc3_foot ax hup hn d e rC nDEC cB pB
  have hB := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hDE hD hE
  have hCB : C ≠ B := fun k => nC (by rw [k]; exact hB)
  -- u'd is perpendicular to the plane c d e
  obtain ⟨P1, Q1, hPQ1, hD1, hE1, hC1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn D E C
  have all := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hD1 hE1 hC1 (fun k => nDEC (by cp ax k)) hU' pE (pD U' cU')
  obtain ⟨C', mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B C
  have hC'1 : G.Cong C' P1 C' Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (A := C) (B := B) (by cb ax mC.1) hCB hC1
    (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cB hDE hD1 hE1)
  have eD : G.Cong D C D C' := by
    obtain ⟨C2, m2, e2⟩ := pB D (cll ax _ _)
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mC] at e2; exact e2
  have pU : G.Per U' B C := ⟨C', mC, l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (all C hC1) (all C' hC'1) (cong_refl ax.h1 ax.h2 _ _) eD⟩
  -- a second direction in the plane
  refine ⟨B, b, hB, ?_⟩
  by_cases hBD : B = D
  · refine normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hB hE hU'0 (fun k => nE (by rw [hBD] at k; cp ax k)) hCB
      (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pB E (crr ax _ _))) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU)
  · refine normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hB hD hU'0 (fun k => nE ?_) hCB
      (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pB D (cll ax _ _))) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU)
    have k1 : G.Col B D E := by cp ax cB
    exact c3 ax hBD (crr ax _ _) (by cp ax k) k1

omit hn in
/-- A plane is the set of all points x with xbc a right angle, if cb is perpendicular to it. -/
theorem normal_mem {P0 Q0 U V W B C X : P} (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0) (hCB : C ≠ B)
    (pB : ∀ X, G.Cong X P0 X Q0 → G.Per C B X) (p : G.Per C B X) : G.Cong X P0 X Q0 := by
  obtain ⟨C', mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B C
  have hCC : C ≠ C' := fun e => hCB (by rw [← e] at mC; exact ax.h6 _ _ mC.1)
  have go : ∀ {Y}, G.Per C B Y → G.Cong Y C Y C' := fun q => by
    obtain ⟨C2, m2, e2⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mC] at e2; exact e2
  exact plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hCC (go (pB _ hU)) (go (pB _ hV)) (go (pB _ hW)) hU hV hW n (go p)

/-- **Bolyai, Appendix §36, a line and a plane**: "Si fuerint data recta cp~ et planum mab~ …
sectio … reperitur".  The common point x of the line cp and the plane of three constructed points is
constructed: with cb perpendicular to the plane and bn ⊥ bc in the plane bcp, x is on bn. -/
theorem bolyai_36_line {P0 Q0 U V W C D X : P} (hPQ : P0 ≠ Q0) (u : RC3 G S U) (v : RC3 G S V)
    (w : RC3 G S W) (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0) (hV : G.Cong V P0 V Q0)
    (hW : G.Cong W P0 W Q0) (rC : RC3 G S C) (rD : RC3 G S D) (hCD : C ≠ D)
    (nC : ¬ G.Cong C P0 C Q0) (hX : G.Cong X P0 X Q0) (cX : G.Col C D X) : RC3 G S X := by
  obtain ⟨B, b, hB, pB⟩ := rc3_normal ax hup hn hPQ u v w n hU hV hW rC nC
  have hCB : C ≠ B := fun k => nC (by rw [k]; exact hB)
  by_cases k : G.Col B C D
  · -- cd is the perpendicular itself
    have e : X = B := by
      by_contra hXB
      have c1 : G.Col C B X := c3 ax hCD (cll ax _ _) (by cp ax k) cX
      exact nC (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (A := B) (B := X) (by cp ax c1) (Ne.symm hXB) hB hX)
    rw [e]; exact b
  obtain ⟨P1, Q1, hPQ1, hB1, hC1, hD1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B C D
  obtain ⟨N, nn, hN1, nN, pN⟩ := rc3_perp ax hup hPQ1 b rC rD k hB1 hC1 hD1
  have hN := normal_mem ax hup n hU hV hW hCB pB pN
  have hBN := (ncne ax nN).2.1
  have cN : G.Col B N X := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hB hN hX hB1 hN1
    (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cX hCD hC1 hD1) hC1 nC
  exact .ll rC rD b nn hCD hBN (fun h => nC (by
    exact absurd (c3 ax hCD h.1 (cll ax _ _) (crr ax _ _)) k)) cX cN

/-- **§36, when the line meets the plane** ("si haec in bcq cadat"): let cb be perpendicular to the
plane, bn ⊥ bc in it on the side of p, and cq ∥ bn.  The ray cp meets the plane exactly if it runs
inside the angle bcq. -/
theorem bolyai_36_meets {P0 Q0 B C D N Q : P} (hB : G.Cong B P0 B Q0) (hN : G.Cong N P0 N Q0)
    (nC : ¬ G.Cong C P0 C Q0) (os : G.OS B C D N) (h : G.BolyaiPar C Q B N) :
    (∃ X, G.OnRay C D X ∧ G.Cong X P0 X Q0) ↔ (G.InAngle D B C Q ∧ ¬ G.Out C D Q) := by
  have nN := h.1
  have hBN := (ncne ax nN).1
  have nD : ¬ G.Col B C D := by obtain ⟨_, u, -⟩ := os; exact u.1
  constructor
  · rintro ⟨X, r, hX⟩
    have o : G.Out C X D := r.resolve_left (fun e => nC (by rw [← e]; exact hX))
    obtain ⟨P1, Q1, hPQ1, hB1, hN1, hC1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B N C
    have hD1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (ncne ax nD).1 hB1 hC1 hN1 os
    have hX1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o)) o.2.1.symm hC1 hD1
    have cX : G.Col B N X := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 hB hN hX hB1 hN1 hX1 hC1 nC
    have os2 : G.OS B C X N := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nD) (crr ax _ _)
      (out_symm o))) os
    have nX : ¬ G.Col B C X := by obtain ⟨_, u, -⟩ := os2; exact u.1
    have oX : G.Out B X N := by
      refine out_of_col ax.h3 ax.h4 ax.h6 ax.h7 (ncne ax nX).2.1.symm hBN.symm (by cp ax cX) (fun b => ?_)
      have nN' : ¬ G.Col B C N := by obtain ⟨_, -, u⟩ := os2; exact u.1
      exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nX, nN', B, cll ax _ _, b⟩ os2
    have hQ1 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hB1 hN1 hC1 h
    obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ1
      (show ¬ (G.planeG P1 Q1).Col ⟨B, hB1⟩ ⟨N, hN1⟩ ⟨C, hC1⟩ from nN)
    obtain ⟨i, k⟩ := par_inangle axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 (A := ⟨B, hB1⟩) (M := ⟨N, hN1⟩) (B := ⟨C, hC1⟩)
      (N := ⟨Q, hQ1⟩) (D := ⟨X, hX1⟩) (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h) (out_T.2 oX)
    have i' : G.InAngle X B C Q := (inangle_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 i
    exact ⟨inangle_out_inner ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 i' o, fun o' => k (out_T.2 (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o o'))⟩
  · rintro ⟨i, k⟩
    obtain ⟨X, r, r'⟩ := h.2.2.2 D i k
    refine ⟨X, r, ?_⟩
    rcases r' with e | o
    · rw [e]; exact hB
    · exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this) hBN hB hN

omit hn in
/-- The line of two planes, from the foot o on it of the perpendicular from c: if the foot b of c on
the first plane is not o, the perpendicular to ob at o in that plane is the common line. -/
theorem meet_line {P0 Q0 U V W C B O Y : P} (hPQ : P0 ≠ Q0) (u : RC3 G S U)
    (v : RC3 G S V) (w : RC3 G S W) (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0) (hB : G.Cong B P0 B Q0)
    (hO : G.Cong O P0 O Q0) (hY : G.Cong Y P0 Y Q0)
    (pB : ∀ X, G.Cong X P0 X Q0 → G.Per C B X) (e : G.Per Y O C) (b : RC3 G S B) (o : RC3 G S O)
    (hBO : B ≠ O) (hYO : Y ≠ O) : ∃ Z, RC3 G S Z ∧ Z ≠ O ∧ G.Col O Y Z := by
  have pY := perp3 ax hO hY hYO pB e
  obtain ⟨E, re, hE, nE⟩ : ∃ E, RC3 G S E ∧ G.Cong E P0 E Q0 ∧ ¬ G.Col O B E := by
    by_contra h
    have h' : ∀ E, RC3 G S E → G.Cong E P0 E Q0 → G.Col O B E := fun E r p => by
      by_contra k; exact h ⟨E, r, p, k⟩
    exact n (c3 ax hBO.symm (h' U u hU) (h' V v hV) (h' W w hW))
  obtain ⟨Z, z, hZ, nZ, pZ⟩ := rc3_perp ax hup hPQ o b re nE hO hB hE
  refine ⟨Z, z, (ncne ax nZ).2.1.symm, ?_⟩
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨B, hB⟩ ⟨E, hE⟩ from nE)
  have q := per_per_col axT.h1 axT.h2 axT.h3 axT.h5 axT.h6 h9 (A := ⟨Y, hY⟩) (B := ⟨Z, hZ⟩)
    (X := ⟨O, hO⟩) (C := ⟨B, hB⟩) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ))
    (fun k => hBO (congrArg Subtype.val k).symm)
  have q' : G.Col Y Z O := q
  cp ax q'

/-- **Bolyai, Appendix §36, two planes**: "Et si fuerint data duo plana pcq~, mab~ … sectio ipsorum".
Two different planes, each through three constructed points, that have a common point: two different
points of their common line are constructed.  As Bolyai: from a point c off both planes cb and cr
perpendicular to them; in the plane bcr the lines bn ⊥ bc and rk ⊥ rc meet in o; the common line is
the perpendicular at o to ob (or to or) in one of the planes. -/
theorem bolyai_36_planes {P0 Q0 P1 Q1 U V W U' V' W' X : P} (hPQ : P0 ≠ Q0) (hPQ1 : P1 ≠ Q1)
    (u : RC3 G S U) (v : RC3 G S V) (w : RC3 G S W) (n : ¬ G.Col U V W) (hU : G.Cong U P0 U Q0)
    (hV : G.Cong V P0 V Q0) (hW : G.Cong W P0 W Q0) (u' : RC3 G S U') (v' : RC3 G S V')
    (w' : RC3 G S W') (n' : ¬ G.Col U' V' W') (hU' : G.Cong U' P1 U' Q1)
    (hV' : G.Cong V' P1 V' Q1) (hW' : G.Cong W' P1 W' Q1) (hX : G.Cong X P0 X Q0)
    (hX1 : G.Cong X P1 X Q1) (diff : ∃ Z, G.Cong Z P0 Z Q0 ∧ ¬ G.Cong Z P1 Z Q1) :
    ∃ Y Z, RC3 G S Y ∧ RC3 G S Z ∧ Y ≠ Z ∧
      ∀ T, G.Col Y Z T ↔ (G.Cong T P0 T Q0 ∧ G.Cong T P1 T Q1) := by
  obtain ⟨X1, hXX, hX10, hX11⟩ := planes_meet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ hPQ1 hU hV hW n hU' hV' hW' n' hX hX1
  obtain ⟨Z0, hZ0, nZ0⟩ := diff
  -- a point of each plane off the other
  obtain ⟨s, rs, hs, ns⟩ : ∃ s, RC3 G S s ∧ G.Cong s P0 s Q0 ∧ ¬ G.Cong s P1 s Q1 := by
    by_contra h
    have h' : ∀ E, RC3 G S E → G.Cong E P0 E Q0 → G.Cong E P1 E Q1 := fun E r p => by
      by_contra k; exact h ⟨E, r, p, k⟩
    exact nZ0 (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hU hV hW (h' U u hU) (h' V v hV) (h' W w hW) n hZ0)
  have on : ∀ T, G.Cong T P0 T Q0 → G.Cong T P1 T Q1 → G.Col X X1 T := fun T h0 h1 =>
    plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ hX1 hX11 h1 hX hX10 h0 hs ns
  have back : ∀ T, G.Col X X1 T → G.Cong T P0 T Q0 ∧ G.Cong T P1 T Q1 := fun T k =>
    ⟨plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hXX.symm hX hX10, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hXX.symm hX1 hX11⟩
  obtain ⟨t, rt, ht, nt⟩ : ∃ t, RC3 G S t ∧ G.Cong t P1 t Q1 ∧ ¬ G.Cong t P0 t Q0 := by
    by_contra h
    have h' : ∀ E, RC3 G S E → G.Cong E P1 E Q1 → G.Cong E P0 E Q0 := fun E r p => by
      by_contra k; exact h ⟨E, r, p, k⟩
    have e2 : G.Cong s P1 s Q1 := plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ (h' U' u' hU') (h' V' v' hV') (h' W' w' hW')
      hU' hV' hW' n' hs
    exact ns e2
  have hst : s ≠ t := fun k => ns (by rw [k]; exact ht)
  -- the point c off both planes, and its perpendiculars cb and cr
  obtain ⟨E, re, nE⟩ : ∃ E, RC3 G S E ∧ ¬ G.Col s t E := by
    by_contra h
    have h' : ∀ E, RC3 G S E → G.Col s t E := fun E r => by
      by_contra k; exact h ⟨E, r, k⟩
    exact n (c3 ax hst (h' U u) (h' V v) (h' W w))
  obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s t
  have rC := rc3_mid ax hup hn rs rt re nE mC
  have hsC : s ≠ C := fun k => hst (by
    rw [← k] at mC; exact ax.h3 _ _ _ (by have := mC.2; cg ax this))
  have htC : t ≠ C := fun k => hst (by rw [← k] at mC; exact ax.h3 _ _ _ mC.2)
  have nC0 : ¬ G.Cong C P0 C Q0 := fun k => nt (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl mC.1) hsC hs k)
  have nC1 : ¬ G.Cong C P1 C Q1 := fun k => ns (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl (bs ax mC.1)) htC ht k)
  obtain ⟨B, b, hB, pB⟩ := rc3_normal ax hup hn hPQ u v w n hU hV hW rC nC0
  obtain ⟨R, r, hR, pR⟩ := rc3_normal ax hup hn hPQ1 u' v' w' n' hU' hV' hW' rC nC1
  have hCB : C ≠ B := fun k => nC0 (by rw [k]; exact hB)
  have hCR : C ≠ R := fun k => nC1 (by rw [k]; exact hR)
  have hBR : B ≠ R := fun k => ns (normal_mem ax hup n' hU' hV' hW' hCR pR (by rw [← k]; exact pB s hs))
  -- the foot o of c on the common line
  have nXC : ¬ G.Col X X1 C := fun k => nC0 (back C k).1
  obtain ⟨O, cO, pO⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nXC
  obtain ⟨hO0, hO1⟩ := back O cO
  obtain ⟨Y, cY, hYO⟩ : ∃ Y, G.Col X X1 Y ∧ Y ≠ O := by
    by_cases e : X = O
    · exact ⟨X1, crr ax _ _, fun k => hXX (k.trans e.symm)⟩
    · exact ⟨X, cll ax _ _, e⟩
  obtain ⟨hY0, hY1⟩ := back Y cY
  have qB := perp3 ax hO0 hY0 hYO pB (pO Y cY)
  have qR := perp3 ax hO1 hY1 hYO pR (pO Y cY)
  have nCBR : ¬ G.Col C B R := fun k => hBR (by
    have k1 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pB O hO0) hCB (by cp ax k)
    have k2 := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pR O hO1) hCR (by cp ax k)
    exact per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k2))
  -- the plane perpendicular to the common line at o
  obtain ⟨Y', mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O Y
  have hYY : Y ≠ Y' := fun e => hYO (by rw [← e] at mY; exact ax.h6 _ _ mY.1)
  have go : ∀ {T}, G.Per Y O T → G.Cong T Y T Y' := fun q => by
    obtain ⟨Y2, m2, e2⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mY] at e2; exact e2
  have only : ∀ {T}, G.Col X X1 T → G.Cong T Y T Y' → T = O := fun {T} k e => by
    have q : G.Per T O Y := ⟨Y', mY, e⟩
    exact (per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q (c3 ax hXX.symm k cO cY)).resolve_right hYO
  have gC := go (pO Y cY)
  have gB := go qB
  have gR := go qR
  have gO : G.Cong O Y O Y' := by have := mY.2; cg ax this
  obtain ⟨N, rn, gN, nN, pN⟩ := rc3_perp ax hup hYY b rC r (fun k => nCBR (by cp ax k)) gB gC gR
  obtain ⟨K, rk, gK, nK, pK⟩ := rc3_perp ax hup hYY r rC b (fun k => nCBR (by cp ax k)) gR gC gB
  have hN := normal_mem ax hup n hU hV hW hCB pB pN
  have hK := normal_mem ax hup n' hU' hV' hW' hCR pR pK
  have hBN := (ncne ax nN).2.1
  have hRK := (ncne ax nK).2.1
  have cN : G.Col B N O := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hYY hB hN hO0 gB gN gO gC nC0
  have cK : G.Col R K O := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hYY hR hK hO1 gR gK gO gC nC1
  have o : RC3 G S O := .ll b rn r rk hBN hRK (fun ⟨k1, k2⟩ => hRK (by
    rw [only (on R (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k1 hBN hB hN) hR) gR,
      only (on K (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k2 hBN hB hN) hK) gK])) cN cK
  -- the perpendicular at o
  obtain ⟨Z, z, hZO, cZ⟩ : ∃ Z, RC3 G S Z ∧ Z ≠ O ∧ G.Col O Y Z := by
    by_cases h : B = O
    · exact meet_line ax hup hPQ1 u' v' w' n' hU' hV' hW' hR hO1 hY1 pR (pO Y cY) r o
        (fun k => hBR (h.trans k.symm)) hYO
    · exact meet_line ax hup hPQ u v w n hU hV hW hB hO0 hY0 pB (pO Y cY) b o h hYO
  have cZX : G.Col X X1 Z := by
    have k1 := c3 ax hXX.symm cO cY (cll ax _ _)
    have k2 := c3 ax hXX.symm cO cY (crr ax _ _)
    exact c3 ax hYO.symm k1 k2 cZ
  refine ⟨O, Z, o, z, hZO.symm, fun T => ⟨fun k => back T ?_, fun k => ?_⟩⟩
  · have k1 := c3 ax hXX.symm cO cZX (cll ax _ _)
    have k2 := c3 ax hXX.symm cO cZX (crr ax _ _)
    exact c3 ax hZO.symm k1 k2 k
  · exact c3 ax hXX.symm cO cZX (on T k.1 k.2)

end Space

/-! ### §37: the corresponding point, with ruler and compass -/

section Corr37

variable (ax : G.Abs) (h9 : G.A9) {S : Set P}
include ax h9

/-- The incenter o of a, b and the parallels, and its feet q, r on am and bn, are constructed. -/
theorem rc_incenter {A B M N : P} (h : G.BolyaiPar B N A M) (a : RC G S A) (b : RC G S B)
    (m : RC G S M) (n : RC G S N) : ∃ O Q R, RC G S O ∧ RC G S Q ∧ RC G S R ∧ G.Out A Q M ∧
      (∀ Y, G.Col A M Y → G.Per Y Q O) ∧ G.Out B R N ∧ (∀ Y, G.Col B N Y → G.Per Y R O) ∧
      G.Cong O Q O R ∧ O ≠ Q := by
  have nB : ¬ G.Col A M B := h.1
  obtain ⟨nABN, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h
  have hAB : A ≠ B := by
    intro e; rw [e] at nB; exact nB (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M B)))
  have nBAM : ¬ G.Col B A M := fun k => nB (col_rot k)
  obtain ⟨K1, M', oM', mK1, hK1A, rK1, pK1⟩ := bisect_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nBAM
  obtain ⟨K2, N', oN', mK2, hK2B, rK2, pK2⟩ := bisect_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nABN
  have hM'A : M' ≠ A := oM'.1
  have hN'B : N' ≠ B := oN'.1
  -- m' is off ab, n' is off ba
  have nABM' : ¬ G.Col A B M' := fun k =>
    nBAM (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hM'A) (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k))
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M' A))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM'))
  have nBAN' : ¬ G.Col B A N' := fun k =>
    nABN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hN'B) (col_rot (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k))
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N' B))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oN'))
  -- k1 is off ab, k2 is off ba
  have hK1B : K1 ≠ B := by
    intro e; rw [e] at mK1
    exact nABM' (by rw [eq_of_cong_null ax.h1 ax.h2 ax.h3 mK1.2]; exact Or.inl (bet_trivial ax.h3 ax.h4 A M'))
  have hK2A : K2 ≠ A := by
    intro e; rw [e] at mK2
    exact nBAN' (by rw [eq_of_cong_null ax.h1 ax.h2 ax.h3 mK2.2]; exact Or.inl (bet_trivial ax.h3 ax.h4 B N'))
  have nK1 : ¬ G.Col A B K1 := fun k =>
    nABM' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hK1B) (col_rot k)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 K1 B))) (Or.inl mK1.1))
  have nK2 : ¬ G.Col B A K2 := fun k =>
    nBAN' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hK2A) (col_rot k)
      (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 K2 A))) (Or.inl mK2.1))
  -- the bisector from b meets the ray am
  have inK2 : G.InAngle K2 A B N :=
    inangle_out_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nBAN'
      ⟨hAB, hN'B, hK2B, K2, mK2.1, Or.inr (out_refl ax.h3 ax.h4 hK2B)⟩ oN'
  have noK2 : ¬ G.Out B K2 N := fun o => by
    have hBN : B ≠ N := Ne.symm o.2.1
    have hK2N' : K2 ≠ N' := by
      intro e; rw [e] at mK2
      exact nBAN' (by rw [ax.h3 A N' N' mK2.2]; exact Or.inl (bet_trivial ax.h3 ax.h4 B N'))
    have cK2 : G.Col B N K2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o)
    have cN' : G.Col B N N' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oN')
    have cB : G.Col B N B := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N B))
    have cN : G.Col B N N := Or.inl (bet_trivial ax.h3 ax.h4 B N)
    exact nABN (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hK2N'
      (Or.inr (Or.inr mK2.1))
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBN cK2 cN' cB)
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBN cK2 cN' cN))
  obtain ⟨X, rBX, rAX⟩ := h.2.2.2 K2 inK2 noK2
  have hXB : X ≠ B := by
    intro e; rw [e] at rAX
    rcases rAX with e' | o
    · exact hAB e'.symm
    · exact nB (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm o))
  have oBX : G.Out B X K2 := by
    rcases rBX with e | o
    · exact (hXB e).elim
    · exact o
  have hXA : X ≠ A := by
    intro e; rw [e] at oBX; exact nK2 (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oBX)
  have oAX : G.Out A X M := by
    rcases rAX with e | o
    · exact (hXA e).elim
    · exact o
  -- the bisector from a crosses bx at o
  have inK1 : G.InAngle K1 B A X :=
    inangle_out_right ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nABM'
      ⟨Ne.symm hAB, hM'A, hK1A, K1, mK1.1, Or.inr (out_refl ax.h3 ax.h4 hK1A)⟩
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oM' (out_symm oAX))
  obtain ⟨-, -, -, O, bBOX, hO⟩ := inK1
  have oO1 : G.Out A O K1 := by
    rcases hO with e | o
    · exfalso; rw [e] at bBOX
      exact nBAM (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hXA) (Or.inr (Or.inr bBOX))
        (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 X A))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oAX))
    · exact o
  have nO : ¬ G.Col A B O := fun k =>
    nK1 (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm oO1.1) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 O A)))
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO1))
  have hOB : O ≠ B := by intro e; rw [e] at nO; exact nO (Or.inl (bet_trivial ax.h3 ax.h4 A B))
  have oO2 : G.Out B O K2 := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hOB, hXB, Or.inl bBOX⟩ oBX
  have nO' : ¬ G.Col B A O := fun k => nO (col_swap ax.h3 ax.h4 ax.h6 ax.h7 k)
  obtain ⟨Pf, cP, pP⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nO
  obtain ⟨-, Q, oQ, -, pQ, eQ⟩ :=
    bisect_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nBAM oM' hK1A rK1 pK1 oO1 nO cP pP
  obtain ⟨-, R, oR, -, pR, eR⟩ :=
    bisect_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nABN oN' hK2B rK2 pK2 oO2 nO'
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cP) (fun Y hY => pP Y (col_swap ax.h3 ax.h4 ax.h6 ax.h7 hY))
  have hOP : O ≠ Pf := by intro e; rw [← e] at cP; exact nO cP
  have eM' : G.Cong A M' A B := by
    obtain ⟨_, _, _, k⟩ := rK1; have := k A (cll ax _ _); cg ax this
  have eN' : G.Cong B N' B A := by
    obtain ⟨_, _, _, k⟩ := rK2; have := k B (cll ax _ _); cg ax this
  have m' : RC G S M' := .lc a m a a b oM'.2.1.symm (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM'; cp ax this) eM'
  have n' : RC G S N' := .lc b n b b a oN'.2.1.symm (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oN'; cp ax this) eN'
  have k1 := rc_mid ax h9 b m' mK1
  have k2 := rc_mid ax h9 a n' mK2
  have o : RC G S O := .ll a k1 b k2 hK1A.symm hK2B.symm (fun k => nK1 (by cp ax k.1))
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO1; cp ax this) (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO2; cp ax this)
  exact ⟨O, Q, R, o, rc_foot ax h9 a m oQ.2.1.symm o (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oQ; cp ax this) pQ,
    rc_foot ax h9 b n oR.2.1.symm o (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oR; cp ax this) pR, oQ, pQ, oR, pR,
    cong_trans ax.h1 ax.h2 (cong_symm ax.h1 ax.h2 eQ) eR, fun e => by rw [← e] at eQ; exact hOP (ax.h3 O Pf O eQ)⟩

/-- **The mirror of b is the corresponding point** (`corr_point_detail`, for a given mirror): with the
incenter o, its feet q, r and a line uv through o that swaps q and r, the mirror f of b lies on am and
bn ≏ fw. -/
theorem corr_mirror {A B M N O Q R U V F : P} (h : G.BolyaiPar B N A M) (oQ : G.Out A Q M)
    (pQ : ∀ Y, G.Col A M Y → G.Per Y Q O) (oR : G.Out B R N)
    (pR : ∀ Y, G.Col B N Y → G.Per Y R O) (hOQ : O ≠ Q) (hUV : U ≠ V) (cO : G.Col U V O)
    (rQ : G.ReflectL U V Q R) (rB : G.ReflectL U V B F) :
    G.Col A M F ∧ ∃ W, G.Col A M W ∧ G.Corr B N F W := by
  have bs : ∀ {X Y Z : P}, G.Bet X Y Z → G.Bet Z Y X := fun h => bet_symm ax.h3 ax.h4 ax.h6 ax.h7 h
  have nB : ¬ G.Col A M B := h.1
  have hAM : A ≠ M := ne_of_not_col ax.h3 ax.h4 ax.h6 ax.h7 nB
  have cQ : G.Col A M Q := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oQ)
  have cR : G.Col B N R := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oR)
  have nR : ¬ G.Col A M R := bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h cR
  have hQR : Q ≠ R := by intro e; rw [e] at cQ; exact nR cQ
  have hQA : Q ≠ A := oQ.1
  have hRB : R ≠ B := oR.1
  have rO : G.ReflectL U V O O := reflectL_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 cO
  have rR : G.ReflectL U V R Q := reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rQ
  have rF : G.ReflectL U V F B := reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rB
  -- f lies on am
  have pBRO : G.Per B R O := pR B (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 N B)))
  have pFQO : G.Per F Q O := reflectL_per ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rB rR rO pBRO
  have pAQO : G.Per A Q O := pQ A (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M A)))
  have cFAQ : G.Col F A Q := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 pFQO pAQO (Ne.symm hOQ)
  have cF : G.Col A M F :=
    col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hQA) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Q A)))
      (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oQ) (col_rot cFAQ)
  have hFB : F ≠ B := by intro e; rw [e] at cF; exact nB cF
  have cBRFQ : G.Cong B R F Q := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rB rR
  have cFRBQ : G.Cong F R B Q := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rF rR
  have hFQ : F ≠ Q := by intro e; rw [e] at cBRFQ; exact hRB (ax.h3 B R Q cBRFQ).symm
  -- d ahead of q on am, n2 ahead of r on bn, and rn2 ∥ qd
  obtain ⟨D, hAQD, eD⟩ := ax.h4 A Q A Q
  have hDQ : D ≠ Q := by
    intro e; rw [e] at eD; exact hQA (eq_of_cong_null ax.h1 ax.h2 ax.h3 eD).symm
  have hDA : D ≠ A := by intro e; rw [e] at hAQD; exact hQA (ax.h6 A Q hAQD).symm
  have oD : G.Out A D M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hDA, hQA, Or.inr hAQD⟩ oQ
  obtain ⟨N2, hBRN2, eN2⟩ := ax.h4 B R B R
  have hN2R : N2 ≠ R := by
    intro e; rw [e] at eN2; exact hRB (eq_of_cong_null ax.h1 ax.h2 ax.h3 eN2).symm
  have hN2B : N2 ≠ B := by intro e; rw [e] at hBRN2; exact hRB (ax.h6 B R hBRN2).symm
  have oN2 : G.Out B N N2 :=
    out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oR) ⟨hRB, hN2B, Or.inl hBRN2⟩
  have p3 : G.BolyaiPar R N2 Q D :=
    bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9
      (bolyai_par_src ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h oN2)
        (Or.inl hBRN2) (Ne.symm hN2R)) oD hAQD hDQ
  obtain ⟨nQRN2, os1⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p3
  -- b and f are off the line qr
  have nB' : ¬ G.Col Q R B := fun k =>
    bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hRB) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 R B)))
        (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oR) (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot k))) cQ
  have cAM_A : G.Col A M A := Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 M A))
  have cAM_M : G.Col A M M := Or.inl (bet_trivial ax.h3 ax.h4 A M)
  have nF' : ¬ G.Col Q R F := fun k =>
    nR (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hFQ)
      (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cQ cF cAM_A) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cQ cF cAM_M)
      (col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))))
  have cQRZ : ∀ {Z : P}, G.Col Q R Z → G.Col Q Z R := fun k =>
    col_swap ax.h3 ax.h4 ax.h6 ax.h7 (col_rot (col_rot k))
  -- b and f are not on opposite sides of qr
  have nts : ¬ G.TS Q R B F := by
    rintro ⟨-, -, Z, cZ, bZ⟩
    obtain ⟨Z', rZ⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U V Z
    have bZ' : G.Bet F Z' B := reflectL_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rB rZ rF bZ
    have cZ' : G.Col R Q Z' := reflectL_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rQ rR rZ cZ
    have hBF : B ≠ F := Ne.symm hFB
    by_cases hZZ : Z = Z'
    · rw [← hZZ] at rZ
      have mBF : G.Midpoint Z B F :=
        ⟨bZ, cong_left_comm ax.h1 ax.h2 (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rZ rB)⟩
      have mQR : G.Midpoint Z Q R := by
        rcases l7_20 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (cQRZ cZ) (l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hUV rZ rQ) with e | m
        · exact (hQR e).elim
        · exact m
      obtain ⟨W, cW, hWZ⟩ : ∃ W, G.Col U V W ∧ W ≠ Z := by
        by_cases hU : U = Z
        · exact ⟨V, Or.inl (bet_trivial ax.h3 ax.h4 U V), fun e => hUV (hU.trans e.symm)⟩
        · exact ⟨U, Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 V U)), hU⟩
      have eWB : G.Cong W B W F := by obtain ⟨_, _, _, k⟩ := rB; exact k W cW
      have eWQ : G.Cong W Q W R := by obtain ⟨_, _, _, k⟩ := rQ; exact k W cW
      have pB : G.Per B Z W := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨F, mBF, eWB⟩
      have pQ' : G.Per Q Z W := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨R, mQR, eWQ⟩
      have cBQZ : G.Col B Q Z := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 pB pQ' (Ne.symm hWZ)
      have hZQ : Z ≠ Q := by
        intro e; rw [e] at mQR; exact hQR (eq_of_cong_null ax.h1 ax.h2 ax.h3 mQR.2)
      exact nB' (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (Ne.symm hZQ) (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 Z Q)))
        (cQRZ cZ) (col_rot cBQZ))
    · exact hZZ (l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hQR hBF nB' cZ (col_swap ax.h3 ax.h4 ax.h6 ax.h7 cZ')
        (Or.inr (Or.inl (bs bZ))) (Or.inr (Or.inl bZ')))
  have osBF : G.OS Q R B F := by
    rcases ts_or_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nB' nF' with t | o
    · exact (nts t).elim
    · exact o
  -- so f and d are on opposite sides of qr, and q is between them
  have tsBN2 : G.TS Q R B N2 := ⟨nB', nQRN2, R, Or.inl (bet_trivial ax.h3 ax.h4 Q R), hBRN2⟩
  have t2 : G.TS Q R D F :=
    l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 tsBN2 osBF)) os1
  obtain ⟨nD, -, T, cT, bDTF⟩ := t2
  have hDF : D ≠ F := by
    intro e; rw [e] at bDTF; have := ax.h6 F T bDTF; rw [← this] at cT; exact nF' cT
  have cAM_D : G.Col A M D := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (out_symm oD)
  have eT : T = Q :=
    l6_21 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hQR hDF nD cT (Or.inr (Or.inl (bet_trivial ax.h3 ax.h4 R Q)))
      (Or.inr (Or.inl (bs bDTF))) (col3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hAM cAM_D cF cQ)
  rw [eT] at bDTF
  have bFQD : G.Bet F Q D := bs bDTF
  -- the angles at f and b
  have ang : G.CongA F B R B F Q :=
    l11_3_bis ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_refl ax.h3 ax.h4 hFB) (out_refl ax.h3 ax.h4 hRB)
      (out_refl ax.h3 ax.h4 (Ne.symm hFB)) (out_refl ax.h3 ax.h4 (Ne.symm hFQ))
      (cong_right_comm ax.h1 ax.h2 (cong_refl ax.h1 ax.h2 B F)) cBRFQ cFRBQ
  have ang2 : G.CongA B F D F B N :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_symm ax.h1 ax.h2 ang) (out_refl ax.h3 ax.h4 (Ne.symm hFB))
      ⟨hDF, Ne.symm hFQ, Or.inr bFQD⟩ (out_refl ax.h3 ax.h4 hFB) (out_symm oR)
  refine ⟨cF, ?_⟩
  -- where f lies relative to a
  have case1 : G.Bet A F D → ∃ W, G.Col A M W ∧ G.BolyaiPar B N F W ∧ G.CongA F B N B F W := fun hAFD =>
    ⟨D, cAM_D, bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h oD hAFD hDF,
      conga_symm ax.h1 ax.h2 ang2⟩
  rcases l5_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hDQ (bs hAQD) bDTF with hb | hb
  · by_cases hFA : F = A
    · apply case1; rw [hFA]; exact bet_trivial_left ax.h3 ax.h4 ax.h6 ax.h7 A D
    have hFAM : G.Bet F A M := bs (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oQ hb)
    have hFAD : G.Bet F A D := bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs hb) bFQD
    have hMF : M ≠ F := by intro e; rw [e] at hFAM; exact hFA (ax.h6 F A hFAM)
    have oFDM : G.Out F D M :=
      out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hDF, Ne.symm hFA, Or.inr hFAD⟩
        ⟨Ne.symm hFA, hMF, Or.inl hFAM⟩
    exact ⟨D, cAM_D,
      bolyai_par_ray ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (bolyai_par_back ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h hFAM hFA) oFDM,
      conga_symm ax.h1 ax.h2 ang2⟩
  · exact case1 (bet_exch3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (bs hb) hAQD)

end Corr37

section Rays37

variable (ax : G.Abs) (h9 : G.A9) {S : Set P}
include ax

/-- A constructed point on a given ray of a constructed line. -/
theorem rc_on_ray {A M F W : P} (a : RC G S A) (m : RC G S M) (hAM : A ≠ M) (f : RC G S F)
    (cF : G.Col A M F) (cW : G.Col A M W) (hW : W ≠ F) : ∃ Y, RC G S Y ∧ G.Out F Y W := by
  obtain ⟨Y, oY, eY⟩ := LFrame.ray_pt ax hW hAM
  have cY : G.Col F W Y := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY; cp ax this
  exact ⟨Y, .lc a m f a m hAM (by
    have k1 : G.Col F W A := c3 ax hAM cF cW (cll ax _ _)
    have k2 : G.Col F W M := c3 ax hAM cF cW (crr ax _ _)
    exact c3 ax hW.symm k1 k2 cY) eY, oY⟩

include h9

/-- The perpendicular bisector of qr, as a constructed mirror line. -/
theorem rc_perp_bisect {Q R O : P} (q : RC G S Q) (r : RC G S R) (hQR : Q ≠ R) (e : G.Cong O Q O R) :
    ∃ U V, RC G S U ∧ RC G S V ∧ U ≠ V ∧ G.Col U V O ∧ G.ReflectL U V Q R := by
  obtain ⟨K, mK⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 Q R
  have k := rc_mid ax h9 q r mK
  have hKQ : K ≠ Q := fun e' => hQR (by rw [e'] at mK; exact ax.h3 _ _ _ (by have := mK.2; cg ax this))
  obtain ⟨T, t, nT, pT⟩ := rc_perp ax h9 k q hKQ
  have hKT := (ncne ax nT).2.1
  have pO : G.Per O K Q := ⟨R, mK, e⟩
  have cO := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 pO (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT) hKQ
  have eK : G.Cong K Q K R := by have := mK.2; cg ax this
  have eT : G.Cong T Q T R := by
    obtain ⟨R', mR', eR'⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pT
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mK mR']; exact eR'
  exact ⟨K, T, k, t, hKT, by cp ax cO, K, cll ax _ _, mK, fun W hW => l4_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hW hKT eK eT⟩

/-- The mirror image of a constructed point in a constructed line. -/
theorem rc_mirror {U V B F : P} (u : RC G S U) (v : RC G S V) (hUV : U ≠ V) (b : RC G S B)
    (r : G.ReflectL U V B F) : RC G S F := by
  obtain ⟨X, cX, mX, k⟩ := r
  exact rc_reflect ax b (rc_foot ax h9 u v hUV b cX (fun W c => ⟨F, mX, k W c⟩)) mX

/-- **Bolyai, Appendix §37, first part**, in a plane: "In am ∥ bn reperitur tale a, ut sit am ≏ bn".
From a point and the direction of each of two parallels, ruler and compass give on am the point f
with fw ≏ bn. -/
theorem corr37 {A B M N : P} (h : G.BolyaiPar B N A M) (a : RC G S A) (b : RC G S B)
    (m : RC G S M) (n : RC G S N) :
    ∃ F W, RC G S F ∧ RC G S W ∧ G.Col A M F ∧ G.Col A M W ∧ G.Corr B N F W := by
  obtain ⟨O, Q, R, -, q, r, oQ, pQ, oR, pR, e, hOQ⟩ := rc_incenter ax h9 h a b m n
  have hAM := oQ.2.1.symm
  have hQR : Q ≠ R := fun k => bolyai_par_line ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oR; rw [← k] at this; cp ax this)
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oQ; cp ax this)
  obtain ⟨U, V, u, v, hUV, cO, rQ⟩ := rc_perp_bisect ax h9 q r hQR e
  obtain ⟨F, rB⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U V B
  have f := rc_mirror ax h9 u v hUV b rB
  obtain ⟨cF, W, cW, c⟩ := corr_mirror ax h9 h oQ pQ oR pR hOQ hUV cO rQ rB
  have hW : W ≠ F := fun k => c.1.1 (by rw [k]; exact caa ax _ _)
  obtain ⟨Y, y, oY⟩ := rc_on_ray ax a m hAM f cF cW hW
  have cY : G.Col F W Y := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY; cp ax this
  have fA : G.Col F W A := c3 ax hAM cF cW (cll ax _ _)
  have fM : G.Col F W M := c3 ax hAM cF cW (crr ax _ _)
  exact ⟨F, Y, f, y, cF, c3 ax hW.symm fA fM cY, corr_out ax c (out_symm oY)⟩

end Rays37

/-! ### F as a geometry, and constructions on F -/

/-- n gives the axis of x: the ray xn is am itself at x = a, and corresponds to am at the other
points of F. -/
def IsAxis (G : Tarski P) (A M X N : P) : Prop := (X = A ∧ N = M) ∨ G.Corr X N A M

/-- **The surface F of am as a geometry of its own** (§21): its points; y between x and z if the axis
of y separates x from z in the plane of the three axes (so the lines are the L-lines of F); segments
are equal if their chords are. -/
def geomF (G : Tarski P) (A M : P) : Tarski {X : P // G.FSurf A M X} :=
  ⟨fun x y z => y = x ∨ y = z ∨ ∃ N, IsAxis G A M y.1 N ∧ G.TS y.1 N x.1 z.1,
    fun x y z w => G.Cong x.1 y.1 z.1 w.1⟩

section OnF

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {A M : P}
include ax

omit ax in
theorem isAxis_F {X N : P} (h : IsAxis G A M X N) : G.FSurf A M X :=
  h.imp (fun e => e.1) (fun c => ⟨N, c⟩)

omit ax in
theorem isAxis_exists {X : P} (h : G.FSurf A M X) : ∃ N, IsAxis G A M X N :=
  h.elim (fun e => ⟨M, Or.inl ⟨e, rfl⟩⟩) (fun ⟨N, c⟩ => ⟨N, Or.inr c⟩)

omit ax in
theorem isAxis_ne (hAM : A ≠ M) {X N : P} (h : IsAxis G A M X N) : X ≠ N := by
  rcases h with ⟨e1, e2⟩ | c
  · rw [e1, e2]; exact hAM
  · exact c.1.2.1.symm

include hup hn

/-- An axial plane contains the axis of each of its points of F. -/
theorem isAxis_in {P0 Q0 X N : P} (hPQ : P0 ≠ Q0) (a : G.Axial A M P0 Q0) (hX : G.Cong X P0 X Q0)
    (h : IsAxis G A M X N) : G.Cong N P0 N Q0 := by
  rcases a with ⟨a, m⟩ | ⟨U, V, u, v, p⟩
  · rcases h with ⟨-, e⟩ | c
    · rw [e]; exact m
    · exact par_closed_am ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 a m X N hX c.1
  · rcases h with ⟨e1, e2⟩ | c
    · rw [e2]; rw [e1] at hX
      exact par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 u v hX (LFrame.par_swap ax hup hn p)
    · exact par_closed_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hPQ u v p X N hX c.1

omit ax hup hn in
/-- A plane with an axis of F is axial. -/
theorem axial_of {P0 Q0 X N : P} (hX : G.Cong X P0 X Q0) (hN : G.Cong N P0 N Q0)
    (h : IsAxis G A M X N) : G.Axial A M P0 Q0 := by
  rcases h with ⟨e1, e2⟩ | c
  · rw [e1] at hX; rw [e2] at hN; exact Or.inl ⟨hX, hN⟩
  · exact Or.inr ⟨X, N, hX, hN, c.1⟩

/-- Two axes of F correspond to each other. -/
theorem isAxis_corr {X N Y K : P} (h : IsAxis G A M X N) (h' : IsAxis G A M Y K) (hXY : X ≠ Y) :
    G.Corr X N Y K := by
  rcases h with ⟨e1, e2⟩ | c
  · rcases h' with ⟨e3, _⟩ | c'
    · exact absurd (e1.trans e3.symm) hXY
    · rw [e1, e2]; exact corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c'
  · rcases h' with ⟨e3, e4⟩ | c'
    · rw [e3, e4]; exact c
    · exact bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c c' (fun k => hXY (corr_unique3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c c' k))

/-- The axis of a point is one ray. -/
theorem isAxis_out {X N N' : P} (hAM : A ≠ M) (h : IsAxis G A M X N) (h' : IsAxis G A M X N') :
    G.Out X N N' := by
  rcases h with ⟨e1, e2⟩ | c
  · rcases h' with ⟨_, e4⟩ | c'
    · rw [e1, e2, e4]; exact orefl ax hAM.symm
    · exact absurd (cll ax _ _) (by rw [e1] at c'; exact c'.1.1)
  · rcases h' with ⟨e3, _⟩ | c'
    · exact absurd (cll ax _ _) (by rw [e3] at c; exact c.1.1)
    · exact omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn c.1 c'.1

/-- What corresponds to an axis is an axis. -/
theorem isAxis_trans {X N Y K : P} (h : IsAxis G A M X N) (c : G.Corr Y K X N) :
    ∃ K', IsAxis G A M Y K' ∧ G.Out Y K K' := by
  rcases h with ⟨e1, e2⟩ | d
  · rw [e1, e2] at c
    exact ⟨K, Or.inr c, orefl ax c.1.2.1⟩
  · have d' := corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn d
    by_cases e : Y = A
    · rw [e] at c ⊢
      exact ⟨M, Or.inl ⟨rfl, rfl⟩, omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn c.1 d'.1⟩
    · exact ⟨K, Or.inr (bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c d'
        (fun k => e (corr_unique3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c d' k))), orefl ax c.1.2.1⟩

/-- **The lines of F are its sections with axial planes**: points of an axial plane are collinear on F. -/
theorem colF_of_plane {P0 Q0 : P} (hAM : A ≠ M) (hPQ : P0 ≠ Q0) (a : G.Axial A M P0 Q0)
    (x y z : {X : P // G.FSurf A M X}) (hx : G.Cong x.1 P0 x.1 Q0) (hy : G.Cong y.1 P0 y.1 Q0)
    (hz : G.Cong z.1 P0 z.1 Q0) : (geomF G A M).Col x y z := by
  by_cases hxy : x = y
  · rw [hxy]; exact Or.inl (Or.inl rfl)
  obtain ⟨N, iN⟩ := isAxis_exists x.2
  have hXN := isAxis_ne hAM iN
  have hN := isAxis_in ax hup hn hPQ a hx iN
  have cur : ∀ w : {X : P // G.FSurf A M X}, G.Cong w.1 P0 w.1 Q0 → G.LCurve x.1 N P0 Q0 w.1 :=
    fun w hw => ⟨by
      by_cases e : w = x
      · exact Or.inl (congrArg Subtype.val e)
      · obtain ⟨K, iK⟩ := isAxis_exists w.2
        exact Or.inr ⟨K, isAxis_corr ax hup hn iK iN (fun k => e (Subtype.ext k))⟩, hw⟩
  let L : G.LFrame := ⟨x.1, N, P0, Q0, y.1, hPQ, hXN, hx, hN, cur y hy,
    fun k => hxy (Subtype.ext k.symm)⟩
  have go : ∀ u v w : {X : P // G.FSurf A M X}, L.LBet ax u.1 v.1 w.1 →
      (geomF G A M).Bet u v w := by
    rintro u v w ⟨-, cv, -, e | e | t⟩
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · refine Or.inr (Or.inr ?_)
      rcases (L.axis_spec ax cv).1 with ⟨e1, e2⟩ | c
      · refine ⟨N, by rw [e1]; exact iN, ?_⟩
        rw [e2] at t; exact t
      · obtain ⟨K', i, o⟩ := isAxis_trans ax hup hn iN c
        exact ⟨K', i, ts_sameline ax o.1.symm o.2.1.symm (cll ax _ _) (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o) t⟩
  rcases L.lbet_three ax hup hn (cur x hx) (cur y hy) (cur z hz) with h | h | h
  · exact Or.inl (go _ _ _ h)
  · exact Or.inr (Or.inl (go _ _ _ h))
  · exact Or.inr (Or.inr (go _ _ _ h))

/-- The converse: with two points of a line of F an axial plane contains the whole line. -/
theorem plane_of_colF {P0 Q0 : P} (hAM : A ≠ M) (hPQ : P0 ≠ Q0) (a : G.Axial A M P0 Q0)
    {x y z : {X : P // G.FSurf A M X}} (hxy : x ≠ y) (c : (geomF G A M).Col x y z)
    (hx : G.Cong x.1 P0 x.1 Q0) (hy : G.Cong y.1 P0 y.1 Q0) : G.Cong z.1 P0 z.1 Q0 := by
  -- the middle point and one end give the other end, in every axial plane
  have ends : ∀ {P1 Q1 : P}, P1 ≠ Q1 → G.Axial A M P1 Q1 → ∀ {u v w : {X : P // G.FSurf A M X}} {N : P},
      IsAxis G A M v.1 N → G.TS v.1 N u.1 w.1 → G.Cong u.1 P1 u.1 Q1 → G.Cong v.1 P1 v.1 Q1 →
      G.Cong w.1 P1 w.1 Q1 := by
    rintro P1 Q1 h1 a1 u v w N i ⟨nu, -, T, cT, bT⟩ hu hv
    have hT := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT (isAxis_ne hAM i) hv (isAxis_in ax hup hn h1 a1 hv i)
    exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl bT) (fun e => nu (by rw [e]; exact cT)) hu hT
  have mid : ∀ {u v w : {X : P // G.FSurf A M X}} {N : P}, u ≠ w → IsAxis G A M v.1 N →
      G.TS v.1 N u.1 w.1 → G.Cong u.1 P0 u.1 Q0 → G.Cong w.1 P0 w.1 Q0 → G.Cong v.1 P0 v.1 Q0 := by
    intro u v w N huw i t hu hw
    obtain ⟨P1, Q1, h1, hv1, hN1, hu1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn v.1 N u.1
    have a1 := axial_of hv1 hN1 i
    exact LFrame.F_plane_eq ax hup hn u.2 w.2 (fun e => huw (Subtype.ext e)) h1 hPQ hu1
      (ends h1 a1 i t hu1 hv1) hu hw a1 a v.1 hv1
  rcases c with (e | e | ⟨N, i, t⟩) | (e | e | ⟨N, i, t⟩) | (e | e | ⟨N, i, t⟩)
  · exact absurd e.symm hxy
  · rw [← e]; exact hy
  · exact ends hPQ a i t hx hy
  · rw [e]; exact hy
  · rw [e]; exact hx
  · exact mid hxy.symm i t hy hx
  · rw [← e]; exact hx
  · exact absurd e hxy
  · exact ends hPQ a i (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t) hy hx

end OnF

/-! ### §37: the constructions of the plane, on F -/

section RcF

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {A M : P} {S : Set P}
include ax hup hn

/-- §34 in space: through a constructed point the parallel to am. -/
theorem rc3_par (a : RC3 G S A) (m : RC3 G S M) {Y : P} (y : RC3 G S Y) (n : ¬ G.Col A M Y) :
    ∃ N, RC3 G S N ∧ G.BolyaiPar Y N A M := by
  obtain ⟨P0, Q0, hPQ, hA, hM, hY⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M Y
  obtain ⟨N, r, h⟩ := LFrame.bolyai_34_abs ax hup hn hPQ (a := ⟨A, hA⟩) (n := ⟨M, hM⟩)
    (d := ⟨Y, hY⟩) n
  refine ⟨N.1, rc3_of_rc hPQ a m y n hA hM hY (rc_trans (fun Z hZ => ?_) r), par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
  rcases hZ with k | k | k
  · rw [k]; exact .given a
  · rw [k]; exact .given m
  · rw [k]; exact .given y

/-- The axis of a constructed point of F is constructed. -/
theorem rc3_axis (a : RC3 G S A) (m : RC3 G S M) {X : P} (x : RC3 G S X) (h : G.FSurf A M X) :
    ∃ N, RC3 G S N ∧ IsAxis G A M X N := by
  rcases h with e | ⟨K, c⟩
  · exact ⟨M, m, Or.inl ⟨e, rfl⟩⟩
  · obtain ⟨N, r, p⟩ := rc3_par ax hup hn a m x c.1.1
    have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn c.1 p
    exact ⟨N, r, Or.inr (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
      (corr_out ax (corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c) o))⟩

/-- **§37, first part, in space**: the point of F on a constructed line that is an axis of F. -/
theorem rc3_axis_pt (a : RC3 G S A) (m : RC3 G S M) {X N Y Z : P} (i : IsAxis G A M X N)
    (y : RC3 G S Y) (hYZ : Y ≠ Z) (cX : G.Col Y Z X) (cN : G.Col Y Z N) : RC3 G S X := by
  rcases i with ⟨e, -⟩ | c
  · rw [e]; exact a
  have cY : G.Col X N Y := c3 ax hYZ cX cN (cll ax _ _)
  obtain ⟨S', p, cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1 cY
  obtain ⟨N', n', p'⟩ := rc3_par ax hup hn a m y p.1
  have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn p p'
  obtain ⟨P0, Q0, hPQ, hA, hM, hY⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M Y
  have hN' := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hY p'
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨M, hM⟩ ⟨Y, hY⟩ from p.1)
  obtain ⟨F, W, f, -, cF, -, k⟩ := corr37 axT h9 (S := InPl G S P0 Q0) (A := ⟨Y, hY⟩) (M := ⟨N', hN'⟩)
    (B := ⟨A, hA⟩) (N := ⟨M, hM⟩) (par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (LFrame.par_swap ax hup hn p')) (.given y) (.given a)
    (.given n') (.given m)
  have k' : G.Corr F.1 W.1 A M := corr_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn
    ⟨par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ k.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 k.2⟩
  have cF' : G.Col Y N' F.1 := cF
  have cXF : G.Col X N F.1 := by
    have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    have c2 : G.Col Y S' F.1 := c3 ax o.2.1.symm (cll ax _ _) (by cp ax c1) cF'
    have c4 : G.Col X N Y := cY
    have hYS : Y ≠ S' := o.1.symm
    have x1 : G.Col Y S' X := c3 ax c.1.2.1.symm c4 cS (cll ax _ _)
    have x2 : G.Col Y S' N := c3 ax c.1.2.1.symm c4 cS (crr ax _ _)
    exact c3 ax hYS x1 x2 c2
  rw [corr_unique3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c k' cXF]
  exact rc3_of_rc hPQ a m y p.1 hA hM hY f

/-- The plane perpendicular to a constructed line oe at a constructed point h of it. -/
theorem rc3_normal_plane (nc : ∀ P0 Q0 : P, P0 ≠ Q0 → ∃ E, RC3 G S E ∧ ¬ G.Cong E P0 E Q0)
    {O E H : P} (o : RC3 G S O) (e : RC3 G S E) (hOE : O ≠ E) (h : RC3 G S H) :
    ∃ V P1 Q1 X1 X2, G.Col O E V ∧ V ≠ H ∧ P1 ≠ Q1 ∧ RC3 G S X1 ∧ RC3 G S X2 ∧
      ¬ G.Col H X1 X2 ∧ G.Cong H P1 H Q1 ∧ G.Cong X1 P1 X1 Q1 ∧ G.Cong X2 P1 X2 Q1 ∧
      ∀ T, G.Cong T P1 T Q1 ↔ G.Per V H T := by
  obtain ⟨V, v, cV, hV⟩ : ∃ V, RC3 G S V ∧ G.Col O E V ∧ V ≠ H := by
    by_cases k : O = H
    · exact ⟨E, e, crr ax _ _, fun k' => hOE (k.trans k'.symm)⟩
    · exact ⟨O, o, cll ax _ _, k⟩
  -- two directions
  obtain ⟨X0, hX0⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hV
  obtain ⟨R0, T0, hRT, hR1, hR2, -⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn V H X0
  obtain ⟨E1, e1, nE1⟩ := nc R0 T0 hRT
  have n1 : ¬ G.Col H V E1 := fun k => nE1 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hV.symm hR2 hR1)
  obtain ⟨R1, T1, hRT1, hH1, hV1, hE1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn H V E1
  obtain ⟨E2, e2, nE2⟩ := nc R1 T1 hRT1
  have n2 : ¬ G.Col H V E2 := fun k => nE2 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hV.symm hH1 hV1)
  obtain ⟨R2, T2, hRT2, hH2, hV2, hE2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn H V E2
  obtain ⟨X1, x1, hX1, nX1, p1⟩ := rc3_perp ax hup hRT1 h v e1 n1 hH1 hV1 hE1
  obtain ⟨X2, x2, hX2, nX2, p2⟩ := rc3_perp ax hup hRT2 h v e2 n2 hH2 hV2 hE2
  have n12 : ¬ G.Col H X1 X2 := fun k => nE2 (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRT2 hH2 hV2 hX2 hH1 hV1
    (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (ncne ax nX1).2.1 hH1 hX1) nX2 hE2)
  obtain ⟨P1, Q1, hPQ1, g0, g1, g2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn H X1 X2
  have all := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 g0 g1 g2 (fun k => n12 (by cp ax k)) hV p1 p2
  exact ⟨V, P1, Q1, X1, X2, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2, fun T =>
    ⟨all T, fun q => normal_mem ax hup n12 g0 g1 g2 hV all q⟩⟩

/-- An L-line of F from a point with a given axis through a second point. -/
theorem frame_of (hAM : A ≠ M) {X N Y : P} (i : IsAxis G A M X N) (hY : G.FSurf A M Y)
    (hXY : X ≠ Y) : ∃ L : G.LFrame, L.A = X ∧ L.M = N ∧ L.E = Y := by
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X N Y
  obtain ⟨K, iK⟩ := isAxis_exists hY
  exact ⟨⟨X, N, P0, Q0, Y, hPQ, isAxis_ne hAM i, h1, h2,
    ⟨Or.inr ⟨K, isAxis_corr ax hup hn iK i hXY.symm⟩, h3⟩, hXY.symm⟩, rfl, rfl, rfl⟩

/-- **A circle of F lies in a plane perpendicular to the axis of its centre** (§18): for o, c, d, x on
F with ox ≡ cd the foot h of x on the axis on of o is constructed from o, c, d alone. -/
theorem disc_foot (hAM : A ≠ M) {O N C K D X : P} (iO : IsAxis G A M O N) (iC : IsAxis G A M C K)
    (hD : G.FSurf A M D) (hX : G.FSurf A M X) (hCD : C ≠ D) (e : G.Cong O X C D) (o : RC3 G S O)
    (n : RC3 G S N) (rc : RC3 G S C) (k : RC3 G S K) (d : RC3 G S D) :
    ∃ H, RC3 G S H ∧ G.Col O N H ∧ ∀ W, G.Col O N W → G.Per W H X := by
  have hOX : O ≠ X := fun k => hCD (by rw [k] at e; exact ax.h3 _ _ _ (by cg ax e))
  have hON := isAxis_ne hAM iO
  obtain ⟨L1, e1, e2, e3⟩ := frame_of ax hup hn hAM iC hD hCD
  obtain ⟨L2, f1, f2, f3⟩ := frame_of ax hup hn hAM iO hX hOX
  obtain ⟨φ, iso, hA, ray, -, hE⟩ := L1.frame_transport ax hup hn L2
    (by rw [e1, e3, f1, f3]; exact cong_symm ax.h1 ax.h2 e)
  rw [e1, f1] at hA; rw [f1, e2, f2] at ray; rw [e3, f3] at hE
  obtain ⟨KD, iD⟩ := isAxis_exists hD
  have nD : ¬ G.Col C K D := (isAxis_corr ax hup hn iD iC hCD.symm).1.1
  obtain ⟨H1, c1, p1⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nD
  have h1 := rc3_foot ax hup hn rc k d nD c1 p1
  have isoPer : ∀ {U V W}, G.Per U V W → G.Per (φ U) (φ V) (φ W) := fun ⟨W', m, q⟩ =>
    ⟨φ W', ⟨LFrame.iso_bet ax iso m.1, LFrame.iso_cong ax iso m.2⟩, LFrame.iso_cong ax iso q⟩
  have cR : G.Col O N (φ K) := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 ray; cp ax this
  have cH : G.Col O (φ K) (φ H1) := by have := LFrame.iso_col ax iso c1; rwa [hA] at this
  have cH' : G.Col O N (φ H1) := c3 ax ray.1.symm (cll ax _ _) (by cp ax cR) cH
  have q1 : G.Per O (φ H1) X := by
    have := isoPer (p1 C (cll ax _ _)); rwa [hA, hE] at this
  have q2 : G.Per (φ K) (φ H1) X := by
    have := isoPer (p1 K (crr ax _ _)); rwa [hE] at this
  have eH : G.Cong O (φ H1) C H1 := by
    have := iso.1 C H1; rw [hA] at this; cg ax this
  refine ⟨φ H1, .lc o n o rc h1 hON cH' eH, cH', fun W cW => ?_⟩
  by_cases z : O = φ H1
  · have hz : φ K ≠ φ H1 := fun k => ray.1 (k.trans z.symm)
    exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2 hz (c3 ax hON cH' cR cW)
  · exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1 z (c3 ax hON cH' (cll ax _ _) cW)

/-- A plane perpendicular to one axis of F at h contains no other axis of F. -/
theorem no_axis_in (hAM : A ≠ M) {O N X K V H P1 Q1 : P} (iO : IsAxis G A M O N)
    (iX : IsAxis G A M X K) (hOX : O ≠ X) (cV : G.Col O N V) (cH : G.Col O N H) (hV : V ≠ H)
    (pl : ∀ T, G.Cong T P1 T Q1 ↔ G.Per V H T) (hX : G.Cong X P1 X Q1)
    (hK : G.Cong K P1 K Q1) : False := by
  have c := isAxis_corr ax hup hn iX iO hOX.symm
  have hON := isAxis_ne hAM iO
  obtain ⟨P2, Q2, hPQ2, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O N X
  have hK2 := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 h2 h3 c.1
  have hH : G.Cong H P1 H Q1 := (pl H).2 (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 _ _)
  have nV : ¬ G.Cong V P1 V Q1 := fun k => hV (by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ((pl V).1 k) (cll ax _ _) with e | e <;> exact e)
  have k := plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup (P0 := P1) (Q0 := Q1) hPQ2 hX hK hH h3 hK2
    (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cH hON h1 h2) (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cV hON h1 h2) nV
  exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ2 h1 h2 h3 c.1 k cH

/-- In S no plane is perpendicular to two axes of F. -/
theorem no_common_perp (hS : G.SPar) (hAM : A ≠ M) {O N O' N' V H V' H' : P}
    (iO : IsAxis G A M O N) (iO' : IsAxis G A M O' N') (hOO : O ≠ O') (cV : G.Col O N V)
    (cH : G.Col O N H) (hV : V ≠ H) (cV' : G.Col O' N' V') (cH' : G.Col O' N' H') (hV' : V' ≠ H')
    (p : G.Per V H H') (p' : G.Per V' H' H) : False := by
  have hON := isAxis_ne hAM iO
  have hON' := isAxis_ne hAM iO'
  have c := isAxis_corr ax hup hn iO iO' hOO
  obtain ⟨S1, q1, k1⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c.1 cH
  obtain ⟨S2, q2, k2⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (LFrame.par_swap ax hup hn q1) cH'
  have r1 : G.Per S1 H H' := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hV (c3 ax hON cH cV k1)
  have r2 : G.Per S2 H' H := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p' hV' (c3 ax hON' cH' cV' k2)
  have hHH : H' ≠ H := fun e => q2.1 (by rw [e]; exact cll ax _ _)
  obtain ⟨X, Y, Z, pr, hXY, hZY, l⟩ := LFrame.par_acute ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r1) q2
  exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r2) pr hHH.symm q2.2.1 hXY hZY l

/-- In Σ all of F lies in the plane perpendicular to am at a (§16). -/
theorem sigma_F (hS : ¬ G.SPar) {X : P} (h : G.FSurf A M X) : G.Per M A X := by
  rcases h with e | ⟨K, c⟩
  · rw [e]; exact per_trivial ax.h1 ax.h2 ax.h3 ax.h4 _ _
  obtain ⟨P0, Q0, hPQ, hA, hM, hX⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn A M X
  have hK := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hA hM hX c.1
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨A, hA⟩ ⟨M, hM⟩ ⟨X, hX⟩ from c.1.1)
  have h : (G.planeG P0 Q0).Corr ⟨X, hX⟩ ⟨K, hK⟩ ⟨A, hA⟩ ⟨M, hM⟩ :=
    ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 c.2⟩
  rcases sum_le_2R axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 h.1 with k | k
  · exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_of_T (bolyai_16_sigma axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 axT.h11 ⟨_, _, _, _, h.1, k⟩ h).1)
  · exact absurd (LFrame.S_of_plane ax hup hPQ ⟨_, _, _, _, h.1, k⟩) hS

/-- The constructions on F, step by step: each point constructed on F from constructed points is
constructed in space. -/
theorem rc3_of_rcF (hAM : A ≠ M) (a : RC3 G S A) (m : RC3 G S M)
    (nc : ∀ P0 Q0 : P, P0 ≠ Q0 → ∃ E, RC3 G S E ∧ ¬ G.Cong E P0 E Q0)
    {S' : Set {X : P // G.FSurf A M X}} (hS' : ∀ y ∈ S', RC3 G S y.1)
    {x : {X : P // G.FSurf A M X}} (r : RC (geomF G A M) S' x) : RC3 G S x.1 := by
  -- the axial plane of two constructed points of F
  have lineP : ∀ {u v : {X : P // G.FSurf A M X}}, RC3 G S u.1 → RC3 G S v.1 → u ≠ v →
      ∃ P0 Q0 N, P0 ≠ Q0 ∧ G.Axial A M P0 Q0 ∧ RC3 G S N ∧ ¬ G.Col u.1 N v.1 ∧
        G.Cong u.1 P0 u.1 Q0 ∧ G.Cong N P0 N Q0 ∧ G.Cong v.1 P0 v.1 Q0 := by
    intro u v ru rv huv
    obtain ⟨N, n, i⟩ := rc3_axis ax hup hn a m ru u.2
    obtain ⟨K, k⟩ := isAxis_exists v.2
    obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn u.1 N v.1
    exact ⟨P0, Q0, N, hPQ, axial_of h1 h2 i, n,
      (isAxis_corr ax hup hn k i (fun e => huv (Subtype.ext e.symm))).1.1, h1, h2, h3⟩
  -- the plane of a circle of F
  have discP : ∀ {o c d y : {X : P // G.FSurf A M X}}, RC3 G S o.1 → RC3 G S c.1 → RC3 G S d.1 →
      c ≠ d → G.Cong o.1 y.1 c.1 d.1 → ∃ N H V P1 Q1 X1 X2, IsAxis G A M o.1 N ∧ RC3 G S H ∧
        G.Col o.1 N H ∧ G.Col o.1 N V ∧ V ≠ H ∧ P1 ≠ Q1 ∧ RC3 G S X1 ∧ RC3 G S X2 ∧
        ¬ G.Col H X1 X2 ∧ G.Cong H P1 H Q1 ∧ G.Cong X1 P1 X1 Q1 ∧ G.Cong X2 P1 X2 Q1 ∧
        G.Cong y.1 P1 y.1 Q1 ∧ ∀ T, G.Cong T P1 T Q1 ↔ G.Per V H T := by
    intro o c d y ro rc rd hcd e
    obtain ⟨N, n, iN⟩ := rc3_axis ax hup hn a m ro o.2
    obtain ⟨K, k, iK⟩ := rc3_axis ax hup hn a m rc c.2
    obtain ⟨H, h, cH, pH⟩ := disc_foot ax hup hn hAM iN iK d.2 y.2
      (fun e => hcd (Subtype.ext e)) e ro n rc k rd
    obtain ⟨V, P1, Q1, X1, X2, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2, pl⟩ :=
      rc3_normal_plane ax hup hn nc ro n (isAxis_ne hAM iN) h
    exact ⟨N, H, V, P1, Q1, X1, X2, iN, h, cH, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2,
      (pl y.1).2 (pH V cV), pl⟩
  induction r with
  | given h => exact hS' _ h
  | @ll A1 B1 C1 D1 X _ _ _ _ h1 h2 h3 h4 h5 a1 b1 c1 d1 =>
    obtain ⟨P0, Q0, N, hPQ, aP, n, nn, u1, u2, u3⟩ := lineP a1 b1 h1
    obtain ⟨P1, Q1, N', hPQ1, aP', n', nn', v1, v2, v3⟩ := lineP c1 d1 h2
    have x0 := plane_of_colF ax hup hn hAM hPQ aP h1 h4 u1 u3
    have x1 := plane_of_colF ax hup hn hAM hPQ1 aP' h2 h5 v1 v3
    obtain ⟨K, iK⟩ := isAxis_exists X.2
    have k0 := isAxis_in ax hup hn hPQ aP x0 iK
    have k1 := isAxis_in ax hup hn hPQ1 aP' x1 iK
    have diff : ∃ Z, G.Cong Z P0 Z Q0 ∧ ¬ G.Cong Z P1 Z Q1 := by
      by_contra h
      have h' : ∀ Z, G.Cong Z P0 Z Q0 → G.Cong Z P1 Z Q1 := fun Z hZ => by
        by_contra k; exact h ⟨Z, hZ, k⟩
      have back : ∀ Z, G.Cong Z P1 Z Q1 → G.Cong Z P0 Z Q0 := fun Z hZ =>
        plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ1 (h' _ u1) (h' _ u2) (h' _ u3) u1 u2 u3 nn hZ
      exact h3 ⟨colF_of_plane ax hup hn hAM hPQ aP A1 B1 C1 u1 u3 (back _ v1),
        colF_of_plane ax hup hn hAM hPQ aP A1 B1 D1 u1 u3 (back _ v3)⟩
    obtain ⟨Y, Z, y, -, hYZ, on⟩ := bolyai_36_planes ax hup hn hPQ hPQ1 a1 n b1 nn u1 u2 u3
      c1 n' d1 nn' v1 v2 v3 x0 x1 diff
    exact rc3_axis_pt ax hup hn a m iK y hYZ ((on _).2 ⟨x0, x1⟩) ((on _).2 ⟨k0, k1⟩)
  | @lc A1 B1 O C D X _ _ _ _ _ h1 h2 h3 a1 b1 o rc d =>
    have h3' : G.Cong O.1 X.1 C.1 D.1 := h3
    by_cases hCD : C = D
    · rw [hCD] at h3'
      rw [← ax.h3 _ _ _ h3']; exact o
    obtain ⟨P0, Q0, N, hPQ, aP, n, nn, u1, u2, u3⟩ := lineP a1 b1 h1
    obtain ⟨NO, H, V, P1, Q1, X1, X2, iO, h, cH, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2, gX, pl⟩ :=
      discP o rc d hCD h3'
    have x0 := plane_of_colF ax hup hn hAM hPQ aP h1 h2 u1 u3
    obtain ⟨K, iK⟩ := isAxis_exists X.2
    have k0 := isAxis_in ax hup hn hPQ aP x0 iK
    have hOX : O.1 ≠ X.1 := fun k => hCD (Subtype.ext (by
      rw [k] at h3'; exact ax.h3 _ _ _ (by cg ax h3')))
    obtain ⟨Y, Z, y, z, hYZ, on⟩ := bolyai_36_planes ax hup hn hPQ hPQ1 a1 n b1 nn u1 u2 u3
      h x1 x2 n12 g0 g1 g2 x0 gX ⟨K, k0, fun k => no_axis_in ax hup hn hAM iO iK hOX cV cH hV pl gX k⟩
    exact .lc y z o rc d hYZ ((on _).2 ⟨x0, gX⟩) h3'
  | @cc O C D O' C' D' X _ _ _ _ _ _ h1 h2 h3 o rc d o' c' d' =>
    have h2' : G.Cong O.1 X.1 C.1 D.1 := h2
    have h3' : G.Cong O'.1 X.1 C'.1 D'.1 := h3
    by_cases hCD : C = D
    · rw [hCD] at h2'
      rw [← ax.h3 _ _ _ h2']; exact o
    by_cases hCD' : C' = D'
    · rw [hCD'] at h3'
      rw [← ax.h3 _ _ _ h3']; exact o'
    by_cases hS : G.SPar
    · obtain ⟨N, H, V, P1, Q1, X1, X2, iO, h, cH, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2, gX, pl⟩ :=
        discP o rc d hCD h2'
      obtain ⟨N', H', V', R1, T1, Y1, Y2, iO', h', cH', cV', hV', hRT, y1, y2, m12, f0, f1, f2, fX,
        pl'⟩ := discP o' c' d' hCD' h3'
      have diff : ∃ Z, G.Cong Z P1 Z Q1 ∧ ¬ G.Cong Z R1 Z T1 := by
        by_contra k
        have k' : ∀ Z, G.Cong Z P1 Z Q1 → G.Cong Z R1 Z T1 := fun Z hZ => by
          by_contra k0; exact k ⟨Z, hZ, k0⟩
        have back := plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRT (k' _ g0) (k' _ g1) (k' _ g2) g0 g1 g2 n12 f0
        exact no_common_perp ax hup hn hS hAM iO iO' (fun e => h1 (Subtype.ext e)) cV cH hV cV' cH' hV'
          ((pl _).1 back) ((pl' _).1 (k' _ g0))
      obtain ⟨Y, Z, y, z, hYZ, on⟩ := bolyai_36_planes ax hup hn hPQ1 hRT h x1 x2 n12 g0 g1 g2
        h' y1 y2 m12 f0 f1 f2 gX fX diff
      exact .lc y z o rc d hYZ ((on _).2 ⟨gX, fX⟩) h2'
    · obtain ⟨V, P1, Q1, X1, X2, cV, hV, hPQ1, x1, x2, n12, g0, g1, g2, pl⟩ :=
        rc3_normal_plane ax hup hn nc a m hAM a
      have inP : ∀ y : {X : P // G.FSurf A M X}, G.Cong y.1 P1 y.1 Q1 := fun y => (pl _).2
        (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (sigma_F ax hup hn hS y.2) hAM.symm cV)
      exact .cc hPQ1 a x1 x2 n12 g0 g1 g2 o rc d o' c' d' (inP O) (inP O') (inP X)
        (fun e => h1 (Subtype.ext e)) h2' h3'

/-- **Bolyai, Appendix §37**: "omnes constructiones geometricas, quae in Σ in plano fiunt, hoc modo in
F absque XI. Axiomate perfici posse".  Every point that ruler and compass construct on F (`geomF`:
L-lines as lines, chords as distances) from points of S is constructed in space with ordinary ruler
and compass, from a, m, the points of S, and two auxiliary points r, s such that a, m, r, s are not in
one plane (Bolyai's "extra nbm").  It is not assumed whether space is Σ or S. -/
theorem bolyai_37 {R T : P} (nR : ¬ G.Col A M R)
    (nT : ∀ P0 Q0 : P, P0 ≠ Q0 → G.Cong A P0 A Q0 → G.Cong M P0 M Q0 → G.Cong R P0 R Q0 →
      ¬ G.Cong T P0 T Q0) {S' : Set {X : P // G.FSurf A M X}} {x : {X : P // G.FSurf A M X}}
    (r : RC (geomF G A M) S' x) : RC3 G ({A, M, R, T} ∪ Subtype.val '' S') x.1 := by
  refine rc3_of_rcF ax hup hn (ncne ax nR).1 (.given (by simp)) (.given (by simp)) (fun P0 Q0 h => ?_)
    (fun y hy => .given (Or.inr ⟨y, hy, rfl⟩)) r
  by_contra k
  have k' : ∀ E, E ∈ ({A, M, R, T} : Set P) → G.Cong E P0 E Q0 := fun E hE => by
    by_contra k0; exact k ⟨E, .given (Or.inl hE), k0⟩
  exact nT P0 Q0 h (k' A (by simp)) (k' M (by simp)) (k' R (by simp)) (k' T (by simp))

end RcF

/-! ### §38: a distance with X = 2 -/

section Two38

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {S : Set P}
include ax h9

include t in
/-- The angle ⅓R in a right triangle, from two points (in S). -/
theorem rc_third (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) :
    ∃ Y F X, RC G S Y ∧ RC G S F ∧ RC G S X ∧ ¬ G.Col Y F X ∧ G.Per Y F X ∧
      Real.sin (Real.pi / 2 * ang ax Φ X Y F) = 1 / 2 := by
  obtain ⟨W, M1, -, w, m1, -, nW, pW, ⟨n1, p1, a1⟩, -, -, -⟩ := rc_angles ax h9 Φ hS o e hOE
  obtain ⟨X, Y, x, y, hXY, ev⟩ := rc_par_len ax h9 Φ t hS h10 e o m1 n1 p1
  rw [a1] at ev
  have cv : Real.cosh (l X Y / i) ^ 2 = 2 := by
    have q := Real.sin_sq_add_cos_sq (Real.pi / 2 * (1 / 2))
    rw [← Real.sin_pi_div_two_sub,
      show Real.pi / 2 - Real.pi / 2 * (1 / 2) = Real.pi / 2 * (1 / 2) by ring] at q
    have q2 : Real.sin (Real.pi / 2 * (1 / 2)) ^ 2 = 1 / 2 := by linarith [q]
    have q3 : Real.cosh (l X Y / i) ^ 2 * Real.sin (Real.pi / 2 * (1 / 2)) ^ 2 = 1 := by
      rw [← mul_pow, ev, one_pow]
    rw [q2] at q3; linarith [q3]
  -- the right triangle with legs v
  have hOW := (ncne ax nW).2.1
  obtain ⟨K, k, oK, eK⟩ := rc_ray ax o e x y hOE hXY
  obtain ⟨Z, z, oZ, eZ⟩ := rc_ray ax o w x y hOW hXY
  have cK := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK
  have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ
  have nK1 : ¬ G.Col O K W := fun k => nW (c3 ax oK.1.symm (cll ax _ _) cK k)
  have nK : ¬ G.Col K O Z := fun k => nK1 (by
    have k' := c3 ax oZ.1.symm (by cp ax k : G.Col O Z K) (cll ax _ _) cZ
    cp ax k')
  have pK1 : G.Per K O W := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW hOE.symm (by cp ax cK)
  have pK : G.Per K O Z := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK1) hOW.symm (by cp ax cZ))
  have py := t.pyth nK pK
  have l1 : l Z O / i = l X Y / i := t.cong (by cg ax eZ)
  have l2 : l K O / i = l X Y / i := t.cong (by cg ax eK)
  simp only [l1, l2] at py
  -- the parallel at the distance w
  have hKZ := (ncne ax nK).2.1
  obtain ⟨A, a, nA, pA⟩ := rc_perp ax h9 z k hKZ.symm
  obtain ⟨M, m, par, acM, eM⟩ := core34 ax h9 Φ t hS a z k (N := A) (fun k => nA (by cp ax k))
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (ncne ax nA).2.1 (cll ax _ _)
  obtain ⟨nM, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 par
  have s6 : Real.sin (Real.pi / 2 * ang ax Φ M K Z) = 1 / 2 := by
    rw [py, ← pow_two, cv] at eM; linarith [eM]
  -- the right triangle with the hypotenuse v and that angle
  have hKM := (ncne ax nM).2.2
  obtain ⟨B, b, oB, eB⟩ := rc_ray ax k m x y hKM hXY
  have ac := acute_of_ang ax Φ h9 (A := M) (B := K) (C := Z) (fun k => nM (by cp ax k)) acM
  obtain ⟨F, oF, cF, pF, nB⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (fun k => nM (by cp ax k)) ac oB
  have f := rc_foot ax h9 k z hKZ b cF pF
  have nF : ¬ G.Col K F B := fun k => nB (c3 ax oF.1.symm (cll ax _ _) (by cp ax cF) k)
  have pF' := pF K (cll ax _ _)
  have aF := ang_out ax Φ (X := M) (Y := K) (Z := Z) (X' := B) (Z' := F) (fun k => nM (by cp ax k)) oB oF
  exact ⟨K, F, B, k, f, b, nF, pF', by rw [← aF]; exact s6⟩

include t in
/-- **§38, the computation**: in S let nbq = θ < R, ho ⊥ bq and ho ∥ bn (§35), and jw ≏ bn on the
line ho (§37).  Then e^(jh/i) · sin θ = 1, that is X = 1 : sin θ for x = jh. -/
theorem core38 (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {B N Q : P} (n : ¬ G.Col B Q N) (ac : G.Acute N B Q) :
    ∃ H O J W, RC G {B, N, Q} H ∧ RC G {B, N, Q} O ∧ RC G {B, N, Q} J ∧ RC G {B, N, Q} W ∧
      G.Out B H Q ∧ G.Per B H O ∧ O ≠ H ∧ G.BolyaiPar H O B N ∧ G.Col H O J ∧ J ≠ H ∧
      G.Corr B N J W ∧ G.Out J H W ∧ Real.exp (l J H / i) * Real.sin (Real.pi / 2 * ang ax Φ N B Q) = 1 := by
  obtain ⟨H, O, h, o, oH, pH, hOH, par, eH⟩ := plane35 ax h9 Φ t hS h10 n ac
  have b : RC G {B, N, Q} B := .given (by simp)
  have nn : RC G {B, N, Q} N := .given (by simp)
  obtain ⟨J, W, j, w, cJ, cW, c⟩ := corr37 ax h9 (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 par) h b o nn
  refine ⟨H, O, J, W, h, o, j, w, oH, pH, hOH, par, cJ, ?_⟩
  have hHB := oH.1
  have hWJ := c.1.2.2
  -- the angles at b and j
  obtain ⟨nBN, os⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c.1
  have nBW : ¬ G.Col J B W := by obtain ⟨_, -, u⟩ := os; exact u.1
  have hWJ : W ≠ J := (ncne ax nBW).2.1.symm
  have s := par_sum_lt ax h9 Φ hS c.1
  have eA := Φ.ameas_conga ax (fun k => nBN (by cp ax k)) c.2
  have lt1 : ang ax Φ B J W < 1 := by simp only [ang] at *; linarith [s, eA]
  have cHW : G.Col J W H := c3 ax hOH.symm cJ cW (cll ax _ _)
  have pW : ∀ U, G.Col H O U → G.Per U H B := fun U k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pH) hOH (by cp ax k)
  have hJH : J ≠ H := fun k => by
    have r := ang_right ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pW W cW)) hHB.symm (by rw [← k]; exact hWJ)
    rw [k] at lt1; linarith [r, lt1]
  have oHW : G.Out J H W := by
    obtain ⟨F, oF, pF⟩ := acute_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (A := B) (C := J) (E := W) (fun k => nBW (by cp ax k))
      (acute_of_ang ax Φ h9 nBW lt1)
    have cF : G.Col J W F := by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oF; cp ax this
    have e : F = H := by
      have q1 : G.Per J F B := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pF
      have q2 : G.Per J H B := pW J cJ
      have c5 : G.Col J F H := c3 ax hWJ.symm (cll ax _ _) cF cHW
      have q3 : G.Per H F B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1 oF.1.symm (by cp ax c5)
      have q4 : G.Per F H B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q2 hJH (by cp ax c5)
      exact per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q3) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q4)
    rw [← e]; exact oF
  refine ⟨hJH, c, oHW, ?_⟩
  -- h is inside the angle jbn, so jbn = jbh + hbn
  have nJHB : ¬ G.Col J H B := fun k => nBW (by
    have c5 : G.Col J H W := by cp ax cHW
    exact c3 ax hJH (cll ax _ _) k c5)
  obtain ⟨⟨-, -, -, X, bX, hX⟩, -⟩ := par_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 c.1 oHW
  have nN : ¬ G.Col B J N := fun k => nBN (by cp ax k)
  have oX : G.Out B X H := hX.resolve_left (fun e => nN (by rw [e] at bX; cb ax bX))
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have nHN : ¬ G.Col B H N := fun k => n (by
    have c5 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
    exact c3 ax hHB.symm (cll ax _ _) (by cp ax c5) k)
  have hXJ : X ≠ J := fun k => nJHB (by rw [k] at cX; cp ax cX)
  have hXN : X ≠ N := fun k => nHN (by rw [k] at cX; cp ax cX)
  have sp := ang_split ax h9 Φ (A := B) (B := J) (C := N) (D := X) nN bX hXJ hXN
  have nX1 : ¬ G.Col B J X := fun k => nJHB (by
    have := c3 ax oX.1.symm (cll ax _ _) cX (by cp ax k); cp ax this)
  have nX2 : ¬ G.Col B X N := fun k => nHN (c3 ax oX.1.symm (cll ax _ _) cX k)
  have hJB := (ncne ax nBW).1
  have hNB := (ncne ax nBN).2.2
  have a1 := ang_out ax Φ (X := J) (Y := B) (Z := X) (X' := J) (Z' := H) nX1
    (orefl ax hJB) (out_symm oX)
  have a2 := ang_out ax Φ (X := X) (Y := B) (Z := N) (X' := H) (Z' := N) nX2
    (out_symm oX) (orefl ax hNB.symm)
  have a3 := ang_out ax Φ (X := N) (Y := B) (Z := Q) (X' := N) (Z' := H) (fun k => n (by cp ax k))
    (orefl ax hNB.symm) oH
  have a4 := ang_comm ax Φ (X := H) (Y := B) (Z := N) nHN
  have a5 := ang_out ax Φ (X := B) (Y := J) (Z := W) (X' := B) (Z' := H) nBW (orefl ax hJB.symm) oHW
  -- the right triangle jhb, from j and from b
  have p1 : G.Per J H B := pW J cJ
  have p2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1
  have nBHJ : ¬ G.Col B H J := fun k => nJHB (by cp ax k)
  have s1 := trig_sin ax h9 Φ t hS nJHB p1
  have s2 := trig_sin ax h9 Φ t hS nBHJ p2
  have k2 := trig_cos ax h9 Φ t hS nBHJ p2
  have l3 : l J B / i = l B J / i := t.cong (ax.h1 _ _)
  have rr := right_range ax h9 Φ hS nBHJ p2
  have pi0 := Real.pi_pos
  have x0 := LFrame.sinh_pos_of_pos (t.pos hHB.symm)
  have cx := Real.cosh_pos (l B H / i)
  simp only [l3] at s1 s2 k2
  set β := Real.pi / 2 * ang ax Φ J B H with hβ
  set θ := Real.pi / 2 * ang ax Φ N B Q with hθ
  have eS : Real.pi / 2 * ang ax Φ B J H = β + θ := by
    rw [hβ, hθ, ← mul_add]; congr 1
    simp only [ang] at *; linarith [eA, sp, a1, a2, a3, a4, a5]
  rw [eS, Real.sin_add] at s1
  -- cos θ = sinh x · sin θ
  have rθ : 0 < ang ax Φ N B Q ∧ ang ax Φ N B Q < 1 := by
    have g1 := Φ.ameas_pos ax h9 (fun k => n (by cp ax k) : ¬ G.Col B N Q)
    simp only [ang] at *
    exact ⟨g1, by linarith [s, eA, lt1, sp, a1, a2, a3, a4, rr.1]⟩
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by
    have := mul_pos (half_pos pi0) rθ.1; linarith [this, pi0], by
    have := mul_lt_mul_of_pos_left rθ.2 (half_pos pi0); linarith [this]⟩
  have sq := Real.sin_sq_add_cos_sq θ
  have ch := Real.cosh_sq (l B H / i)
  have sθ : 0 < Real.sin θ := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos cx.le (not_lt.1 k)
    linarith [this, eH]
  have cθ : Real.cos θ = Real.sinh (l B H / i) * Real.sin θ := by
    have q : Real.cos θ ^ 2 = (Real.sinh (l B H / i) * Real.sin θ) ^ 2 := by
      have e2 : (Real.cosh (l B H / i) * Real.sin θ) ^ 2 = 1 := by rw [eH, one_pow]
      rw [mul_pow, ch] at e2
      rw [mul_pow]; linarith [e2, sq]
    exact (pow_left_inj₀ c0.le (mul_pos x0 sθ).le two_ne_zero).1 q
  rw [cθ] at s1
  have fin : Real.sinh (l B H / i) *
      (Real.exp (l J H / i) * Real.sin θ) = Real.sinh (l B H / i) * 1 := by
    rw [← Real.sinh_add_cosh, mul_one]
    calc _ = Real.sinh (l J H / i) * (Real.sinh (l B H / i) * Real.sin θ) +
          Real.cosh (l J H / i) * Real.sinh (l B H / i) * Real.sin θ := by ring
      _ = _ := by rw [s2, ← k2]; linarith [s1]
  exact mul_left_cancel₀ x0.ne' fin

end Two38

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §38, for any acute angle**: let nbq be acute, ho ⊥ bq with ho ∥ bn (§35), and
jw ≏ bn on the line ho (§37).  All is constructed, and for x = jh Bolyai's X (§24) is 1 : sin nbq —
whatever L-line X is read on. -/
theorem bolyai_38 (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    {b n q : {X : P // G.Cong X P0 X Q0}} (nb : ¬ (G.planeG P0 Q0).Col b q n)
    (ac : (G.planeG P0 Q0).Acute n b q) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame) :
    ∃ h o j w, RC (G.planeG P0 Q0) {b, n, q} h ∧ RC (G.planeG P0 Q0) {b, n, q} o ∧
      RC (G.planeG P0 Q0) {b, n, q} j ∧ RC (G.planeG P0 Q0) {b, n, q} w ∧
      (G.planeG P0 Q0).Out b h q ∧ (G.planeG P0 Q0).Per b h o ∧ o ≠ h ∧
      (G.planeG P0 Q0).BolyaiPar h o b n ∧ (G.planeG P0 Q0).Col h o j ∧ j ≠ h ∧
      (G.planeG P0 Q0).Corr b n j w ∧
      ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (hCM : C ≠ Lg.M), G.Cong Lg.A C j.1 h.1 →
        Lg.bigX ax hup hn C bC hCM * Real.sin (Real.pi / 2 * Φ.ameas axT n b q) = 1 := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ nb
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ nb
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31_S ax hup hn hS
  obtain ⟨h, o, j, w, rh, ro, rj, rw', oh, ph, hoh, par, cj, hjh, c, -, e⟩ :=
    core38 axT h9 Φ (L.plane_trig ax hup hn axT h9 Φ hi h31) (plane_S ax hup hn hS hPQ nb)
      (fun h h' k => plane_corr ax hup hn hPQ h h' k) nb ac
  refine ⟨h, o, j, w, rh, ro, rj, rw', oh, ph, hoh, par, cj, hjh, c, fun Lg C bC hCM eC => ?_⟩
  have hCA : C ≠ Lg.A := fun k => hjh (Subtype.ext (by
    rw [k] at eC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eC)))
  rw [hX Lg bC hCA hCM, (L.amFrame ax).len_cong ax eC]
  exact e

/-- **Bolyai, Appendix §38**: "Si construatur (per §37.) e. g. nbq = ⅓R … erit X = 1 : sin ⅓R = 2,
atque x geometrice constructum".  In S ruler and compass give, from any two points of a plane, a
distance jh with X = 2. -/
theorem bolyai_38_two (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    {d e z : {X : P // G.Cong X P0 X Q0}} (nz : ¬ (G.planeG P0 Q0).Col d e z) :
    ∃ j h, RC (G.planeG P0 Q0) {d, e} j ∧ RC (G.planeG P0 Q0) {d, e} h ∧ j ≠ h ∧
      ∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (hCM : C ≠ Lg.M), G.Cong Lg.A C j.1 h.1 →
        Lg.bigX ax hup hn C bC hCM = 2 := by
  obtain ⟨L⟩ := lframe_exists ax hup hn hPQ nz
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nz
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨i, hi, -, h31⟩ := L.bolyai_31_S ax hup hn hS
  have hT := plane_S ax hup hn hS hPQ nz
  obtain ⟨y, f, x, ry, rf, rx, n, p, s⟩ := rc_third axT h9 Φ (L.plane_trig ax hup hn axT h9 Φ hi h31)
    hT (fun h h' k => plane_corr ax hup hn hPQ h h' k) (S := {d, e}) (.given (by simp))
    (.given (by simp)) (ncne axT nz).1
  have rr := right_range axT h9 Φ hT n p
  have ac := acute_of_ang axT Φ h9 (A := x) (B := y) (C := f) (fun k => n (by cp axT k))
    (by linarith [rr.2.1, rr.2.2])
  obtain ⟨h, _, j, _, rh, -, rj, -, -, -, -, -, -, hjh, -, eX⟩ := bolyai_38 ax hup hn hS hPQ n ac axT Φ
  have go : ∀ {v}, RC (G.planeG P0 Q0) {y, x, f} v → RC (G.planeG P0 Q0) {d, e} v := fun r =>
    rc_trans (fun Z hZ => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with k | k | k
      · rw [k]; exact ry
      · rw [k]; exact rx
      · rw [k]; exact rf) r
  refine ⟨j, h, go rj, go rh, hjh, fun Lg C bC hCM eC => ?_⟩
  have := eX Lg bC hCM eC
  simp only [ang] at s
  rw [s] at this; linarith [this]

end LFrame

end Tarski
end Bolyai.Absolute
