import Bolyai.Area

/-!
# Constructions with ruler and compass (Bolyai §34, §35, §43)

**What is allowed** (`RC`): from given points, the common point of two lines, of a line and a
circle, of two circles; the lines pass through two constructed points, the circles have a
constructed centre and the distance of two constructed points as radius.

**Status.**  §34, §35, and the circle squared (end of §43).
* `apex`, `rc_mid`, `rc_perp`, `rc_foot` (Euclid I.1, I.10, I.11, I.12) in absolute geometry; that
  the circles meet comes from Dedekind's axiom.
* `par_of_sin`: db ⊥ bn, and the ray dm at the angle z with sin z · cosh (db/i) = 1 is parallel
  to bn.
* `fig12`: the angle aob of Bolyai's Fig. 12 is that z.
* `LFrame.bolyai_34`: ruler and compass draw through d the parallel dm to an, whether Σ or S holds.
* `rc_copy` (Euclid I.23, for acute angles); `fig18`, the heart of Fig. 18: the point g with
  dg ≡ dc is the image of b in the line sought.
* `LFrame.bolyai_35`: in S, ruler and compass draw ho ⊥ bq, ho ∥ bn for an acute angle nbq.
* `rc_triangle`: the triangle with the angles R, ½R, ¼R; `rc_radius`: a length s with sinh ½s = ½.
* `LFrame.bolyai_quadrature`: eight of these triangles are equal to the circle of radius s.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Ruler and compass -/

/-- **Constructible with ruler and compass** from the points of S, in the plane: the given points;
the common point of two different lines, each through two constructed points; the points common to
such a line and a circle about a constructed point whose radius is the distance of two constructed
points; the points common to two such circles about different centres. -/
inductive RC (T : Tarski P) (S : Set P) : P → Prop
  | given {X : P} : X ∈ S → RC T S X
  | ll {A B C D X : P} : RC T S A → RC T S B → RC T S C → RC T S D → A ≠ B → C ≠ D →
      ¬ (T.Col A B C ∧ T.Col A B D) → T.Col A B X → T.Col C D X → RC T S X
  | lc {A B O C D X : P} : RC T S A → RC T S B → RC T S O → RC T S C → RC T S D → A ≠ B →
      T.Col A B X → T.Cong O X C D → RC T S X
  | cc {O C D O' C' D' X : P} : RC T S O → RC T S C → RC T S D → RC T S O' → RC T S C' →
      RC T S D' → O ≠ O' → T.Cong O X C D → T.Cong O' X C' D' → RC T S X

section Tools

variable (ax : G.Abs) (h9 : G.A9) {S : Set P}
include ax

/-- The reflection of a constructed point in a constructed point. -/
theorem rc_reflect {M A B : P} (a : RC G S A) (m : RC G S M) (h : G.Midpoint M A B) : RC G S B := by
  by_cases e : A = M
  · rw [e] at h
    rw [← ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 h.2)]
    exact m
  · exact .lc a m m m a e (by cb ax h.1) (by cg ax (h.2))

include h9 in
/-- **Euclid I.1**: an equilateral triangle on every segment (the circles meet, by A11), and its
image on the other side. -/
theorem apex {A B M : P} (hAB : A ≠ B) (mM : G.Midpoint M A B) :
    ∃ X Y, ¬ G.Col A B X ∧ G.Midpoint M X Y ∧ G.Cong A X A B ∧ G.Cong B X A B ∧
      G.Cong A Y A B ∧ G.Cong B Y A B := by
  have hMA : M ≠ A := fun e => hAB (by rw [e] at mM; exact ax.h3 _ _ _ (by cg ax (mM.2)))
  obtain ⟨Z, nZ⟩ := not_col_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hMA
  obtain ⟨W, pW, oW⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nZ
  have nW : ¬ G.Col M A W := by obtain ⟨_, -, t⟩ := oW; exact t.1
  have hMW := (ncne ax nW).2.1
  obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 W M
  let F : G.Frame := ⟨Q, M, W, bs ax bQ, hQ.symm, hMW⟩
  have pA : ∀ U, G.Col F.O F.E U → G.Per U F.O A := fun U k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW) hMW.symm k
  have two : F.len ax A B = 2 * F.len ax A M := by
    rw [F.len_add ax mM.1, ← F.len_cong ax mM.2]; ring
  have p0 := F.len_pos ax hMA.symm
  obtain ⟨u, -, eu⟩ := foot_at ax h9 F pA (R := F.len ax A B) (_root_.le_refl 0) (by
    rw [V_zero]; change F.len ax A M ≤ _; linarith [two, p0])
  set X := LFrame.eqFoot ax F u
  have cX : G.Col M W X := LFrame.eqFoot_col ax F u
  have hXM : X ≠ M := fun e => by
    rw [e] at eu; linarith [eu, two, p0]
  have e1 : G.Cong A X A B := (F.cong_iff_len_eq ax).2 eu
  obtain ⟨B1, m1, c1⟩ := pA X cX
  have hB : B1 = B := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m1 mM
  rw [hB] at c1
  have e2 : G.Cong B X A B := ctr ax (show G.Cong B X A X by cg ax c1) e1
  obtain ⟨Y, mY⟩ := reflect_exists ax.h1 ax.h2 ax.h4 M X
  have mM' : G.Midpoint M B A := ⟨bs ax mM.1, by cg ax (mM.2)⟩
  refine ⟨X, Y, fun k => nW ?_, mY, e1, e2, ?_, ?_⟩
  · have cM : G.Col A B M := by cb ax mM.1
    have k1 : G.Col M A X := c3 ax hAB cM (cll ax _ _) k
    exact c3 ax hXM.symm (cll ax _ _) (by cp ax k1) (by cp ax cX)
  · exact ctr ax (cong_symm ax.h1 ax.h2 (half_cong ax mM' mY)) e2
  · exact ctr ax (cong_symm ax.h1 ax.h2 (half_cong ax mM mY)) e1

include h9 in
/-- **Euclid I.10**: the midpoint of two constructed points. -/
theorem rc_mid {A B M : P} (a : RC G S A) (b : RC G S B) (mM : G.Midpoint M A B) : RC G S M := by
  by_cases hAB : A = B
  · rw [← hAB] at mM
    rw [← ax.h6 _ _ mM.1]; exact a
  obtain ⟨X, Y, nX, mY, e1, e2, e3, e4⟩ := apex ax h9 hAB mM
  have x : RC G S X := .cc a a b b a b hAB e1 e2
  have y : RC G S Y := .cc a a b b a b hAB e3 e4
  have hXY : X ≠ Y := fun e => nX (by
    rw [← e] at mY; rw [ax.h6 _ _ mY.1]; cb ax mM.1)
  exact .ll a b x y hAB hXY (fun k => nX k.1) (by cb ax mM.1) (by cb ax mY.1)

include h9 in
/-- **Euclid I.11**: a perpendicular at the constructed point a to the line ac. -/
theorem rc_perp {A C : P} (a : RC G S A) (c : RC G S C) (hAC : A ≠ C) :
    ∃ X, RC G S X ∧ ¬ G.Col A C X ∧ G.Per C A X := by
  obtain ⟨C', mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 A C
  have c' := rc_reflect ax c a mC
  have hCC : C ≠ C' := fun e => hAC (by rw [← e] at mC; exact (ax.h6 _ _ mC.1).symm)
  obtain ⟨X, -, nX, -, e1, e2, -, -⟩ := apex ax h9 hCC mC
  refine ⟨X, .cc c c c' c' c c' hCC e1 e2, fun k => nX ?_, ?_⟩
  · exact c3 ax hAC (crr ax _ _) (by cb ax mC.1) k
  · exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨C', mC, ctr ax (show G.Cong X C C C' by cg ax e1) (by cg ax e2)⟩

include h9 in
/-- Any point of the perpendicular at a at a constructed distance from a. -/
theorem rc_perp_pt {A C U V X : P} (a : RC G S A) (c : RC G S C) (hAC : A ≠ C) (u : RC G S U)
    (v : RC G S V) (p : G.Per C A X) (e : G.Cong A X U V) : RC G S X := by
  obtain ⟨Y, y, nY, pY⟩ := rc_perp ax h9 a c hAC
  have hAY := (ncne ax nY).2.1
  exact .lc a y a u v hAY (by
    have k := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pY) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hAC
    cp ax k) e

include h9 in
/-- **Euclid I.12**: the foot b of the perpendicular from the constructed point d to the line pq. -/
theorem rc_foot {U V D B : P} (u : RC G S U) (v : RC G S V) (hUV : U ≠ V) (dd : RC G S D)
    (cB : G.Col U V B) (p : ∀ W, G.Col U V W → G.Per W B D) : RC G S B := by
  have key : ∀ {W : P}, RC G S W → G.Col U V W → W ≠ B → RC G S B := by
    intro W w cW hW
    obtain ⟨W', mW⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B W
    obtain ⟨W1, m1, c1⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W cW)
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m1 mW] at c1
    have w' : RC G S W' := .lc u v dd dd w hUV (half_col ax hUV cB cW mW) (by cg ax c1)
    exact rc_mid ax h9 w w' mW
  by_cases e : U = B
  · exact key v (crr ax _ _) (fun k => hUV (e.trans k.symm))
  · exact key u (cll ax _ _) e

end Tools

/-! ### Bolyai §34: the parallel, with ruler and compass -/

section Par34

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9

/-- A right triangle with a given leg x and the angle a next to it: it exists if cosh x · sin a < 1. -/
theorem right_leg {d : P → P → ℝ} (t : Trig G (ang ax Φ) d) (hS : G.SPar) {a x : ℝ} (a0 : 0 < a)
    (a1 : a < Real.pi / 2) (hx : 0 < x) (h : Real.cosh x * Real.sin a < 1) :
    ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ Real.pi / 2 * ang ax Φ B A C = a ∧ d A C = x := by
  have pi0 := Real.pi_pos
  have s0 := Real.sin_pos_of_mem_Ioo (x := a) ⟨a0, by linarith [a1, pi0]⟩
  have s2 : Real.sin a < Real.cosh x * Real.sin a := lt_mul_of_one_lt_left s0 (one_lt_cosh hx)
  have sG := Real.sin_arcsin (x := Real.cosh x * Real.sin a) (by linarith [s0, s2]) h.le
  have G0 := Real.arcsin_pos.2 (show 0 < Real.cosh x * Real.sin a by linarith [s0, s2])
  have G1 := Real.arcsin_lt_pi_div_two.2 h
  have ag : a < Real.arcsin (Real.cosh x * Real.sin a) :=
    (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [a0, pi0], a1.le⟩
      ⟨by linarith [G0, pi0], G1.le⟩).1 (by rw [sG]; exact s2)
  obtain ⟨A, B, C, n, p, ea, eg⟩ := right_angles ax h9 Φ t hS a0 ag G1
  obtain ⟨-, -, -, -, -, b6⟩ := sector ax h9 Φ t hS n p ea.symm eg.symm
  rw [sG] at b6
  exact ⟨A, B, C, n, p, ea, cosh_inj (t.pos (ncne ax n).1) hx (mul_right_cancel₀ s0.ne' b6).symm⟩

include t in
/-- **The angle of parallelism** (§29, in the form sin z = 1 : cosh y): let db ⊥ bn.  If the ray dm on
n's side makes with db the acute angle z with sin z · cosh (db/i) = 1, then dm ∥ bn.  A ray at a smaller
angle meets bn, since a right triangle with the leg db and that angle exists; dm does not. -/
theorem par_of_sin (hS : G.SPar) {D M B N : P} (n : ¬ G.Col D B N) (p : G.Per D B N)
    (os : G.OS D B M N) (ac : ang ax Φ M D B < 1) (e : Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ M D B) = 1) :
    G.BolyaiPar D M B N := by
  have pi0 := Real.pi_pos
  obtain ⟨nM, nN⟩ : ¬ G.Col D B M ∧ ¬ G.Col D B N := by
    obtain ⟨_, t1, t2⟩ := os; exact ⟨t1.1, t2.1⟩
  have hDB := (ncne ax nN).1
  have hDM := (ncne ax nM).2.1
  have hBN := (ncne ax nN).2.2
  -- a point x of the ray bn makes a right triangle dbx
  have tri : ∀ {X : P}, G.Out B X N → ¬ G.Col D B X ∧ G.Per D B X := fun {X} o => by
    have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨fun k => n (c3 ax o.1.symm (by cp ax k) (cll ax _ _) cX),
      per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hBN.symm (by cp ax cX))⟩
  refine ⟨fun k => n (by cp ax k), hDM.symm, ?_, fun R hR hRM => ?_⟩
  · rintro ⟨X, r1, r2⟩
    rcases r2 with e' | o
    · rw [e'] at r1
      rcases r1 with k | k
      · exact hDB k.symm
      · have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k
        exact nM this
    · obtain ⟨nX, pX⟩ := tri o
      rcases r1 with k | k
      · exact nX (by rw [k]; exact cll ax _ _)
      · obtain ⟨-, b2, b3, -, -, b6⟩ := sector ax h9 Φ t hS nX pX rfl rfl
        have a := ang_out ax Φ (X := M) (Y := D) (Z := B) (X' := X) (Z' := B)
          (fun k => nM (by cp ax k)) k (orefl ax hDB.symm)
        rw [← a] at b2 b3 b6
        rw [e] at b6
        have := Real.strictMonoOn_sin ⟨by
          have q := (sector ax h9 Φ t hS nX pX rfl rfl).1
          rw [← a] at q
          linarith [b2, q, pi0], b3.le⟩ ⟨by linarith [pi0], le_rfl⟩ b3
        rw [Real.sin_pi_div_two, b6] at this
        exact absurd this (lt_irrefl _)
  · obtain ⟨-, -, hRD, X, bX, rX⟩ := hR
    rcases rX with k | oX
    · exact absurd (by rw [k] at bX; cb ax bX) nM
    by_cases hXB : X = B
    · rw [hXB] at oX
      exact ⟨B, Or.inr oX, Or.inl rfl⟩
    have hXM : X ≠ M := fun k => hRM (by rw [k] at oX; exact out_symm oX)
    have nX : ¬ G.Col D B X := fun k => nM (c3 ax (Ne.symm hXB) (by cp ax k) (cll ax _ _) (by cb ax bX))
    have s := ang_split ax h9 Φ nM bX hXB hXM
    have q := Φ.ameas_pos ax h9 (A := X) (B := D) (C := M) (fun k => nX (c3 ax hXM
      (by cp ax k) (by cb ax bX) (cll ax _ _)))
    have c1 := ang_comm ax Φ (X := B) (Y := D) (Z := M) nM
    have c2 := ang_comm ax Φ (X := B) (Y := D) (Z := X) nX
    have q0 := Φ.ameas_pos ax h9 (A := B) (B := D) (C := X) nX
    -- the right triangle with the leg db and the angle bdx
    have th : Real.pi / 2 * ang ax Φ X D B < Real.pi / 2 * ang ax Φ M D B := by
      apply mul_lt_mul_of_pos_left _ (half_pos pi0)
      simp only [ang] at *
      linarith [s, q, c1, c2]
    have h0 : 0 < Real.pi / 2 * ang ax Φ X D B := by
      rw [← c2]; exact mul_pos (half_pos pi0) q0
    have h1 : Real.pi / 2 * ang ax Φ M D B < Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left ac (half_pos pi0)
      linarith [this]
    have hx := t.pos hDB
    have less : Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ X D B) < 1 := by
      rw [← e]
      exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by linarith [h0, pi0], by linarith [th, h1]⟩
        ⟨by linarith [h0, th, pi0], h1.le⟩ th) (Real.cosh_pos _)
    obtain ⟨A', B', C', n', p', ea, el⟩ := right_leg ax h9 Φ t hS h0 (by linarith [th, h1]) hx less
    have ea' : ang ax Φ B' A' C' = ang ax Φ X D B := mul_left_cancel₀ (half_pos pi0).ne' ea
    obtain ⟨Y, oY, eY⟩ := t.lay hBN (t.pos (ncne ax n').2.2)
    obtain ⟨nY, pY⟩ := tri oY
    have k1 : G.Cong D B A' C' := t.eq el.symm
    have k2 : G.Cong B Y C' B' := t.eq eY
    have k3 := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pY p' k1 k2
    have k4 := ang_cong ax Φ (X := Y) (Y := D) (Z := B) (fun k => nY (by cp ax k)) k3 k1 (by cg ax k2)
    have c3' := ang_comm ax Φ (X := B) (Y := D) (Z := Y) nY
    have cg := (Φ.conga_iff_ameas_eq ax h9 nX nY).2 (by simp only [ang] at *; linarith [c2, c3', k4, ea'])
    have o1 : G.OS D B X M := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nX) (crr ax _ _) (obet ax bX hXB)
    have o2 : G.OS D B N Y := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nN) (crr ax _ _) (out_symm oY)
    have o := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 cg (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o1 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 os o2))
    exact ⟨Y, Or.inr (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm o) oX), Or.inr oY⟩

include t in
/-- **The figure of §34** (Fig. 12): b the foot of d on the line, a another point of it, ac ⊥ ab, e the
foot of d on ac, and o the point of the ray bd with ao ≡ de.  Then the angle aob = z satisfies
sin z · cosh (db/i) = 1: it is the angle at which the parallel leaves d.
(ed = sinh⁻¹(sin dae · sinh ad), and sin dae · sinh ad = cos bad · sinh ad = cosh db · sinh ab, while
sinh ab = sin aob · sinh ao.) -/
theorem fig12 (hS : G.SPar) {A B D E O : P} (n : ¬ G.Col A B D) (p : G.Per A B D)
    (nE : ¬ G.Col A E D) (pE : G.Per A E D) (r : ang ax Φ B A E = 1)
    (sm : ang ax Φ B A E = ang ax Φ B A D + ang ax Φ D A E) (oO : G.Out B O D) (eO : G.Cong A O D E) :
    ¬ G.Col O B A ∧ ang ax Φ A O B < 1 ∧
      Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ A O B) = 1 := by
  have cO := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO
  have nO : ¬ G.Col O B A := fun k => n (c3 ax oO.1.symm (by cp ax k) (cll ax _ _) cO)
  have pO : G.Per O B A := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) (ncne ax n).2.2.symm (by cp ax cO)
  have rO := right_range ax h9 Φ hS nO pO
  refine ⟨nO, by linarith [rO.2.1, rO.2.2], ?_⟩
  have s1 := trig_sin ax h9 Φ t hS nO pO
  have s2 := trig_sin ax h9 Φ t hS nE pE
  have s3 := trig_cos ax h9 Φ t hS n p
  have c1 := ang_comm ax Φ (X := B) (Y := A) (Z := D) n
  rw [show Real.pi / 2 * ang ax Φ D A E = Real.pi / 2 - Real.pi / 2 * ang ax Φ D A B by
    rw [← c1, show ang ax Φ D A E = 1 - ang ax Φ B A D by linarith [r, sm]]; ring,
    Real.sin_pi_div_two_sub, s3] at s2
  have e1 : l O A / i = l D E / i := t.cong (by cg ax eO)
  have e2 : l A B / i = l B A / i := t.cong (ax.h1 _ _)
  rw [e1, s2, e2] at s1
  have h := trig_sinh_pos ax Φ t (ncne ax n).1.symm
  exact mul_right_cancel₀ h.ne' (by linarith [s1])

omit ax h9 in
theorem sinh_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : Real.sinh x < Real.sinh y := by
  have k := Real.sinh_add (y - x) x
  rw [sub_add_cancel] at k
  have a := mul_pos (LFrame.sinh_pos_of_pos (show 0 < y - x by linarith [h])) (Real.cosh_pos x)
  have b := mul_lt_mul_of_pos_right (one_lt_cosh (show 0 < y - x by linarith [h]))
    (LFrame.sinh_pos_of_pos hx)
  linarith [k, a, b]

include t in
/-- **The construction of §34 in S**, from the foot b of d and another point a of the line,
with the angle that dm makes with db. -/
theorem core34 (hS : G.SPar) {S : Set P} {A B D N : P} (ra : RC G S A) (rb : RC G S B)
    (rd : RC G S D) (n : ¬ G.Col A B D) (p : G.Per A B D) (hN : B ≠ N) (cN : G.Col A B N) :
    ∃ M, RC G S M ∧ G.BolyaiPar D M B N ∧ ang ax Φ M D B < 1 ∧
      Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ M D B) = 1 := by
  have hAB := (ncne ax n).1
  have hBD := (ncne ax n).2.2
  have hAD := (ncne ax n).2.1
  -- the perpendicular ac, and the foot e of d on it
  obtain ⟨X1, rX, nX, pX⟩ := rc_perp ax h9 ra rb hAB
  obtain ⟨C0, pC, oC⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n
  have nC : ¬ G.Col A B C0 := by obtain ⟨_, -, u⟩ := oC; exact u.1
  have hAX := (ncne ax nX).2.1
  have hAC := (ncne ax nC).2.1
  have cC : G.Col A X1 C0 := by
    have k := per_per_col ax.h1 ax.h2 ax.h3 ax.h5 ax.h6 h9 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pC) hAB
    cp ax k
  have r1 := ang_right ax h9 Φ pC hAB.symm hAC.symm
  have rr := right_range ax h9 Φ hS n p
  have c1 := ang_comm ax Φ (X := B) (Y := A) (Z := D) n
  obtain ⟨sm, nDC, -⟩ := ang_between ax h9 Φ (O := A) (H := B) (N := D) (R := C0) n nC oC
    (by rw [r1, c1]; linarith [rr.2.1, rr.2.2])
  have q := Φ.ameas_pos ax h9 (A := B) (B := A) (C := D) n
  have ac := acute_of_ang ax Φ h9 (A := D) (B := A) (C := C0) nDC (by
    simp only [ang] at *; linarith [sm, r1, q])
  have nCD : ¬ G.Col A C0 D := fun k => nDC (by cp ax k)
  obtain ⟨E, oE, cE, pE, -⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nCD ac (orefl ax hAD.symm)
  have rE : RC G S E := rc_foot ax h9 ra rX hAX rd (c3 ax hAC (by exact cll ax _ _) (by cp ax cC) cE)
    (fun W cW => pE W (c3 ax hAX (cll ax _ _) cC cW))
  have nE : ¬ G.Col A E D := fun k => nCD (c3 ax oE.1.symm (cll ax _ _) (by cp ax cE) k)
  have pE' := pE A (cll ax _ _)
  have a1 := ang_out ax Φ (X := B) (Y := A) (Z := C0) (X' := B) (Z' := E) nC (orefl ax hAB.symm) oE
  have a2 := ang_out ax Φ (X := D) (Y := A) (Z := C0) (X' := D) (Z' := E) nDC (orefl ax hAD.symm) oE
  have r2 : ang ax Φ B A E = 1 := by rw [← a1]; exact r1
  have sm' : ang ax Φ B A E = ang ax Φ B A D + ang ax Φ D A E := by rw [← a1, ← a2]; exact sm
  -- de is longer than ab
  have long : l A B / i < l D E / i := by
    have s2 := trig_sin ax h9 Φ t hS nE pE'
    have s3 := trig_cos ax h9 Φ t hS n p
    rw [show Real.pi / 2 * ang ax Φ D A E = Real.pi / 2 - Real.pi / 2 * ang ax Φ D A B by
      rw [← c1, show ang ax Φ D A E = 1 - ang ax Φ B A D by linarith [r2, sm']]; ring,
      Real.sin_pi_div_two_sub, s3] at s2
    have h0 := t.pos hAB
    have h1 := mul_lt_mul_of_pos_right (one_lt_cosh (t.pos hBD.symm)) (LFrame.sinh_pos_of_pos h0)
    rw [one_mul, ← s2] at h1
    by_contra hc
    rcases eq_or_lt_of_le (not_lt.1 hc) with e | e
    · rw [e] at h1; exact lt_irrefl _ h1
    · exact lt_asymm h1 (sinh_lt (t.pos (ncne ax nE).2.2.symm) e)
  have leg : G.Le A B D E := by
    rcases le_cases ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B D E with u | ⟨Y, bY, eY⟩
    · exact u
    · have e1 : l D E / i = l A Y / i := t.cong eY
      have e2 : l A B / i = l A Y / i + l Y B / i := t.add bY
      by_cases hY : Y = B
      · rw [hY] at e1; linarith [long, e1]
      · have : 0 < l Y B / i := t.pos hY
        linarith [long, e1, e2, this]
  -- the circle about a with radius de meets the ray bd in o
  obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 D B
  let F : G.Frame := ⟨Q, B, D, bs ax bQ, hQ.symm, hBD⟩
  have pB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
  obtain ⟨u, hu, eu⟩ := foot_at ax h9 F (A := A) (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB hBD.symm k)
    (R := F.len ax D E) (_root_.le_refl 0) (by rw [V_zero]; exact F.len_le_of_le ax leg)
  set O := LFrame.eqFoot ax F u with hO
  have eO : G.Cong A O D E := (F.cong_iff_len_eq ax).2 eu
  have cO : G.Col B D O := LFrame.eqFoot_col ax F u
  have hOB : O ≠ B := fun k => by
    rw [k] at eO
    have : l A B / i = l D E / i := t.cong eO
    linarith [long, this]
  have oO : G.Out B O D := by
    have vD := V_ray ax F (X := D) (bs ax bQ)
    refine ⟨hOB, hBD.symm, ?_⟩
    rcases _root_.le_total u (F.len ax F.O D) with k | k
    · have b := V_bet ax F (_root_.le_refl 0) hu k
      rw [V_zero, vD] at b; exact Or.inl b
    · have b := V_bet ax F (_root_.le_refl 0) (F.len_nonneg ax F.O D) k
      rw [V_zero, vD] at b; exact Or.inr b
  have rO : RC G S O := .lc rb rd ra rd rE hBD cO eO
  obtain ⟨nO, acO, eqO⟩ := fig12 ax h9 Φ t hS n p nE pE' r2 sm' oO eO
  -- the angle aob, carried to d
  obtain ⟨C1, oC1, eC1⟩ := LFrame.ray_pt ax hBD hOB
  have cC1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oC1
  have rC1 : RC G S C1 := .lc rd rb rd rO rb hBD.symm (by cp ax cC1) eC1
  have nN : ¬ G.Col D B N := fun k => n (c3 ax hN (by cp ax cN) (cll ax _ _) (by cp ax k))
  have nC1 : ¬ G.Col C1 D N := fun k => nN (c3 ax oC1.1.symm (cll ax _ _) cC1 (by cp ax k))
  obtain ⟨Q1, pQ1, oQ1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC1
  have nQ1 : ¬ G.Col C1 D Q1 := by obtain ⟨_, -, u⟩ := oQ1; exact u.1
  have hQ1 := (ncne ax nQ1).2.1.symm
  obtain ⟨M, oM, eM⟩ := LFrame.ray_pt ax hQ1 hAB.symm
  have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM
  have pM : G.Per D C1 M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ1) hQ1 (by cp ax cM))
  have rM : RC G S M := rc_perp_pt ax h9 rC1 rd oC1.1 rb ra pM eM
  refine ⟨M, rM, ?_⟩
  have pO : G.Per O B A := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB hBD.symm cO
  have nM : ¬ G.Col C1 D M := fun k => nQ1 (by
    have k' := c3 ax oM.1.symm (by cp ax k) (cll ax _ _) cM
    cp ax k')
  have kDM := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pM pO eC1 eM
  have a3 := ang_cong ax Φ (X := M) (Y := D) (Z := C1) (X' := A) (Y' := O) (Z' := B)
    (fun k => nM (by cp ax k)) kDM eC1 (by cg ax eM)
  have a4 := ang_out ax Φ (X := M) (Y := D) (Z := C1) (X' := M) (Z' := B) (fun k => nM (by cp ax k))
    (orefl ax (ncne ax nM).2.2.symm) (out_symm oC1)
  have a5 : ang ax Φ M D B = ang ax Φ A O B := a4.symm.trans a3
  have pN : G.Per D B N := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hAB (by cp ax cN))
  have os1 : G.OS C1 D N M := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ1 (cll ax _ _) (out_symm oM)
  have os2 : G.OS D B N M := os_sameline ax oC1.1 hBD.symm (crr ax _ _) (by cp ax cC1) os1
  have acM : ang ax Φ M D B < 1 := by rw [a5]; exact acO
  have eqM : Real.cosh (l D B / i) * Real.sin (Real.pi / 2 * ang ax Φ M D B) = 1 := by
    rw [a5]; exact eqO
  exact ⟨par_of_sin ax h9 Φ t hS nN pN (os_symm os2) acM eqM, acM, eqM⟩

/-- **§34 in Σ**: "z = R" — the perpendicular to db at d is the parallel. -/
theorem core34_sigma (hS : ¬ G.SPar) {S : Set P} {A B D N : P} (rb : RC G S B)
    (rd : RC G S D) (n : ¬ G.Col A B D) (p : G.Per A B D) (hN : B ≠ N) (cN : G.Col A B N) :
    ∃ M, RC G S M ∧ G.BolyaiPar D M B N := by
  have hAB := (ncne ax n).1
  have hBD := (ncne ax n).2.2
  have nB : ¬ G.Col B N D := fun k => n (c3 ax hN (by cp ax cN) (cll ax _ _) k)
  obtain ⟨M0, h⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 nB
  have hM0 := h.2.1
  rcases sum_le_2R ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h with ⟨X, bX, hX, k⟩ | k
  · have pN : G.Per N B D := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hAB (by cp ax cN)
    have pX : G.Per X B N := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pN) hBD.symm (by cb ax bX)
    have pM := per_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k pX
    obtain ⟨M, oM, eM⟩ := LFrame.ray_pt ax hM0 hBD.symm
    have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM
    have pM' : G.Per B D M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM) hM0 (by cp ax cM))
    exact ⟨M, rc_perp_pt ax h9 rd rb hBD.symm rd rb pM' eM, bolyai_par_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h (out_symm oM)⟩
  · exact absurd ⟨B, D, N, M0, h, k⟩ hS

/-- A ray of the line a₀n₀ that starts at b, runs the same way, and has the same parallels. -/
theorem same_way {A N B : P} (hAN : A ≠ N) (cB : G.Col A N B) :
    ∃ N1, B ≠ N1 ∧ G.Col A N N1 ∧ ∀ D M, G.BolyaiPar D M B N1 → G.BolyaiPar D M A N := by
  by_cases hBA : B = A
  · exact ⟨N, by rw [hBA]; exact hAN, crr ax _ _, fun D M h => by rw [hBA] at h; exact h⟩
  by_cases b : G.Bet B A N
  · have hBN : B ≠ N := fun e => hBA (by rw [← e] at b; exact (ax.h6 _ _ b))
    exact ⟨N, hBN, crr ax _ _, fun D M h =>
      bolyai_par_tgt ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h (orefl ax hBN.symm) (Or.inl b) hAN.symm⟩
  · have o : G.Out A B N := by
      refine ⟨hBA, hAN.symm, ?_⟩
      rcases cB with k | k | k
      · exact Or.inr k
      · exact Or.inl (bs ax k)
      · exact absurd k b
    obtain ⟨N1, bN, hN⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A B
    have hAN1 : N1 ≠ A := fun e => hBA (by rw [e] at bN; exact (ax.h6 _ _ bN).symm)
    have cN : G.Col A N N1 := c3 ax (Ne.symm hBA) (cll ax _ _) (by
      have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; exact this) (by cb ax bN)
    exact ⟨N1, hN, cN, fun D M h => bolyai_par_tgt_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (bolyai_par_tgt ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h
      (orefl ax hN.symm) (Or.inr bN) hAN1)
      (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm (obet ax bN hBA)) o)⟩

omit h9 in
theorem foot_other {S : Set P} {A N B D : P} (ra : RC G S A) (rn : RC G S N) (n : ¬ G.Col A N D)
    (cB : G.Col A N B) (pB : ∀ U, G.Col A N U → G.Per U B D) : ∃ A', RC G S A' ∧ G.Col A N A' ∧
      ¬ G.Col A' B D ∧ G.Per A' B D := by
  have hAN := (ncne ax n).1
  have key : ∀ {W : P}, RC G S W → G.Col A N W → W ≠ B → ∃ A', RC G S A' ∧ G.Col A N A' ∧
      ¬ G.Col A' B D ∧ G.Per A' B D := fun {W} w cW h =>
    ⟨W, w, cW, fun k => n (c3 ax h (c3 ax hAN cW cB (cll ax _ _)) (c3 ax hAN cW cB (crr ax _ _)) k),
      pB W cW⟩
  by_cases e : A = B
  · exact key rn (crr ax _ _) (fun k => hAN (e.trans k.symm))
  · exact key ra (cll ax _ _) e

/-- **Bolyai, Appendix §34**, in a plane: from the points a, n and d, d off the line an, ruler and
compass give a point m with dm ∥ an — in S by the circle of Fig. 12, in Σ by the perpendicular. -/
theorem plane34 (ht : G.SPar → ∃ (l : P → P → ℝ) (i : ℝ), Trig G (ang ax Φ) (fun X Y => l X Y / i))
    {A N D : P} (n : ¬ G.Col A N D) : ∃ M, RC G {A, N, D} M ∧ G.BolyaiPar D M A N := by
  have hAN := (ncne ax n).1
  have ra : RC G {A, N, D} A := .given (by simp)
  have rn : RC G {A, N, D} N := .given (by simp)
  have rd : RC G {A, N, D} D := .given (by simp)
  obtain ⟨B, cB, pB⟩ := perp_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n
  have rb := rc_foot ax h9 ra rn hAN rd cB pB
  obtain ⟨A', ra', cA', n', p'⟩ := foot_other ax ra rn n cB pB
  obtain ⟨N1, hN, cN, back⟩ := same_way ax h9 hAN cB
  have cN' : G.Col A' B N1 := c3 ax hAN cA' cB cN
  by_cases hS : G.SPar
  · obtain ⟨l, i, t⟩ := ht hS
    obtain ⟨M, rM, h, -, -⟩ := core34 ax h9 Φ t hS ra' rb rd n' p' hN cN'
    exact ⟨M, rM, back D M h⟩
  · obtain ⟨M, rM, h⟩ := core34_sigma ax h9 hS rb rd n' p' hN cN'
    exact ⟨M, rM, back D M h⟩

end Par34

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

omit ax in
/-- If a plane of space is an S, so is space. -/
theorem S_of_plane (ax : G.Abs) (hup : G.Upper3) {P0 Q0 : P} (hPQ : P0 ≠ Q0)
    (h : (G.planeG P0 Q0).SPar) : G.SPar := by
  obtain ⟨A, B, M, N, h, X, bX, hX, k⟩ := h
  exact ⟨A.1, B.1, M.1, N.1, par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h, X.1, bX, fun e => hX (Subtype.ext e),
    lta_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k⟩

/-- **Bolyai, Appendix §34**: "Ex d ducitur dm ∥ an".  In every plane of absolute space, from a, n
and d (d off the line an) one constructs with ruler and compass a point m such that dm ∥ an, in the
sense of §1.  It is not assumed whether space is Σ or S; what §31 needs is assumed only if it is S. -/
theorem bolyai_34 (hyp : G.SPar → (∀ L' : G.LFrame, L'.ArcCont ax hup hn) ∧
      (∀ L' : G.LFrame, L'.ChordBound ax hup hn) ∧
      ∀ U V : P, SummitBound ax (L.amFrame ax) U V)
    {P0 Q0 : P} (hPQ : P0 ≠ Q0) {a n d : {X : P // G.Cong X P0 X Q0}}
    (nd : ¬ (G.planeG P0 Q0).Col a n d) :
    ∃ m, RC (G.planeG P0 Q0) {a, n, d} m ∧ (G.planeG P0 Q0).BolyaiPar d m a n := by
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nd
  obtain ⟨Φ⟩ := aframe_exists axT
  refine plane34 axT h9 Φ (fun hT => ?_) nd
  obtain ⟨hArc, hcb, hsb⟩ := hyp (S_of_plane ax hup hPQ hT)
  obtain ⟨i, hi, -, h31⟩ := L.bolyai_31 ax hup hn (S_of_plane ax hup hPQ hT) hArc hcb hsb
  exact ⟨fun X Y => (L.amFrame ax).len ax X.1 Y.1, i, L.plane_trig ax hup hn axT h9 Φ hi h31⟩

end LFrame

/-! ### Bolyai §35: perpendicular to one side of an angle, parallel to the other -/

section Perp35

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9

/-- **Euclid I.23**: the acute angle at y of the right triangle xfy, carried to the ray dw, on the
side of a given point. -/
theorem rc_copy {S : Set P} {X Y F D W N : P} (rX : RC G S X) (rY : RC G S Y) (rF : RC G S F)
    (n : ¬ G.Col Y F X) (p : G.Per Y F X) (rD : RC G S D) (rW : RC G S W) (nN : ¬ G.Col D W N) :
    ∃ M, RC G S M ∧ G.OS D W M N ∧ ang ax Φ M D W = ang ax Φ X Y F := by
  have hYF := (ncne ax n).1
  have hFX := (ncne ax n).2.2
  have hDW := (ncne ax nN).1
  obtain ⟨C1, oC1, eC1⟩ := LFrame.ray_pt ax hDW.symm hYF
  have cC1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oC1
  have rC1 : RC G S C1 := .lc rD rW rD rY rF hDW (by cp ax cC1) eC1
  have nC1 : ¬ G.Col C1 D N := fun k => nN (c3 ax oC1.1.symm (cll ax _ _) cC1 (by cp ax k))
  obtain ⟨Q1, pQ1, oQ1⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nC1
  have nQ1 : ¬ G.Col C1 D Q1 := by obtain ⟨_, -, u⟩ := oQ1; exact u.1
  have hQ1 := (ncne ax nQ1).2.1.symm
  obtain ⟨M, oM, eM⟩ := LFrame.ray_pt ax hQ1 hFX
  have cM := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oM
  have pM : G.Per D C1 M := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pQ1) hQ1 (by cp ax cM))
  have rM : RC G S M := rc_perp_pt ax h9 rC1 rD oC1.1 rF rX pM eM
  have nM : ¬ G.Col C1 D M := fun k => nQ1 (by
    have k' := c3 ax oM.1.symm (by cp ax k) (cll ax _ _) cM
    cp ax k')
  have kDM := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pM p eC1 eM
  have a3 := ang_cong ax Φ (X := M) (Y := D) (Z := C1) (X' := X) (Y' := Y) (Z' := F)
    (fun k => nM (by cp ax k)) kDM eC1 (by cg ax eM)
  have a4 := ang_out ax Φ (X := M) (Y := D) (Z := C1) (X' := M) (Z' := W) (fun k => nM (by cp ax k))
    (orefl ax (ncne ax nM).2.2.symm) (out_symm oC1)
  have os1 : G.OS C1 D N M := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ1 (cll ax _ _) (out_symm oM)
  exact ⟨M, rM, os_symm (os_sameline ax oC1.1 hDW (crr ax _ _) (by cp ax cC1) os1), a4.symm.trans a3⟩

/-- On the segment bg there is a point as far from c as from g, if bc < bg. -/
theorem equidistant {F : G.Frame} {B C E : P} (hBE : B ≠ E) (hCE : C ≠ E)
    (h : F.len ax B C < F.len ax B E) :
    ∃ D, G.Bet B D E ∧ D ≠ B ∧ D ≠ E ∧ G.Cong D E D C := by
  obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 E B
  let K : G.Frame := ⟨Q, B, E, bs ax bQ, hQ.symm, hBE⟩
  have hK : K.len ax B C < K.len ax B E := by
    by_contra hc
    have := F.len_le_of_le ax (K.le_of_len_le ax (not_lt.1 hc))
    linarith [this, h]
  have vE := V_ray ax K (X := E) (bs ax bQ)
  have v0 := V_zero ax K
  set R := K.len ax K.O E with hR
  have R0 : 0 ≤ R := K.len_nonneg ax _ _
  let f : ℝ → ℝ := fun u => K.len ax C (LFrame.eqFoot ax K u) - K.len ax E (LFrame.eqFoot ax K u)
  have lip : ∀ {A : P} {u v : ℝ}, 0 ≤ u → u ≤ v →
      |K.len ax A (LFrame.eqFoot ax K u) - K.len ax A (LFrame.eqFoot ax K v)| ≤ v - u := by
    intro A u v hu huv
    have a := len_tri2 ax h9 K A (LFrame.eqFoot ax K u) (LFrame.eqFoot ax K v)
    have b := len_tri2 ax h9 K A (LFrame.eqFoot ax K v) (LFrame.eqFoot ax K u)
    rw [K.len_comm ax (LFrame.eqFoot ax K v) (LFrame.eqFoot ax K u)] at b
    rw [LFrame.eqFoot_len ax K hu huv] at a b
    rw [abs_le]
    constructor <;> linarith [a, b]
  have lipf : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |f u - f v| ≤ 2 * (v - u) := by
    intro u v hu huv
    have a := lip (A := C) hu huv
    have b := lip (A := E) hu huv
    rw [abs_le] at a b ⊢
    change -(2 * (v - u)) ≤ (_ - _) - (_ - _) ∧ (_ - _) - (_ - _) ≤ 2 * (v - u)
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have cont : ContinuousOn f (Set.Icc 0 R) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / 2, half_pos hε, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    rcases _root_.le_total a b with h | h
    · have := lipf ha.1 h
      rw [abs_sub_comm, abs_of_nonneg (by linarith [h])] at hab
      linarith [this, hab]
    · have := lipf hb.1 h
      rw [abs_of_nonneg (by linarith [h])] at hab
      rw [abs_sub_comm]
      linarith [this, hab]
  have f0 : f 0 < 0 := by
    change K.len ax C (LFrame.eqFoot ax K 0) - K.len ax E (LFrame.eqFoot ax K 0) < 0
    rw [v0, K.len_comm ax C, K.len_comm ax E]
    change K.len ax B C - K.len ax B E < 0
    linarith [hK]
  have f1 : 0 < f R := by
    change 0 < K.len ax C (LFrame.eqFoot ax K R) - K.len ax E (LFrame.eqFoot ax K R)
    rw [vE, K.len_self ax]
    linarith [K.len_pos ax hCE]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc R0 cont ⟨f0.le, f1.le⟩
  have b := V_bet ax K (_root_.le_refl 0) hu.1 hu.2
  rw [v0, vE] at b
  have e' : K.len ax C (LFrame.eqFoot ax K u) = K.len ax E (LFrame.eqFoot ax K u) := by
    change K.len ax C (LFrame.eqFoot ax K u) - K.len ax E (LFrame.eqFoot ax K u) = 0 at e
    linarith [e]
  refine ⟨LFrame.eqFoot ax K u, b, fun k => ?_, fun k => ?_, ?_⟩
  · rw [k, K.len_comm ax C, K.len_comm ax E] at e'
    linarith [hK, e']
  · rw [k, K.len_self ax] at e'
    linarith [K.len_pos ax hCE, e']
  · exact (by have := (K.cong_iff_len_eq ax).2 e'; cg ax this)

include t in
/-- **The heart of Fig. 18.**  Let bn ≏ cp, let bq (on c's side) make with bn the angle θ < abn, and
let 2x be the length for which the perpendicular to bq at the distance x from b is parallel to bn.
On bq take g with bg = 2x.  Then g is the image of b in that perpendicular, so g corresponds to b,
hence to c (§10); a point d of bg with dc = dg makes with cp the same angle θ. -/
theorem fig18 (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {B N C P' Q : P} (c : G.Corr C P' B N) {x : ℝ} (hx : 0 < x) (nQ : ¬ G.Col B Q N)
    (os : G.OS B N Q C) (qa : ang ax Φ N B Q < 1)
    (ex : Real.cosh x * Real.sin (Real.pi / 2 * ang ax Φ N B Q) = 1)
    (lt : ang ax Φ N B Q < ang ax Φ N B C) (hBC : l B C / i < 2 * x) (F : G.Frame)
    (hF : ∀ {X Y Z W : P}, l X Y / i < l Z W / i → F.len ax X Y < F.len ax Z W) :
    ∃ H E D, G.Out B H Q ∧ l B H / i = x ∧ G.Midpoint H B E ∧ G.Bet B D E ∧ D ≠ B ∧
      G.Cong D E D C ∧ ¬ G.Col B Q C ∧ ¬ G.Col C P' D ∧ ang ax Φ D C P' = ang ax Φ N B Q := by
  have hBQ := (ncne ax nQ).1
  have hBN := (ncne ax nQ).2.1
  have nNQ : ¬ G.Col B N Q := fun k => nQ (by cp ax k)
  have nNC : ¬ G.Col B N C := by obtain ⟨_, -, u⟩ := os; exact u.1
  -- h, and the perpendicular hw
  obtain ⟨H0, oH, lH⟩ := t.lay hBQ hx
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have nH : ¬ G.Col H0 B N := fun k => nQ (c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) (by cp ax k))
  obtain ⟨W, pW, oW⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nH
  have nW : ¬ G.Col H0 B W := by obtain ⟨_, -, u⟩ := oW; exact u.1
  have hHW := (ncne ax nW).2.1
  have aH := ang_out ax Φ (X := N) (Y := B) (Z := Q) (X' := N) (Z' := H0) nNQ (orefl ax hBN.symm) oH
  have parH : G.BolyaiPar B N H0 W := by
    refine par_of_sin ax h9 Φ t hS (fun k => nW (by cp ax k)) pW
      (os_swap ax.h3 ax.h4 ax.h6 ax.h7 oW) (by rw [← aH]; exact qa) ?_
    rw [← aH]
    have : l B H0 / i = x := lH
    rw [this]; exact ex
  -- the reflection in hw
  have pWB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW
  obtain ⟨E, mE⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H0 B
  have self : ∀ {X : P}, G.Col H0 W X → G.ReflectL H0 W X X := fun {X} k =>
    ⟨X, k, ⟨betr ax _ _, cong_refl ax.h1 ax.h2 _ _⟩, fun _ _ => cong_refl ax.h1 ax.h2 _ _⟩
  have rB : G.ReflectL H0 W B E := ⟨H0, cll ax _ _, mE, fun U k => by
    obtain ⟨E1, m1, c1⟩ := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pWB hHW.symm k
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m1 mE] at c1
    exact c1⟩
  have rE : G.ReflectL H0 W E B := reflectL_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 rB
  obtain ⟨N2, rN⟩ := reflectL_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 H0 W N
  have parE := reflectL_bolyai_par ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHW rB rN (self (cll ax _ _)) (self (crr ax _ _)) parH
  have hBE : B ≠ E := fun k => oH.1 (by rw [← k] at mE; exact (ax.h6 _ _ mE.1).symm)
  have cBE : G.Col B E H0 := by cb ax mE.1
  have cQE : G.Col B Q E := c3 ax oH.1.symm (cll ax _ _) (by cp ax cH) (by cb ax mE.1)
  have oE : G.Out B E Q := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm (obet ax mE.1 oH.1)) oH
  have k1 := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHW rB rN
  have k2 := l10_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHW rN rE
  have nNE : ¬ G.Col B N E := fun k => nQ (c3 ax hBE (cll ax _ _) (by cp ax cQE) (by cp ax k))
  have nE2 : ¬ G.Col E N2 B := fun k => nNE (col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k
    ⟨by cg ax k1, ax.h1 _ _, by cg ax k2⟩)
  have a2 := ang_cong ax Φ (X := N) (Y := B) (Z := E) (X' := N2) (Y' := E) (Z' := B) nNE k1
    (ax.h1 _ _) k2
  have aE := ang_out ax Φ (X := N) (Y := B) (Z := Q) (X' := N) (Z' := E) nNQ (orefl ax hBN.symm) oE
  have corE : G.Corr E N2 B N := ⟨bolyai_7 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 parE parH nE2,
    (Φ.conga_iff_ameas_eq ax h9 (fun k => nE2 (by cp ax k)) (fun k => nNE (by cp ax k))).2 (by
      have e1 := ang_comm ax Φ (X := B) (Y := E) (Z := N2) (fun k => nE2 (by cp ax k))
      have e2 := ang_comm ax Φ (X := E) (Y := B) (Z := N) (fun k => nNE (by cp ax k))
      simp only [ang] at *
      linarith [e1, e2, a2])⟩
  have lE : l B E / i = 2 * x := by
    have u1 : l B E / i = l B H0 / i + l H0 E / i := t.add mE.1
    have u2 : l B H0 / i = l H0 E / i := t.cong mE.2
    have u3 : l B H0 / i = x := lH
    linarith [u1, u2, u3]
  have hEC : E ≠ C := fun k => by rw [← k, lE] at hBC; exact lt_irrefl _ hBC
  have nk : ¬ G.Col E N2 C := fun k => hEC (corr_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 corE c k)
  -- §10: g corresponds to c
  obtain ⟨par2, cg2⟩ := h10 corE c nk
  obtain ⟨n1, o1⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 par2
  have n2 : ¬ G.Col C E P' := by obtain ⟨_, -, u⟩ := o1; exact u.1
  have kap : ang ax Φ C E N2 = ang ax Φ E C P' :=
    Φ.ameas_conga ax (fun k => n1 (by cp ax k)) cg2
  have ksum := par_sum_lt ax h9 Φ hS par2
  -- c and the parallel at g are on different sides of bg
  obtain ⟨-, nQC, inQ⟩ := ang_between ax h9 Φ (O := B) (H := N) (N := Q) (R := C) nNQ nNC os lt
  have ts1 := inangle_ts ax.h3 ax.h4 ax.h6 ax.h7 (fun k => nQ (by exact k)) nQC inQ
  have osW : G.OS B E W N := os_sameline ax oH.1 hBE (crr ax _ _) (by cp ax cBE) (os_symm oW)
  have osW2 := reflectL_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hHW rB rE (self (crr ax _ _)) rN osW
  have osN : G.OS B E N N2 := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm osW) (os_swap ax.h3 ax.h4 ax.h6 ax.h7 osW2)
  have ts2 : G.TS B E N C := ts_sub ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hBE (cll ax _ _) (by
    exact (c3 ax hBQ (cll ax _ _) cQE (crr ax _ _))) hBQ ts1
  obtain ⟨nCB, nN2, T, cT, bT⟩ := ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ts2 osN)
  have nCEN : ¬ G.Col E C N2 := fun k => nk (by cp ax k)
  have hTC : T ≠ C := fun k => nCB (by rw [← k]; exact cT)
  have hTN : T ≠ N2 := fun k => nN2 (by rw [← k]; exact cT)
  have hTE : T ≠ E := fun k => nCEN (by rw [k] at bT; cb ax bT)
  have sp := ang_split ax h9 Φ nCEN bT hTC hTN
  have nTN : ¬ G.Col E T N2 := fun k => nCEN (c3 ax hTN (by cp ax k) (by cb ax bT) (crr ax _ _))
  have nTC : ¬ G.Col E C T := fun k => nCEN (c3 ax hTC (by cp ax k) (crr ax _ _) (by cb ax bT))
  have q1 := Φ.ameas_pos ax h9 (A := C) (B := E) (C := T) nTC
  have aEN : ang ax Φ B E N2 = ang ax Φ N B Q := by
    have e1 := ang_comm ax Φ (X := B) (Y := E) (Z := N2) (fun k => nE2 (by cp ax k))
    linarith [e1, a2, aE]
  -- the crossing point t is on the ray gb
  have oT : G.Out E T B := by
    refine ⟨hTE, hBE, ?_⟩
    rcases cT with k | k | k
    · exfalso
      have s := Φ.ameas_supp ax h9 (A := B) (B := E) (C := N2) (D := T) (fun k => nE2 (by cp ax k))
        k hTE
      have e1 := ang_comm ax Φ (X := T) (Y := E) (Z := N2) nTN
      simp only [ang] at *
      linarith [s, e1, aEN, sp, q1, kap, ksum, qa]
    · exact Or.inl k
    · exact Or.inr (bs ax k)
  -- the point d
  obtain ⟨D, bD, hDB, hDE, eD⟩ := equidistant ax h9 (F := F) hBE hEC.symm (hF (by rw [lE]; exact hBC))
  have oD : G.Out E D B := obet ax (bs ax bD) hDE
  have oTD := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oT (out_symm oD)
  have cD : G.Col B E D := by cb ax bD
  have nCED : ¬ G.Col E C D := fun k => nCB (c3 ax hDE.symm (by cp ax cD) (cll ax _ _) (by cp ax k))
  have a3 := ang_out ax Φ (X := C) (Y := E) (Z := T) (X' := C) (Z' := D) nTC (orefl ax hEC.symm)
    (out_symm oTD)
  have a4 := ang_out ax Φ (X := T) (Y := E) (Z := N2) (X' := B) (Z' := N2) nTN (out_symm oT)
    (orefl ax (ncne ax nTN).2.1.symm)
  have a5 := ang_cong ax Φ (X := C) (Y := E) (Z := D) (X' := E) (Y' := C) (Z' := D) nCED
    (ax.h1 _ _) (by cg ax eD) (by cg ax eD)
  -- d is in the angle between cg and cp
  have nCT : ¬ G.Col C E T := fun k => nTC (by cp ax k)
  have o2 : G.OS C E T N2 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCT) (cll ax _ _) (obet ax bT hTC)
  have o3 : G.OS C E T D := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nCT) (crr ax _ _) oTD
  have o4 : G.OS C E D P' := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm o3) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o2 o1)
  obtain ⟨fin, nDP, -⟩ := ang_between ax h9 Φ (O := C) (H := E) (N := D) (R := P')
    (fun k => nCED (by cp ax k)) n2 o4 (by
      have q2 := Φ.ameas_pos ax h9 (A := T) (B := E) (C := N2) nTN
      simp only [ang] at *
      linarith [q2, sp, kap, a3, a5])
  exact ⟨H0, E, D, oH, lH, mE, bD, hDB, by exact eD, nQC, fun k => nDP (by cp ax k),
    by linarith [fin, kap, sp, a3, a4, a5, aEN]⟩

omit h9 in
include t in
/-- The lengths d order the segments as every frame does. -/
theorem trig_len_lt (F : G.Frame) {X Y Z W : P} (h : l X Y / i < l Z W / i) :
    F.len ax X Y < F.len ax Z W := by
  by_contra hc
  obtain ⟨V, bV, eV⟩ := F.le_of_len_le ax (not_lt.1 hc)
  have e1 : l Z W / i = l X V / i := t.cong eV
  have e2 : l X Y / i = l X V / i + l V Y / i := t.add bV
  by_cases hV : V = Y
  · rw [hV] at e1; linarith [h, e1]
  · have : 0 < l V Y / i := t.pos hV
    linarith [h, e1, e2, this]

include t in
/-- **The construction of §35**, in a plane that is an S: from b, n, q with nbq acute, ruler and
compass give h on the ray bq and o with ho ⊥ bq and ho ∥ bn. -/
theorem plane35 (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {B0 N0 Q0 : P} (n : ¬ G.Col B0 Q0 N0) (ac : G.Acute N0 B0 Q0) :
    ∃ H O, RC G {B0, N0, Q0} H ∧ RC G {B0, N0, Q0} O ∧ G.Out B0 H Q0 ∧ G.Per B0 H O ∧ O ≠ H ∧
      G.BolyaiPar H O B0 N0 ∧
      Real.cosh (l B0 H / i) * Real.sin (Real.pi / 2 * ang ax Φ N0 B0 Q0) = 1 := by
  have pi0 := Real.pi_pos
  have rB : RC G {B0, N0, Q0} B0 := .given (by simp)
  have rN : RC G {B0, N0, Q0} N0 := .given (by simp)
  have rQ : RC G {B0, N0, Q0} Q0 := .given (by simp)
  have hBQ := (ncne ax n).1
  have hBN := (ncne ax n).2.1
  -- the angle in a right triangle b₀fn₀
  obtain ⟨X, oX, cX, pX, -⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 n ac (orefl ax hBN.symm)
  have rX := rc_foot ax h9 rB rQ hBQ rN cX pX
  have nX : ¬ G.Col B0 X N0 := fun k => n (c3 ax oX.1.symm (cll ax _ _) (by cp ax cX) k)
  have pX' : G.Per B0 X N0 := pX B0 (cll ax _ _)
  have rr := right_range ax h9 Φ hS nX pX'
  set θ := ang ax Φ N0 B0 X with hθ
  have θ1 : θ < 1 := by linarith [rr.2.1, rr.2.2]
  have aX := ang_out ax Φ (X := N0) (Y := B0) (Z := X) (X' := N0) (Z' := Q0)
    (fun k => nX (by cp ax k)) (orefl ax hBN.symm) (out_symm oX)
  have a0 : 0 < Real.pi / 2 * θ := mul_pos (half_pos pi0) rr.1
  have a1 : Real.pi / 2 * θ < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_left θ1 (half_pos pi0); linarith [this]
  have s0 := Real.sin_pos_of_mem_Ioo (x := Real.pi / 2 * θ) ⟨a0, by linarith [a1, pi0]⟩
  have s1 : Real.sin (Real.pi / 2 * θ) < 1 := by
    have := Real.strictMonoOn_sin ⟨by linarith [a0, pi0], a1.le⟩ ⟨by linarith [pi0], le_rfl⟩ a1
    rwa [Real.sin_pi_div_two] at this
  obtain ⟨x, x0, ex⟩ := cosh_surj (show 1 < 1 / Real.sin (Real.pi / 2 * θ) by
    rw [one_lt_div s0]; exact s1)
  have ex' : Real.cosh x * Real.sin (Real.pi / 2 * θ) = 1 := by rw [ex, one_div, inv_mul_cancel₀ s0.ne']
  -- a small segment b₀b, by halving
  have halv : ∀ k : ℕ, ∃ B, RC G {B0, N0, Q0} B ∧ G.Out B0 B Q0 ∧
      l B0 B / i * 2 ^ k = l B0 Q0 / i := by
    intro k
    induction k with
    | zero => exact ⟨Q0, rQ, orefl ax hBQ.symm, by simp⟩
    | succ k ih =>
      obtain ⟨B, r, o, e⟩ := ih
      obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 B0 B
      have hM : M ≠ B0 := fun h => o.1 (by
        rw [h] at mM; exact (ax.h3 _ _ _ (by cg ax (mM.2))).symm)
      refine ⟨M, rc_mid ax h9 rB r mM, out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (obet ax mM.1 hM) o, ?_⟩
      have u1 : l B0 B / i = l B0 M / i + l M B / i := t.add mM.1
      have u2 : l B0 M / i = l M B / i := t.cong mM.2
      rw [pow_succ, ← e]
      rw [u1, ← u2]; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (l B0 Q0 / i / x)
  obtain ⟨B, rBk, oB, eB⟩ := halv k
  have hBx : l B0 B / i < x := by
    rw [div_lt_iff₀ x0] at hk
    have p2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self.le
    have p3 := mul_le_mul_of_nonneg_right p2 x0.le
    by_contra hc
    have p4 := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show (0:ℝ) ≤ 2 ^ k by positivity)
    linarith [p3, p4, hk, eB]
  -- the axis b₀m, and c, the image of b
  obtain ⟨M, rM, nM, pM⟩ := rc_perp ax h9 rB rBk oB.1.symm
  have hBM := (ncne ax nM).2.1
  obtain ⟨C, mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B0 B
  have rC := rc_reflect ax rBk rB mC
  have hC0 : C ≠ B0 := half_ne ax mC oB.1
  have cC : G.Col B0 B C := by cb ax mC.1
  have nMC : ¬ G.Col B0 C M := fun k => nM (c3 ax hC0.symm (cll ax _ _) (by cp ax cC) k)
  have pMB := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM
  have pMC : G.Per M B0 C := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pM oB.1 cC)
  -- the parallels bn and cp to b₀m, by §34
  obtain ⟨N, rN', parN, acN, eN⟩ := core34 ax h9 Φ t hS rM rB rBk (fun k => nM (by cp ax k)) pMB
    hBM (cll ax _ _)
  obtain ⟨P', rP', parP, acP, eP⟩ := core34 ax h9 Φ t hS rM rB rC (fun k => nMC (by cp ax k)) pMC
    hBM (cll ax _ _)
  -- the angles at b and c are equal, and larger than θ
  obtain ⟨nBN, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 parN
  obtain ⟨nCP, -⟩ := bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 parP
  have lBC0 : l C B0 / i = l B B0 / i := t.cong (by cg ax (mC.2))
  have lBB : l B B0 / i = l B0 B / i := t.cong (ax.h1 _ _)
  have p0 : 0 < l B B0 / i := t.pos oB.1
  have cc := Real.cosh_pos (l B B0 / i)
  rw [lBC0, ← eN] at eP
  have sPN := mul_left_cancel₀ cc.ne' eP
  have qN := Φ.ameas_pos ax h9 (A := N) (B := B) (C := B0) (fun k => nBN (by cp ax k))
  have qP := Φ.ameas_pos ax h9 (A := P') (B := C) (C := B0) (fun k => nCP (by cp ax k))
  have rg : ∀ {w : ℝ}, 0 < w → w < 1 →
      Real.pi / 2 * w ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun {w} w0 w1 => by
    have u1 := mul_pos (half_pos pi0) w0
    have u2 := mul_lt_mul_of_pos_left w1 (half_pos pi0)
    exact ⟨by linarith [u1, pi0], by linarith [u2]⟩
  have aPN : ang ax Φ P' C B0 = ang ax Φ N B B0 :=
    mul_left_cancel₀ (half_pos pi0).ne' (Real.injOn_sin (rg qP acP) (rg qN acN) sPN)
  have aBig : θ < ang ax Φ N B B0 := by
    have ch : Real.cosh (l B B0 / i) < Real.cosh x := by
      have hlt : l B B0 / i < x := by rw [lBB]; exact hBx
      exact lt_of_le_of_ne (LFrame.cosh_mono_pos p0.le hlt.le) (fun e => hlt.ne (cosh_inj p0 x0 e))
    have sn := (Real.strictMonoOn_sin.lt_iff_lt (rg rr.1 θ1) (rg qN acN)).1 (by
      have u1 := mul_lt_mul_of_pos_right ch s0
      rw [ex', ← eN] at u1
      exact lt_of_mul_lt_mul_left u1 cc.le)
    exact lt_of_mul_lt_mul_left sn (half_pos pi0).le
  -- cp ≏ bn
  have hBC : B ≠ C := fun k => oB.1 (by rw [← k] at mC; exact ax.h6 _ _ mC.1)
  have cBC : G.Col B C B0 := by cb ax mC.1
  have nBC : ¬ G.Col B N C := fun k => nBN (c3 ax hBC cBC (cll ax _ _) (by cp ax k))
  have nCPB : ¬ G.Col C P' B := fun k => nCP (c3 ax hBC cBC (crr ax _ _) (by cp ax k))
  have o1 : G.Out B B0 C := obet ax mC.1 oB.1.symm
  have o2 : G.Out C B0 B := obet ax (bs ax mC.1) hC0.symm
  have a1' := ang_out ax Φ (X := N) (Y := B) (Z := B0) (X' := N) (Z' := C) (fun k => nBN (by cp ax k))
    (orefl ax (ncne ax nBN).2.2.symm) (out_symm o1)
  have a2' := ang_out ax Φ (X := P') (Y := C) (Z := B0) (X' := P') (Z' := B) (fun k => nCP (by cp ax k))
    (orefl ax (ncne ax nCP).2.2.symm) (out_symm o2)
  have cor : G.Corr C P' B N := ⟨bolyai_7 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 parP parN nCPB,
    (Φ.conga_iff_ameas_eq ax h9 (fun k => nCPB (by cp ax k)) (fun k => nBC (by cp ax k))).2 (by
      have e1 := ang_comm ax Φ (X := B) (Y := C) (Z := P') (fun k => nCPB (by cp ax k))
      have e2 := ang_comm ax Φ (X := C) (Y := B) (Z := N) (fun k => nBC (by cp ax k))
      simp only [ang] at *
      linarith [e1, e2, a1', a2', aPN])⟩
  -- the angle θ at bn, on c's side
  obtain ⟨Q1, rQ1, oQ1, aQ1⟩ := rc_copy ax h9 Φ rN rB rX nX pX' rBk rN' nBC
  have nQ1 : ¬ G.Col B N Q1 := by obtain ⟨_, u, -⟩ := oQ1; exact u.1
  have aQ1' : ang ax Φ N B Q1 = θ := by
    rw [ang_comm ax Φ (X := N) (Y := B) (Z := Q1) nQ1]; exact aQ1
  have two : l B C / i < 2 * x := by
    have u1 : l B C / i = l B B0 / i + l B0 C / i := t.add mC.1
    have u2 : l B0 C / i = l C B0 / i := t.cong (ax.h1 _ _)
    linarith [u1, u2, lBC0, lBB, hBx]
  obtain ⟨Q', bQ', hQ'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 Q0 B0
  let F : G.Frame := ⟨Q', B0, Q0, bs ax bQ', hQ'.symm, hBQ⟩
  obtain ⟨H1, E, D, oH1, lH1, mH1, bD, hDB, eD, nQC, nPD, aD⟩ := fig18 ax h9 Φ t hS h10 cor x0
    (fun k => nQ1 (by cp ax k)) oQ1 (by rw [aQ1']; exact θ1) (by rw [aQ1']; exact ex')
    (by rw [aQ1', ← a1']; exact aBig) two F (trig_len_lt ax Φ t F)
  -- the same angle at cp; the two rays meet in d
  obtain ⟨D1, rD1, oD1, aD1⟩ := rc_copy ax h9 Φ rN rB rX nX pX' rC rP' nPD
  have nD1 : ¬ G.Col C P' D1 := by obtain ⟨_, u, -⟩ := oD1; exact u.1
  have oCD := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ((Φ.conga_iff_ameas_eq ax h9 nD1 nPD).2 (by
    have e1 := ang_comm ax Φ (X := P') (Y := C) (Z := D1) nD1
    have e2 := ang_comm ax Φ (X := P') (Y := C) (Z := D) nPD
    simp only [ang] at *
    linarith [e1, e2, aD1, aD, aQ1'])) oD1
  have cH1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH1
  have hBQ1 := (ncne ax nQ1).2.1
  have cE : G.Col B Q1 E := c3 ax oH1.1.symm (cll ax _ _) (by cp ax cH1) (by cb ax mH1.1)
  have hBE : B ≠ E := fun k => hDB (by rw [← k] at bD; exact (ax.h6 _ _ bD).symm)
  have cD : G.Col B Q1 D := c3 ax hBE (cll ax _ _) (by cp ax cE) (by cb ax bD)
  have rD : RC G {B0, N0, Q0} D := .ll rBk rQ1 rC rD1 hBQ1 (ncne ax nD1).2.1 (fun k => nQC k.1) cD
    (col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oCD)
  -- g with dg ≡ dc, and h, the midpoint of bg
  have rE : RC G {B0, N0, Q0} E := .lc rBk rQ1 rD rD rC hBQ1 cE eD
  have rH1 := rc_mid ax h9 rBk rE mH1
  -- the length bh, laid off on the given side
  obtain ⟨H, oH, eH⟩ := LFrame.ray_pt ax hBQ.symm oH1.1.symm
  have cH := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH
  have rH : RC G {B0, N0, Q0} H := .lc rB rQ rB rBk rH1 hBQ (by cp ax cH) eH
  have nHN : ¬ G.Col H B0 N0 := fun k => n (c3 ax oH.1.symm (cll ax _ _) cH (by cp ax k))
  obtain ⟨W0, pW0, oW0⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nHN
  have nW0 : ¬ G.Col H B0 W0 := by obtain ⟨_, -, u⟩ := oW0; exact u.1
  have hW0 := (ncne ax nW0).2.1.symm
  obtain ⟨O, oO, eO⟩ := LFrame.ray_pt ax hW0 oH.1.symm
  have cO := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO
  have pO : G.Per B0 H O := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW0) hW0 (by cp ax cO))
  have rO := rc_perp_pt ax h9 rH rB oH.1 rB rH pO eO
  have osO : G.OS H B0 N0 O := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oW0 (cll ax _ _) (out_symm oO)
  have nO : ¬ G.Col H B0 O := by obtain ⟨_, -, u⟩ := osO; exact u.1
  have aH := ang_out ax Φ (X := N0) (Y := B0) (Z := Q0) (X' := N0) (Z' := H) (fun k => n (by cp ax k))
    (orefl ax hBN.symm) oH
  have lH : l B0 H / i = x := (t.cong eH).trans lH1
  have par := par_of_sin ax h9 Φ t hS (fun k => nO (by cp ax k)) pO
    (os_swap ax.h3 ax.h4 ax.h6 ax.h7 osO) (by rw [← aH, ← aX]; exact θ1)
    (by rw [← aH, ← aX, lH]; exact ex')
  exact ⟨H, O, rH, rO, oH, pO, oO.1,
    bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 par,
    by rw [← aX, lH]; exact ex'⟩

end Perp35

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax

include hup hn in
/-- §10 in a plane of space: points corresponding to a third one correspond to each other. -/
theorem plane_corr {P0 Q0 : P} (hPQ : P0 ≠ Q0) {a m b n c q : {X : P // G.Cong X P0 X Q0}}
    (h : (G.planeG P0 Q0).Corr b n a m) (h' : (G.planeG P0 Q0).Corr c q a m)
    (k : ¬ (G.planeG P0 Q0).Col b n c) : (G.planeG P0 Q0).Corr b n c q := by
  have up : ∀ {A M B N : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      G.Corr B.1 N.1 A.1 M.1 := fun h => ⟨par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 h.2⟩
  have r := bolyai_10 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn (up h) (up h') k
  exact ⟨par_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 r.1, (conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 r.2⟩

/-- **Bolyai, Appendix §35**: in S, "ducetur recta ad ∠li acuti crus unum ⊥ris, quae ad alterum |||
sit".  In every plane of S, from b, n, q with the angle nbq acute, ruler and compass give a point h
of the ray bq and a point o such that ho ⊥ bq and ho ∥ bn.  Hypotheses as in §31. -/
theorem bolyai_35 (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V)
    {P0 Q0 : P} (hPQ : P0 ≠ Q0) {b n q : {X : P // G.Cong X P0 X Q0}}
    (nb : ¬ (G.planeG P0 Q0).Col b q n) (ac : (G.planeG P0 Q0).Acute n b q) :
    ∃ h o, RC (G.planeG P0 Q0) {b, n, q} h ∧ RC (G.planeG P0 Q0) {b, n, q} o ∧
      (G.planeG P0 Q0).Out b h q ∧ (G.planeG P0 Q0).Per b h o ∧ o ≠ h ∧
      (G.planeG P0 Q0).BolyaiPar h o b n := by
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nb
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨i, hi, -, h31⟩ := L.bolyai_31 ax hup hn hS hArc hcb hsb
  obtain ⟨h, o, r1, r2, r3, r4, r5, r6, -⟩ := plane35 axT h9 Φ
    (L.plane_trig ax hup hn axT h9 Φ hi h31) (plane_S ax hup hn hS hPQ nb)
    (fun h h' k => plane_corr ax hup hn hPQ h h' k) nb ac
  exact ⟨h, o, r1, r2, r3, r4, r5, r6⟩

end LFrame

/-! ### The circle squared with ruler and compass -/

section Quad

/-- What is constructed from constructed points is constructed. -/
theorem rc_trans {S S' : Set P} (h : ∀ Y ∈ S', RC G S Y) {X : P} (r : RC G S' X) : RC G S X := by
  induction r with
  | given k => exact h _ k
  | ll _ _ _ _ n1 n2 n3 c1 c2 a b c d => exact .ll a b c d n1 n2 n3 c1 c2
  | lc _ _ _ _ _ n1 c1 e a b c d f => exact .lc a b c d f n1 c1 e
  | cc _ _ _ _ _ _ n1 e1 e2 a b c d f g => exact .cc a b c d f g n1 e1 e2

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {S : Set P}
include ax

/-- A constructed length, laid off on a constructed ray. -/
theorem rc_ray {O A U V : P} (o : RC G S O) (a : RC G S A) (u : RC G S U) (v : RC G S V)
    (hOA : O ≠ A) (hUV : U ≠ V) : ∃ X, RC G S X ∧ G.Out O X A ∧ G.Cong O X U V := by
  obtain ⟨X, oX, eX⟩ := LFrame.ray_pt ax hOA.symm hUV
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  exact ⟨X, .lc o a o u v hOA (by cp ax cX) eX, oX, eX⟩

include h9

/-- **Euclid I.9**: the bisector of the angle eow, oe ≡ ow, with the right triangle ome. -/
theorem rc_half (hS : G.SPar) {O E W : P} (e : RC G S E) (w : RC G S W) (n : ¬ G.Col E O W)
    (c : G.Cong O E O W) : ∃ M, RC G S M ∧ ¬ G.Col O M E ∧ G.Per O M E ∧
      ang ax Φ E O W = 2 * ang ax Φ E O M := by
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 E W
  have hEW := (ncne ax n).2.1
  have hME : M ≠ E := fun e => hEW (by rw [e] at mM; exact ax.h3 _ _ _ (by cg ax (mM.2)))
  have nM : ¬ G.Col O M E := fun k => n (c3 ax hME.symm (cll ax _ _) (by cp ax k) (by cb ax mM.1))
  obtain ⟨-, a, -⟩ := iso_of_right ax h9 Φ (defect_isArea ax h9 Φ hS) nM mM c
  exact ⟨M, rc_mid ax h9 e w mM, nM, ⟨W, mM, c⟩, a⟩

include t in
/-- §35 as a construction of lengths: from a right triangle with the angle θ at y, a length u with
cosh u · sin θ = 1. -/
theorem rc_par_len (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {X Y F : P} (x : RC G S X) (y : RC G S Y) (f : RC G S F) (n : ¬ G.Col Y F X)
    (p : G.Per Y F X) : ∃ U V, RC G S U ∧ RC G S V ∧ U ≠ V ∧
      Real.cosh (l U V / i) * Real.sin (Real.pi / 2 * ang ax Φ X Y F) = 1 := by
  have rr := right_range ax h9 Φ hS n p
  have ac := acute_of_ang ax Φ h9 (A := X) (B := Y) (C := F) (fun k => n (by cp ax k))
    (by linarith [rr.2.1, rr.2.2])
  obtain ⟨H0, O, rH, -, oH, -, -, -, e⟩ := plane35 ax h9 Φ t hS h10 n ac
  refine ⟨Y, H0, y, rc_trans (fun Z hZ => ?_) rH, oH.1.symm, e⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
  rcases hZ with k | k | k
  · rw [k]; exact y
  · rw [k]; exact x
  · rw [k]; exact f

include t in
/-- A right triangle from its leg pq and its hypotenuse uv. -/
theorem rc_hyp_leg {O E U V X Y : P} (o : RC G S O) (e : RC G S E) (u : RC G S U) (v : RC G S V)
    (x : RC G S X) (y : RC G S Y) (hOE : O ≠ E) (hXY : X ≠ Y)
    (h : l X Y / i < l U V / i) : ∃ K Z, RC G S K ∧ RC G S Z ∧ ¬ G.Col K O Z ∧ G.Per K O Z ∧
      G.Cong O K X Y ∧ G.Cong K Z U V := by
  obtain ⟨K, k, oK, eK⟩ := rc_ray ax o e x y hOE hXY
  obtain ⟨W, w, nW, pW⟩ := rc_perp ax h9 o k oK.1.symm
  have hOW := (ncne ax nW).2.1
  obtain ⟨Q, bQ, hQ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 W O
  let F : G.Frame := ⟨Q, O, W, bs ax bQ, hQ.symm, hOW⟩
  have pK := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW
  have lt := trig_len_lt ax Φ t F h
  have e1 : F.len ax K O = F.len ax X Y := F.len_cong ax (by cg ax eK)
  obtain ⟨r, hr, er⟩ := foot_at ax h9 F (A := K) (fun U k => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK hOW.symm k)
    (R := F.len ax U V) (_root_.le_refl 0) (by
      rw [V_zero]; change F.len ax K O ≤ _; linarith [lt, e1])
  set Z := LFrame.eqFoot ax F r
  have cZ : G.Col O W Z := LFrame.eqFoot_col ax F r
  have eZ : G.Cong K Z U V := (F.cong_iff_len_eq ax).2 er
  have hZ : Z ≠ O := fun k => by
    rw [k] at er; linarith [lt, e1, er]
  refine ⟨K, Z, k, .lc o w k u v hOW cZ eZ, fun k => nW ?_, ?_, eK, eZ⟩
  · exact c3 ax hZ.symm (cll ax _ _) (by cp ax k) (by cp ax cZ)
  · exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK hOW.symm cZ)

/-- The angles R, ½R and ¼R, each in a right triangle, from two points. -/
theorem rc_angles (hS : G.SPar) {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) :
    ∃ W M1 M2, RC G S W ∧ RC G S M1 ∧ RC G S M2 ∧ ¬ G.Col O E W ∧ G.Per E O W ∧
      (¬ G.Col O M1 E ∧ G.Per O M1 E ∧ ang ax Φ E O M1 = 1 / 2) ∧
      ¬ G.Col O M2 E ∧ G.Per O M2 E ∧ ang ax Φ E O M2 = 1 / 4 := by
  obtain ⟨X, x, nX, pX⟩ := rc_perp ax h9 o e hOE
  have hOX := (ncne ax nX).2.1
  obtain ⟨W, w, oW, eW⟩ := rc_ray ax o x o e hOX hOE
  have cW := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oW
  have nW : ¬ G.Col E O W := fun k => nX (by
    have k' := c3 ax oW.1.symm (by cp ax k : G.Col O W E) (cll ax _ _) cW
    cp ax k')
  have pW : G.Per E O W := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX) hOX.symm (by cp ax cW))
  obtain ⟨M1, m1, n1, p1, a1⟩ := rc_half ax h9 Φ hS e w nW (by cg ax eW)
  have a0 := ang_right ax h9 Φ pW hOE.symm oW.1
  have a1' : ang ax Φ E O M1 = 1 / 2 := by linarith [a1, a0]
  have hOM := (ncne ax n1).1
  obtain ⟨E2, e2, oE, eE⟩ := rc_ray ax o m1 o e hOM hOE
  have cE := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oE
  have nE : ¬ G.Col E O E2 := fun k => n1 (c3 ax oE.1.symm (cll ax _ _) cE (by cp ax k))
  obtain ⟨M2, m2, n2, p2, a2⟩ := rc_half ax h9 Φ hS e e2 nE (by cg ax eE)
  have a3 := ang_out ax Φ (X := E) (Y := O) (Z := M1) (X' := E) (Z' := E2) (fun k => n1 (by cp ax k))
    (orefl ax hOE.symm) oE
  exact ⟨W, M1, M2, w, m1, m2, fun k => nW (by cp ax k), pW, ⟨n1, p1, a1'⟩, n2, p2,
    by linarith [a1', a2, a3]⟩

include t in
/-- **The triangle with the angles R, ½R, ¼R**, by ruler and compass.  §35 gives u for the angle ¼R
and v for ½R; the right triangle with the hypotenuse u and the leg v has the other leg a with
cosh a = cosh u : cosh v = cos ½R : sin ¼R, and this is the side between R and ¼R (§31, II). -/
theorem rc_triangle (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) :
    ∃ A B C, RC G S A ∧ RC G S B ∧ RC G S C ∧ ¬ G.Col A C B ∧ G.Per A C B ∧
      ang ax Φ B A C = 1 / 2 ∧ ang ax Φ A B C = 1 / 4 := by
  have pi0 := Real.pi_pos
  obtain ⟨-, M1, M2, -, m1, m2, -, -, ⟨n1, p1, a1⟩, n2, p2, a2⟩ := rc_angles ax h9 Φ hS o e hOE
  obtain ⟨X, Y, x, y, hXY, ev⟩ := rc_par_len ax h9 Φ t hS h10 e o m1 n1 p1
  obtain ⟨U, V, u, v, hUV, eu⟩ := rc_par_len ax h9 Φ t hS h10 e o m2 n2 p2
  rw [a1] at ev
  rw [a2] at eu
  have s4 := Real.sin_pos_of_mem_Ioo (x := Real.pi / 2 * (1 / 4)) ⟨by linarith [pi0], by linarith [pi0]⟩
  have s24 := Real.strictMonoOn_sin (a := Real.pi / 2 * (1 / 4)) (b := Real.pi / 2 * (1 / 2))
    ⟨by linarith [pi0], by linarith [pi0]⟩ ⟨by linarith [pi0], by linarith [pi0]⟩ (by linarith [pi0])
  have cX := Real.cosh_pos (l X Y / i)
  have lt : l X Y / i < l U V / i := by
    by_contra hc
    have k := LFrame.cosh_mono_pos (t.pos hUV).le (not_lt.1 hc)
    have k1 := mul_le_mul_of_nonneg_right k s4.le
    have k2 := mul_lt_mul_of_pos_left s24 cX
    linarith [k1, k2, ev, eu]
  obtain ⟨K, Z, k, z, nK, pK, eK, eZ⟩ := rc_hyp_leg ax h9 Φ t o e u v x y hOE hXY lt
  -- cosh (oz) sin ¼R = cos ½R
  have py := t.pyth nK pK
  have l1 : l K Z / i = l U V / i := t.cong eZ
  have l2 : l K O / i = l X Y / i := t.cong (by cg ax eK)
  simp only [l1, l2] at py
  have side : Real.cosh (l Z O / i) * Real.sin (Real.pi / 2 * (1 / 4)) =
      Real.sin (Real.pi / 2 * (1 / 2)) := by
    apply mul_left_cancel₀ cX.ne'
    rw [ev]
    rw [py] at eu
    linarith [eu]
  -- the triangle exists, and its side is oz
  obtain ⟨A0, B0, C0, n0, p0, ea, eg⟩ := right_angles ax h9 Φ t hS
    (show 0 < Real.pi / 4 by linarith [pi0]) (show Real.pi / 4 < 3 * Real.pi / 8 by linarith [pi0])
    (by linarith [pi0])
  obtain ⟨-, -, -, b4, -, -⟩ := sector ax h9 Φ t hS n0 p0 ea.symm eg.symm
  have h2 := (half_pos pi0).ne'
  have aA : ang ax Φ B0 A0 C0 = 1 / 2 := mul_left_cancel₀ h2 (by linarith [ea])
  have aB : ang ax Φ A0 B0 C0 = 1 / 4 := mul_left_cancel₀ h2 (by linarith [b4])
  have nB0 : ¬ G.Col B0 C0 A0 := fun k => n0 (by cp ax k)
  have pB0 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p0
  have i1 := trig_cos ax h9 Φ t hS n0 p0
  have i2 := trig_sin ax h9 Φ t hS nB0 pB0
  rw [aA] at i1
  rw [aB] at i2
  have l3 : l B0 A0 / i = l A0 B0 / i := t.cong (ax.h1 _ _)
  simp only [l3] at i2
  have sc := (trig_sinh_pos ax Φ t (ncne ax n0).2.1).ne'
  have side0 : Real.cosh (l B0 C0 / i) * Real.sin (Real.pi / 2 * (1 / 4)) =
      Real.sin (Real.pi / 2 * (1 / 2)) := by
    apply mul_right_cancel₀ sc
    rw [mul_assoc, ← i2, ← i1, ← Real.sin_pi_div_two_sub]
    congr 2; ring
  have hZO := (ncne ax nK).2.2.symm
  have eq : l Z O / i = l B0 C0 / i := cosh_inj (t.pos hZO) (t.pos (ncne ax n0).2.2.symm)
    (mul_right_cancel₀ s4.ne' (side.trans side0.symm))
  have cZ : G.Cong Z O B0 C0 := t.eq eq
  -- the angle ¼R at z, and a where its side meets the perpendicular
  obtain ⟨M, m, oM, aM⟩ := rc_copy ax h9 Φ e o m2 n2 p2 z o (N := K) (fun k => nK (by cp ax k))
  have hOK := (ncne ax nK).1.symm
  obtain ⟨A, oA, eA⟩ := LFrame.ray_pt ax hOK.symm (ncne ax n0).1.symm
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have nA : ¬ G.Col A O Z := fun k => nK (c3 ax oA.1.symm cA (cll ax _ _) (by cp ax k))
  have pA : G.Per A O Z := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK hOK.symm (by cp ax cA)
  have eAZ := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pA p0 (by cg ax eA) (by cg ax cZ)
  have a3 := ang_cong ax Φ (X := A) (Y := Z) (Z := O) (X' := A0) (Y' := B0) (Z' := C0)
    (fun k => nA (by cp ax k)) (by cg ax eAZ) cZ (by cg ax eA)
  have a4 := ang_cong ax Φ (X := Z) (Y := A) (Z := O) (X' := B0) (Y' := A0) (Z' := C0)
    (fun k => nA (by cp ax k)) eAZ (by cg ax eA) cZ
  have oAK : G.OS Z O K A := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nK (by cp ax k))) (crr ax _ _)
    (out_symm oA)
  have os1 : G.OS Z O A M := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oAK) (os_symm oM)
  have nM : ¬ G.Col Z O M := by obtain ⟨_, u, -⟩ := oM; exact u.1
  have oo := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ((Φ.conga_iff_ameas_eq ax h9 (fun k => nA (by cp ax k)) nM).2 (by
    have e1 := ang_comm ax Φ (X := O) (Y := Z) (Z := A) (fun k => nA (by cp ax k))
    have e2 := ang_comm ax Φ (X := O) (Y := Z) (Z := M) nM
    simp only [ang] at *
    linarith [e1, e2, a3, aM, a2, aB])) os1
  have rA : RC G S A := .ll z m o k (ncne ax nM).2.1 hOK (fun k => nM (by have := k.1; cp ax this))
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oo; cp ax this) (by cp ax cA)
  exact ⟨A, Z, O, rA, z, o, nA, pA, a4.trans aA, a3.trans aB⟩

include t in
/-- **The radius of the circle**, by ruler and compass: a length s with sinh ½s = ½.  With v for the
angle ½R (§35) sinh v = 1; the right triangle with two legs v has a hypotenuse w with cosh w = 2, so
the parallel of §34 at the distance w makes the angle ⅓R; and in the right triangle with the
hypotenuse v and the angle ⅓R the opposite leg is ½s. -/
theorem rc_radius (hS : G.SPar)
    (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
    {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) :
    ∃ U V, RC G S U ∧ RC G S V ∧ U ≠ V ∧ Real.sinh (l U V / i / 2) = 1 / 2 := by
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
  have pv := t.pos hXY
  have sv : Real.sinh (l X Y / i) = 1 := by
    have q := Real.cosh_sq (l X Y / i)
    have p := LFrame.sinh_pos_of_pos pv
    have : (Real.sinh (l X Y / i) - 1) * (Real.sinh (l X Y / i) + 1) = 0 := by linarith [q, cv]
    rcases mul_eq_zero.1 this with k | k <;> linarith [k, p]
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
  have s := trig_sin ax h9 Φ t hS nF pF'
  have l3 : l K B / i = l X Y / i := t.cong eB
  rw [← aF, s6] at s
  simp only [l3, sv] at s
  obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 F B
  have hBF := (ncne ax nF).2.2
  have hBB : B ≠ B' := fun k => hBF (by rw [← k] at mB; exact (ax.h6 _ _ mB.1).symm)
  refine ⟨B, B', b, rc_reflect ax b f mB, hBB, ?_⟩
  have u1 : l B B' / i = l B F / i + l F B' / i := t.add mB.1
  have u2 : l B F / i = l F B' / i := t.cong mB.2
  rw [show l B B' / i / 2 = l B F / i by linarith [u1, u2], s]
  norm_num

end Quad

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)

/-- sinh ½s = ½ says s = 2 log ½(1 + √5). -/
theorem golden {y : ℝ} (hy : 0 < y) (h : Real.sinh (y / 2) = 1 / 2) :
    y = 2 * Real.log ((1 + Real.sqrt 5) / 2) := by
  have s5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have s0 := Real.sqrt_nonneg 5
  have s1 : 1 < (1 + Real.sqrt 5) / 2 := by nlinarith [s5, s0]
  have f0 : 0 < (1 + Real.sqrt 5) / 2 := by linarith [s1]
  have g : Real.sinh (Real.log ((1 + Real.sqrt 5) / 2)) = 1 / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log f0]
    have k : ((1 + Real.sqrt 5) / 2)⁻¹ = (Real.sqrt 5 - 1) / 2 := by
      rw [inv_eq_of_mul_eq_one_right]
      linear_combination s5 / 4
    rw [k]; ring
  have hl := Real.log_pos s1
  rcases lt_trichotomy (y / 2) (Real.log ((1 + Real.sqrt 5) / 2)) with k | k | k
  · have := sinh_lt (half_pos hy) k
    rw [h, g] at this; exact absurd this (lt_irrefl _)
  · linarith [k]
  · have := sinh_lt hl k
    rw [h, g] at this; exact absurd this (lt_irrefl _)

include ax hup hn

/-- **The end of the Appendix: the circle squared with ruler and compass** ("circulus planus …
geometrice quadratus").  In every plane of S, from any two points o ≠ e, ruler and compass give
* a triangle abc with the angles acb = R, bac = ½R, abc = ¼R, and
* two points u, v,
such that eight triangles abc have together the area of the circle of radius uv: both are πi², i the
length of §30.  This holds for every area in which small right triangles are flat (§43), the area of
the circle being the number between its inscribed and circumscribed polygons (§32.IV).
The tools are §34 and §35; the way is not that of §36–§38.  Hypotheses as in §31. -/
theorem bolyai_quadrature (hS : G.SPar) (hArc : ∀ L' : G.LFrame, L'.ArcCont ax hup hn)
    (hcb : ∀ L' : G.LFrame, L'.ChordBound ax hup hn)
    (hsb : ∀ U V : P, SummitBound ax (L.amFrame ax) U V) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
        {o e : {X : P // G.Cong X P0 X Q0}}, o ≠ e →
        ∃ a b c u v, (RC (G.planeG P0 Q0) {o, e} a ∧ RC (G.planeG P0 Q0) {o, e} b ∧
            RC (G.planeG P0 Q0) {o, e} c ∧ RC (G.planeG P0 Q0) {o, e} u ∧
            RC (G.planeG P0 Q0) {o, e} v) ∧
          (¬ (G.planeG P0 Q0).Col a c b ∧ Φ.ameas axT a c b = 1 ∧ Φ.ameas axT b a c = 1 / 2 ∧
            Φ.ameas axT a b c = 1 / 4) ∧ u ≠ v ∧
          ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} →
              {X : P // G.Cong X P0 X Q0} → ℝ}, IsArea (G.planeG P0 Q0) μ →
            FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
            8 * μ a c b = Real.pi * i ^ 2 ∧
            DiscArea (G.planeG P0 Q0) (Φ.ameas axT) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1)
              ((L.amFrame ax).len ax u.1 v.1) (8 * μ a c b) := by
  obtain ⟨i, hi, hX, h31⟩ := L.bolyai_31 ax hup hn hS hArc hcb hsb
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {o e} hoe => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  have h10 : ∀ {A M B N C Q : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      (G.planeG P0 Q0).Corr C Q A M → ¬ (G.planeG P0 Q0).Col B N C →
      (G.planeG P0 Q0).Corr B N C Q := fun h h' k => plane_corr ax hup hn hPQ h h' k
  have ro : RC (G.planeG P0 Q0) {o, e} o := .given (by simp)
  have re : RC (G.planeG P0 Q0) {o, e} e := .given (by simp)
  obtain ⟨a, b, c, ra, rb, rc, n, p, aA, aB⟩ := rc_triangle axT h9 Φ t hT h10 ro re hoe
  obtain ⟨u, v, ru, rv, huv, s⟩ := rc_radius axT h9 Φ t hT h10 ro re hoe
  refine ⟨a, b, c, u, v, ⟨ra, rb, rc, ru, rv⟩,
    ⟨n, ang_right axT h9 Φ p (ncne axT n).1 (ncne axT n).2.2.symm, aA, aB⟩, huv, fun {μ} m hf => ?_⟩
  have ar := area_unit axT h9 Φ hi t hT m hf
  have D := (defect_right axT h9 Φ hT n p).1
  have cm := ang_comm axT Φ (X := c) (Y := a) (Z := b) n
  have eight : 8 * μ a c b = Real.pi * i ^ 2 := by
    rw [ar a c b, show defect axT Φ a c b = 1 / 4 by linarith [D, cm, aA, aB]]; ring
  have rad : (L.amFrame ax).len ax u.1 v.1 = 2 * i * Real.log ((1 + Real.sqrt 5) / 2) := by
    have := golden (t.pos huv) s
    rw [div_eq_iff hi.ne'] at this
    rw [this]; ring
  refine ⟨eight, ?_⟩
  rw [eight, rad]
  exact (circle_squared axT h9 Φ hi t ar hT).2

end LFrame

end Tarski
end Bolyai.Absolute

open Bolyai.Absolute.Tarski in
#print axioms apex
open Bolyai.Absolute.Tarski in
#print axioms rc_mid
open Bolyai.Absolute.Tarski in
#print axioms rc_foot
open Bolyai.Absolute.Tarski in
#print axioms par_of_sin
open Bolyai.Absolute.Tarski in
#print axioms fig12
open Bolyai.Absolute.Tarski in
#print axioms plane34
open Bolyai.Absolute.Tarski in
#print axioms LFrame.bolyai_34
open Bolyai.Absolute.Tarski in
#print axioms fig18
open Bolyai.Absolute.Tarski in
#print axioms LFrame.bolyai_35
open Bolyai.Absolute.Tarski in
#print axioms rc_triangle
open Bolyai.Absolute.Tarski in
#print axioms LFrame.bolyai_quadrature
