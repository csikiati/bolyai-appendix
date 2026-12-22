import Bolyai.Area

/-!
# Constructions with ruler and compass (Bolyai §34–§38)

**What is allowed** (`RC`): from given points, the common point of two lines, of a line and a
circle, of two circles; the lines pass through two constructed points, the circles have a
constructed centre and the distance of two constructed points as radius.

**Status.**  §34.
* `apex`, `rc_mid`, `rc_perp`, `rc_foot` (Euclid I.1, I.10, I.11, I.12) in absolute geometry; that
  the circles meet comes from Dedekind's axiom.
* `par_of_sin`: db ⊥ bn, and the ray dm at the angle z with sin z · cosh (db/i) = 1 is parallel
  to bn.
* `fig12`: the angle aob of Bolyai's Fig. 12 is that z.
* `LFrame.bolyai_34`: ruler and compass draw through d the parallel dm to an, whether Σ or S holds.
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
/-- **The construction of §34 in S**, from the foot b of d and another point a of the line. -/
theorem core34 (hS : G.SPar) {S : Set P} {A B D N : P} (ra : RC G S A) (rb : RC G S B)
    (rd : RC G S D) (n : ¬ G.Col A B D) (p : G.Per A B D) (hN : B ≠ N) (cN : G.Col A B N) :
    ∃ M, RC G S M ∧ G.BolyaiPar D M B N := by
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
  exact par_of_sin ax h9 Φ t hS nN pN (os_symm os2) (by rw [a5]; exact acO) (by rw [a5]; exact eqO)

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
    obtain ⟨M, rM, h⟩ := core34 ax h9 Φ t hS ra' rb rd n' p' hN cN'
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
