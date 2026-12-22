import Bolyai.Uniform

/-!
# Triangles on the sphere (§42, the end)

"Eodem modo demonstratur Δla in superficie sphaerica esse uti excessus summarum ∠lorum eorundem
supra 2R."  In absolute space, whether Σ or S holds.

* `IsAng`: the angle xyz of space, in right angles; `IsDih`: the angle of the planes oab, oac;
* `sphere_cos`: the law of cosines on the sphere, cos a = cos b cos c + sin b sin c cos α;
* `dih_add`, `dih_supp`, `dih_flat`: the angles of planes add up;
* `IsSphArea`: an area for the triangles of the sphere, by its properties;
* `lune_slide`, `lune_linear`: the lune between two great circles is as its angle;
* `sph_excess`: the three lunes of a triangle give its area, as the excess;
* `excess_pos`, `excess_area`: the excess is positive, and it is itself an area;
* `bolyai_42_sphere`: with p the circumference of the great circle, e the excess: Δ = ep² : 4π².
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### Angles of space, measured -/

section SpaceAngle

/-- **a is the angle xyz of space**, in right angles: its measure in a plane through x, y, z. -/
def IsAng (X Y Z : P) (a : ℝ) : Prop :=
  ∃ (P0 Q0 : P) (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) (x y z : {X : P // G.Cong X P0 X Q0}),
    x.1 = X ∧ y.1 = Y ∧ z.1 = Z ∧ a = ang axT Φ x y z

/-- The signed projection of x on the ray oy: ± f(ok) for the foot k of x on the line oy. -/
def IsPr (T : Tarski P) (f : P → P → ℝ) (O X Y : P) (r : ℝ) : Prop :=
  ∃ K, T.Col O Y K ∧ (∀ W, T.Col O Y W → T.Per W K X) ∧
    ((T.OnRay O Y K ∧ r = f O K) ∨ (T.Bet K O Y ∧ r = -f O K))

/-- **A length for projections**: in a triangle okx right at k, f(ok) = cos kox · f(ox).  In Σ it is the
length itself, in S the hyperbolic tangent. -/
structure PrLen (G : Tarski P) (f : P → P → ℝ) : Prop where
  pos : ∀ {X Y : P}, X ≠ Y → 0 < f X Y
  self : ∀ X, f X X = 0
  cong : ∀ {X Y Z W : P}, G.Cong X Y Z W → f X Y = f Z W
  rule : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) {o k x : {X : P // G.Cong X P0 X Q0}},
    ¬ (G.planeG P0 Q0).Col o k x → (G.planeG P0 Q0).Per o k x →
      f o.1 k.1 = Real.cos (Real.pi / 2 * ang axT Φ k o x) * f o.1 x.1

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

include hup hn in
/-- Such a length exists, whether Σ or S holds. -/
theorem prLen_exists : ∃ f, PrLen G f := by
  obtain ⟨Φ0⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ0.Ap, Φ0.O, Φ0.A0, bs ax Φ0.bA, Φ0.hAp, (ncne ax Φ0.nE).1⟩
  by_cases hS : G.SPar
  · obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Φ0.O Φ0.A0 Φ0.E0
    obtain ⟨L⟩ := LFrame.lframe_exists ax hup hn hPQ
      (show ¬ (G.planeG P0 Q0).Col ⟨Φ0.O, h1⟩ ⟨Φ0.A0, h2⟩ ⟨Φ0.E0, h3⟩ from Φ0.nE)
    obtain ⟨i, hi, T⟩ := LFrame.trig_any ax hup hn F L hS
    refine ⟨fun X Y => Real.sinh (F.len ax X Y / i) / Real.cosh (F.len ax X Y / i), fun h => ?_,
      fun X => ?_, fun e => ?_, fun {P0 Q0} hPQ axT h9 Φ {o k x} n p => ?_⟩
    · exact div_pos (LFrame.sinh_pos_of_pos (div_pos (F.len_pos ax h) hi)) (Real.cosh_pos _)
    · rw [F.len_self ax]; simp
    · rw [F.len_cong ax e]
    · obtain ⟨t, hT⟩ := T hPQ n axT h9 Φ
      have c := trig_cos axT h9 Φ t hT n p
      have py := t.pyth n p
      have cm := ang_comm axT Φ (X := k) (Y := o) (Z := x) n
      rw [cm]
      have c1 := Real.cosh_pos (F.len ax o.1 k.1 / i)
      have c2 := Real.cosh_pos (F.len ax o.1 x.1 / i)
      rw [mul_div_assoc', div_eq_div_iff c1.ne' c2.ne', c, py]; ring
  · refine ⟨F.len ax, fun h => F.len_pos ax h, F.len_self ax, fun e => F.len_cong ax e,
      fun {P0 Q0} hPQ axT h9 Φ {o k x} n p => ?_⟩
    have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (LFrame.S_of_plane ax hup hPQ h)
    rw [ang_comm axT Φ (X := k) (Y := o) (Z := x) n]
    exact cos_len axT h9 Φ (LFrame.plane_isLen ax F) hT n p

/-- The projection is one number. -/
theorem isPr_unique {f : P → P → ℝ} (h0 : ∀ X, f X X = 0) {O X Y : P} {r r' : ℝ}
    (h : IsPr G f O X Y r) (h' : IsPr G f O X Y r') : r = r' := by
  obtain ⟨K, c, p, s⟩ := h
  obtain ⟨K', c', p', s'⟩ := h'
  have e : K = K' := foot_one ax c c' p p'
  subst e
  have both : G.OnRay O Y K → G.Bet K O Y → f O K = 0 := fun a b => by
    rcases a with a | a
    · rw [a]; exact h0 O
    · exact absurd (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 a b) (fun b' => a.2.1 (ax.h6 _ _ b'))
  rcases s with ⟨a, e⟩ | ⟨a, e⟩ <;> rcases s' with ⟨a', e'⟩ | ⟨a', e'⟩
  · rw [e, e']
  · rw [e, e', both a a']; ring
  · rw [e, e', both a' a]; ring
  · rw [e, e']

/-- Points with the same foot have the same projection. -/
theorem isPr_exists (f : P → P → ℝ) {O Y : P} (hOY : O ≠ Y) (X : P) : ∃ r, IsPr G f O X Y r := by
  obtain ⟨K, c, p⟩ := foot_ex ax X O Y
  by_cases h : G.OnRay O Y K
  · exact ⟨_, K, c, p, Or.inl ⟨h, rfl⟩⟩
  · refine ⟨_, K, c, p, Or.inr ⟨?_, rfl⟩⟩
    have hK : K ≠ O := fun e => h (Or.inl e)
    rcases c with b | b | b
    · exact absurd (Or.inr ⟨hK, hOY.symm, Or.inr b⟩) h
    · exact absurd (Or.inr ⟨hK, hOY.symm, Or.inl (bs ax b)⟩) h
    · exact b

/-- In a plane and in space the projection is the same. -/
theorem isPr_T {f : P → P → ℝ} {P0 Q0 : P} {o x y : {X : P // G.Cong X P0 X Q0}} (h : o ≠ y) {r : ℝ} :
    IsPr (G.planeG P0 Q0) (fun X Y => f X.1 Y.1) o x y r ↔ IsPr G f o.1 x.1 y.1 r := by
  have h' : o.1 ≠ y.1 := fun e => h (Subtype.ext e)
  have ray : ∀ {k : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).OnRay o y k ↔ G.OnRay o.1 y.1 k.1 := by
    intro k
    constructor
    · rintro (e | e)
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (out_T.1 e)
    · rintro (e | e)
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (out_T.2 e)
  constructor
  · rintro ⟨k, c, p, s⟩
    have cc : G.Col o.1 y.1 k.1 := c
    obtain ⟨w, cw, hw⟩ : ∃ w : {X : P // G.Cong X P0 X Q0}, G.Col o.1 y.1 w.1 ∧ w.1 ≠ k.1 := by
      by_cases e : o.1 = k.1
      · exact ⟨y, crr ax _ _, fun q => h' (e.trans q.symm)⟩
      · exact ⟨o, cll ax _ _, e⟩
    refine ⟨k.1, cc, foot_all ax h' cc cw hw (per_of_T (p w cw)), ?_⟩
    exact s.imp (fun s => ⟨ray.1 s.1, s.2⟩) (fun s => s)
  · rintro ⟨K, c, p, s⟩
    have hK := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 c h' o.2 y.2
    refine ⟨⟨K, hK⟩, c, fun w cw => per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p w.1 cw), ?_⟩
    exact s.imp (fun s => ⟨ray.2 s.1, s.2⟩) (fun s => s)

end SpaceAngle

/-! ### Projections in a plane -/

section PlanePr

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {f : P → P → ℝ} (fp : ∀ {X Y : P}, X ≠ Y → 0 < f X Y)
  (f0 : ∀ X, f X X = 0) (rule : ∀ {O K X : P}, ¬ G.Col O K X → G.Per O K X →
    f O K = Real.cos (Real.pi / 2 * ang ax Φ K O X) * f O X)
include ax h9 f0 rule

/-- Off the line the projection is cos xoy · f(ox). -/
theorem pr_ang {O X Y : P} (n : ¬ G.Col O X Y) :
    IsPr G f O X Y (Real.cos (Real.pi / 2 * ang ax Φ X O Y) * f O X) := by
  obtain ⟨hOX, hOY, -⟩ := ncne ax n
  obtain ⟨K, c, p⟩ := foot_ex ax X O Y
  have n' : ¬ G.Col O Y X := fun k => n (by cp ax k)
  have cm := ang_comm ax Φ (X := X) (Y := O) (Z := Y) n
  refine ⟨K, c, p, ?_⟩
  by_cases hK : K = O
  · subst hK
    have a : ang ax Φ X K Y = 1 := ang_right ax h9 Φ (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p Y (crr ax _ _))) hOX.symm hOY.symm
    left
    refine ⟨Or.inl rfl, ?_⟩
    rw [a, mul_one, Real.cos_pi_div_two, f0, zero_mul]
  have nK : ¬ G.Col O K X := fun k => n' (c3 ax (Ne.symm hK) (cll ax _ _) (by cp ax c) k)
  have r := rule nK (p O (cll ax _ _))
  by_cases b : G.Bet K O Y
  · right
    refine ⟨b, ?_⟩
    have s : ang ax Φ K O X + ang ax Φ X O Y = 2 :=
      Φ.ameas_supp ax h9 (A := K) (B := O) (C := X) (D := Y) nK b hOY.symm
    rw [r, show ang ax Φ X O Y = 2 - ang ax Φ K O X by linarith,
      show Real.pi / 2 * (2 - ang ax Φ K O X) = Real.pi - Real.pi / 2 * ang ax Φ K O X by ring,
      Real.cos_pi_sub]
    ring
  · left
    have o : G.Out O K Y := by
      rcases c with k | k | k
      · exact ⟨hK, hOY.symm, Or.inr k⟩
      · exact ⟨hK, hOY.symm, Or.inl (bs ax k)⟩
      · exact absurd k b
    refine ⟨Or.inr o, ?_⟩
    rw [r, cm, ang_out ax Φ (X := Y) (Y := O) (Z := X) (X' := K) (Z' := X) n' o (orefl ax hOX.symm)]

omit h9 rule in
/-- On the line it is ± f(ox). -/
theorem pr_line {O X Y : P} (hOY : O ≠ Y) (c : G.Col O Y X) :
    (G.OnRay O Y X → IsPr G f O X Y (f O X)) ∧ (G.Bet X O Y → IsPr G f O X Y (-f O X)) := by
  have _ := f0
  have _ := hOY
  have p : ∀ W, G.Col O Y W → G.Per W X X := fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X
  exact ⟨fun r => ⟨X, c, p, Or.inl ⟨r, rfl⟩⟩, fun b => ⟨X, c, p, Or.inr ⟨b, rfl⟩⟩⟩

omit h9 f0 rule in
/-- Turning the ray round changes the sign. -/
theorem pr_neg {O X Y Y' : P} {r : ℝ} (hOY : O ≠ Y) (hOY' : Y' ≠ O) (b : G.Bet Y O Y')
    (h : IsPr G f O X Y r) : IsPr G f O X Y' (-r) := by
  obtain ⟨K, c, p, s⟩ := h
  have cY : G.Col O Y Y' := by cb ax b
  have line : ∀ W, G.Col O Y' W → G.Col O Y W := fun W h =>
    c3 ax hOY'.symm (cll ax _ _) (by cp ax cY) h
  refine ⟨K, c3 ax hOY (cll ax _ _) cY c, fun W h => p W (line W h), ?_⟩
  rcases s with ⟨o, e⟩ | ⟨b', e⟩
  · right
    refine ⟨?_, by rw [e]⟩
    rcases o with o | o
    · rw [o]; exact betl ax _ _
    · exact bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm o) b
  · left
    refine ⟨?_, by rw [e]; ring⟩
    by_cases hK : K = O
    · exact Or.inl hK
    · exact Or.inr (out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hK hOY' hOY.symm b' (bs ax b))

/-- **The projection on a ray oc from those on oa and ov**, for x off oa and v ⊥ oa on c's side: it is
f(ox)(cos x cos b ± sin x sin b), with + for x on c's side. -/
theorem pr_side {O A X C : P} (nX : ¬ G.Col O A X) (nC : ¬ G.Col O A C) :
    (G.OS O A X C → IsPr G f O X C ((Real.cos (Real.pi / 2 * ang ax Φ A O X) *
        Real.cos (Real.pi / 2 * ang ax Φ A O C) + Real.sin (Real.pi / 2 * ang ax Φ A O X) *
        Real.sin (Real.pi / 2 * ang ax Φ A O C)) * f O X)) ∧
    (G.TS O A X C → IsPr G f O X C ((Real.cos (Real.pi / 2 * ang ax Φ A O X) *
        Real.cos (Real.pi / 2 * ang ax Φ A O C) - Real.sin (Real.pi / 2 * ang ax Φ A O X) *
        Real.sin (Real.pi / 2 * ang ax Φ A O C)) * f O X)) := by
  have hOA := (ncne ax nX).1
  have same : ∀ {C : P}, ¬ G.Col O A C → G.OS O A X C → IsPr G f O X C
      (Real.cos (Real.pi / 2 * ang ax Φ A O X - Real.pi / 2 * ang ax Φ A O C) * f O X) := by
    intro C nC os
    have hX := (ncne ax nX).2.1
    have hC := (ncne ax nC).2.1
    by_cases o : G.Out O X C
    · have e := ang_out ax Φ (X := A) (Y := O) (Z := C) (X' := A) (Z' := X) nC (orefl ax hOA.symm) o
      rw [← e, sub_self, Real.cos_zero, one_mul]
      have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
      exact (pr_line ax f0 hC (by cp ax this)).1 (Or.inr o)
    have nXC : ¬ G.Col O X C := fun k => by
      rcases k with b | b | b
      · exact o ⟨hX.symm, hC.symm, Or.inl b⟩
      · exact o ⟨hX.symm, hC.symm, Or.inr (bs ax b)⟩
      · exact l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨nX, nC, O, cll ax _ _, bs ax b⟩ os
    have r := pr_ang ax h9 Φ f0 rule nXC
    rcases os_inangle ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nX nC os with h | h | h
    · exact absurd h o
    · have s := Φ.ameas_add ax h9 nC nX nXC h
      have s : ang ax Φ A O C = ang ax Φ A O X + ang ax Φ X O C := s
      rw [show Real.pi / 2 * ang ax Φ A O X - Real.pi / 2 * ang ax Φ A O C =
        -(Real.pi / 2 * ang ax Φ X O C) by rw [s]; ring, Real.cos_neg]
      exact r
    · have s := Φ.ameas_add ax h9 nX nC (fun k => nXC (by cp ax k)) h
      have s : ang ax Φ A O X = ang ax Φ A O C + ang ax Φ C O X := s
      have cm := ang_comm ax Φ (X := X) (Y := O) (Z := C) nXC
      rw [show Real.pi / 2 * ang ax Φ A O X - Real.pi / 2 * ang ax Φ A O C =
        Real.pi / 2 * ang ax Φ X O C by rw [s, cm]; ring]
      exact r
  constructor
  · intro os
    have := same nC os
    rwa [Real.cos_sub] at this
  · intro ts
    have hC := (ncne ax nC).2.1
    obtain ⟨C', b, hC'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 C O
    have nC' : ¬ G.Col O A C' := fun k => nC (c3 ax hC' (cll ax _ _) (by cp ax k) (by cb ax b))
    have os : G.OS O A X C' := ⟨C, ts, ⟨nC', nC, O, cll ax _ _, bs ax b⟩⟩
    have r := pr_neg ax (Y := C') (Y' := C) hC' hC.symm (bs ax b) (same nC' os)
    have s : ang ax Φ C O A + ang ax Φ A O C' = 2 :=
      Φ.ameas_supp ax h9 (A := C) (B := O) (C := A) (D := C') (fun k => nC (by cp ax k)) b hC'.symm
    have cm := ang_comm ax Φ (X := C) (Y := O) (Z := A) (fun k => nC (by cp ax k))
    have e : Real.pi / 2 * ang ax Φ A O C' = Real.pi - Real.pi / 2 * ang ax Φ A O C := by
      rw [show ang ax Φ A O C' = 2 - ang ax Φ A O C by linarith]; ring
    rw [e, Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub] at r
    convert r using 1; ring

/-- **The projections in a plane are linear**: for every x, with b = aoc and v ⊥ oa on c's side. -/
theorem pr_lin {O A C V X : P} (nC : ¬ G.Col O A C) (pV : G.Per A O V) (os : G.OS O A C V)
    {r s q : ℝ} (hr : IsPr G f O X A r) (hs : IsPr G f O X V s) (hq : IsPr G f O X C q) :
    q = Real.cos (Real.pi / 2 * ang ax Φ A O C) * r + Real.sin (Real.pi / 2 * ang ax Φ A O C) * s := by
  have nV : ¬ G.Col O A V := by obtain ⟨_, -, t⟩ := os; exact t.1
  obtain ⟨hOA, hOC, -⟩ := ncne ax nC
  have hOV := (ncne ax nV).2.1
  have aV : ang ax Φ A O V = 1 := ang_right ax h9 Φ pV hOA.symm hOV.symm
  have u := fun {Y : P} {a b : ℝ} (h : IsPr G f O X Y a) (h' : IsPr G f O X Y b) => isPr_unique ax f0 h h'
  by_cases nX : G.Col O A X
  · -- x on the line oa
    have s0 : s = 0 := by
      refine u hs ⟨O, cll ax _ _, fun W cW => ?_, Or.inl ⟨Or.inl rfl, (f0 O).symm⟩⟩
      by_cases hX : X = O
      · rw [hX]; exact per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W O
      have a : G.Per V O X := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pV hOA.symm nX)
      exact per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 a hOV.symm cW
    rw [s0, mul_zero, add_zero]
    by_cases hX : X = O
    · rw [hX] at hr hq
      have z : ∀ Y, IsPr G f O O Y 0 := fun Y => ⟨O, cll ax _ _,
        fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W O, Or.inl ⟨Or.inl rfl, (f0 O).symm⟩⟩
      rw [isPr_unique ax f0 hr (z A), isPr_unique ax f0 hq (z C)]; ring
    have nXC : ¬ G.Col O X C := fun k => nC (c3 ax (Ne.symm hX) (cll ax _ _) (by cp ax nX) k)
    have rq := u hq (pr_ang ax h9 Φ f0 rule nXC)
    obtain ⟨l1, l2⟩ := pr_line ax f0 hOA nX
    by_cases b : G.Bet X O A
    · have s : ang ax Φ X O C + ang ax Φ C O A = 2 :=
        Φ.ameas_supp ax h9 (A := X) (B := O) (C := C) (D := A) nXC b hOA.symm
      have cm := ang_comm ax Φ (X := C) (Y := O) (Z := A) (fun k => nC (by cp ax k))
      rw [rq, u hr (l2 b), show ang ax Φ X O C = 2 - ang ax Φ A O C by linarith,
        show Real.pi / 2 * (2 - ang ax Φ A O C) = Real.pi - Real.pi / 2 * ang ax Φ A O C by ring,
        Real.cos_pi_sub]
      ring
    · have o : G.Out O X A := by
        rcases nX with k | k | k
        · exact ⟨hX, hOA.symm, Or.inr k⟩
        · exact ⟨hX, hOA.symm, Or.inl (bs ax k)⟩
        · exact absurd k b
      rw [rq, u hr (l1 (Or.inr o)),
        ang_out ax Φ (X := A) (Y := O) (Z := C) (X' := X) (Z' := C) nC o (orefl ax hOC.symm)]
  · have a := pr_ang ax h9 Φ f0 rule (O := O) (X := X) (Y := A) (fun k => nX (by cp ax k))
    rw [ang_comm ax Φ (X := X) (Y := O) (Z := A) (fun k => nX (by cp ax k))] at a
    have p1 := pr_side ax h9 Φ f0 rule nX nC
    have p2 := pr_side ax h9 Φ f0 rule nX nV
    rw [aV, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two] at p2
    rcases ts_or_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nX nC with h | h
    · have h' : G.TS O A X V := ts_symm ax.h3 ax.h4 ax.h6 ax.h7
        (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (ts_symm ax.h3 ax.h4 ax.h6 ax.h7 h) os)
      rw [u hr a, u hs (p2.2 h'), u hq (p1.2 h)]; ring
    · rw [u hr a, u hs (p2.1 (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h os)), u hq (p1.1 h)]; ring

end PlanePr

/-! ### The law of cosines on the sphere, absolutely -/

section SphereCos

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {f : P → P → ℝ} (pf : PrLen G f)
include ax pf

/-- Every angle of space, by its projection. -/
theorem isAng_pr {X O Y : P} {a : ℝ} (n : ¬ G.Col O X Y) (h : IsAng (G := G) X O Y a) :
    IsPr G f O X Y (Real.cos (Real.pi / 2 * a) * f O X) ∧ 0 < a ∧ a < 2 := by
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h
  subst ex eo ey
  have nT : ¬ (G.planeG P0 Q0).Col o x y := n
  have r := pr_ang axT h9 Φ (f := fun X Y => f X.1 Y.1) (fun X => pf.self _)
    (fun n p => pf.rule hPQ axT h9 Φ n p) nT
  rw [e]
  exact ⟨(isPr_T ax (ncne axT nT).2.1).1 r, Φ.ameas_pos axT h9 nT, Φ.ameas_lt_two axT h9 nT⟩

omit ax pf in
theorem cos_right_inj {a b : ℝ} (a0 : 0 < a) (a2 : a < 2) (b0 : 0 < b) (b2 : b < 2)
    (h : Real.cos (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * b)) : a = b := by
  have pi0 := half_pos Real.pi_pos
  have r : ∀ {x : ℝ}, 0 < x → x < 2 → Real.pi / 2 * x ∈ Set.Icc 0 Real.pi := fun h1 h2 =>
    ⟨(mul_pos pi0 h1).le, by linarith [mul_lt_mul_of_pos_left h2 pi0]⟩
  exact mul_left_cancel₀ pi0.ne' (Real.injOn_cos (r a0 a2) (r b0 b2) h)

theorem isAng_unique {X O Y : P} {a b : ℝ} (n : ¬ G.Col O X Y) (h : IsAng (G := G) X O Y a)
    (h' : IsAng (G := G) X O Y b) : a = b := by
  obtain ⟨p, a0, a2⟩ := isAng_pr ax pf n h
  obtain ⟨q, b0, b2⟩ := isAng_pr ax pf n h'
  exact cos_right_inj a0 a2 b0 b2
    (mul_right_cancel₀ (pf.pos (ncne ax n).1).ne' (isPr_unique ax pf.self p q))

omit pf in
include hup hn in
theorem isAng_exists {X O Y : P} (n : ¬ G.Col O X Y) : ∃ a, IsAng (G := G) X O Y a := by
  obtain ⟨P0, Q0, hPQ, hX, hO, hY⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn X O Y
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨X, hX⟩ ⟨Y, hY⟩ from n)
  obtain ⟨Φ⟩ := aframe_exists axT
  exact ⟨_, P0, Q0, hPQ, axT, h9, Φ, ⟨X, hX⟩, ⟨O, hO⟩, ⟨Y, hY⟩, rfl, rfl, rfl, rfl⟩

omit pf in
theorem isAng_comm {X O Y : P} {a : ℝ} (n : ¬ G.Col O X Y) (h : IsAng (G := G) X O Y a) :
    IsAng (G := G) Y O X a := by
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h
  subst ex eo ey
  have _ := ax
  exact ⟨P0, Q0, hPQ, axT, h9, Φ, y, o, x, rfl, rfl, rfl, by rw [e]; exact ang_comm axT Φ n⟩

/-- Congruent angles have the same measure. -/
theorem isAng_cong {X O Y X' O' Y' : P} {a b : ℝ} (n : ¬ G.Col O X Y) (n' : ¬ G.Col O' X' Y')
    (e1 : G.Cong O X O' X') (e2 : G.Cong O Y O' Y') (e3 : G.Cong X Y X' Y')
    (h : IsAng (G := G) X O Y a) (h' : IsAng (G := G) X' O' Y' b) : a = b := by
  obtain ⟨p, a0, a2⟩ := isAng_pr ax pf n h
  obtain ⟨q, b0, b2⟩ := isAng_pr ax pf n' h'
  have hOY := (ncne ax n).2.1
  have hOY' := (ncne ax n').2.1
  refine cos_right_inj a0 a2 b0 b2 (mul_right_cancel₀ (pf.pos (ncne ax n).1).ne' ?_)
  rw [← pf.cong e1] at q
  refine (isPr_unique ax pf.self q ?_).symm
  -- the foot goes over into the foot
  obtain ⟨K, c, p, s⟩ := p
  obtain ⟨K', c3H⟩ := l4_14 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := O) (B := Y) (C := K) c e2
  have c' : G.Col O' Y' K' := col_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c c3H
  have k := l4_16 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 c c3H e1 (by cg ax e3) hOY
  refine ⟨K', c', ?_, ?_⟩
  · by_cases hK : O = K
    · have hYK : Y ≠ K := fun e => hOY (hK.trans e.symm)
      have r : G.Per Y' K' X' := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p Y (crr ax _ _))
        ⟨c3H.2.2, by cg ax e3, k⟩
      refine foot_all ax hOY' c' (crr ax _ _) (fun e => ?_) r
      have := c3H.2.2; rw [e] at this; exact hYK (ax.h3 _ _ _ this)
    · have r : G.Per O' K' X' := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 (p O (cll ax _ _)) ⟨c3H.2.1, e1, k⟩
      refine foot_all ax hOY' c' (cll ax _ _) (fun e => ?_) r
      have := c3H.2.1; rw [e] at this; exact hK (ax.h3 _ _ _ this)
  · have fe : f O K = f O' K' := pf.cong c3H.2.1
    rw [← fe]
    rcases s with ⟨o, e⟩ | ⟨o, e⟩
    · left
      refine ⟨?_, e⟩
      rcases o with o | o
      · left
        have := c3H.2.1; rw [o] at this; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 this)).symm
      · right
        have hK' : K' ≠ O' := fun e => o.1 (by
          have := c3H.2.1; rw [e] at this; exact (ax.h3 _ _ _ this).symm)
        refine ⟨hK', hOY'.symm, ?_⟩
        rcases o.2.2 with b | b
        · exact Or.inl (bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b ⟨c3H.2.1, c3H.1, by have := c3H.2.2; cg ax this⟩)
        · exact Or.inr (bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 b c3H)
    · right
      exact ⟨bet_of_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 o ⟨by have := c3H.2.1; cg ax this, by have := c3H.2.2; cg ax this, c3H.1⟩, e⟩

theorem isAng_conga {X O Y X' O' Y' : P} {a b : ℝ} (n : ¬ G.Col O X Y) (n' : ¬ G.Col O' X' Y')
    (g : G.CongA X O Y X' O' Y') (h : IsAng (G := G) X O Y a) (h' : IsAng (G := G) X' O' Y' b) :
    a = b := by
  obtain ⟨hX, hY, hX', hY', k⟩ := id g
  obtain ⟨X1, o1, e1⟩ := LFrame.ray_pt ax hX' hX.symm
  obtain ⟨Y1, o2, e2⟩ := LFrame.ray_pt ax hY' hY.symm
  have e3 := k X Y X1 Y1 (orefl ax hX) (orefl ax hY) o1 o2 (cong_symm ax.h1 ax.h2 e1) (cong_symm ax.h1 ax.h2 e2)
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h'
  subst ex eo ey
  have c1 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o1
  have c2 := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o2
  have h1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col o.1 x.1 X1 by cp ax c1) hX'.symm o.2 x.2
  have h2 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col o.1 y.1 Y1 by cp ax c2) hY'.symm o.2 y.2
  have n1 : ¬ G.Col o.1 X1 Y1 := fun k => n' (by
    have a := c3 ax o1.1.symm (cll ax _ _) (by cp ax c1) k
    have := c3 ax o2.1.symm (cll ax _ _) (by cp ax c2) (by cp ax a)
    cp ax this)
  refine isAng_cong ax pf n n1 (cong_symm ax.h1 ax.h2 e1) (cong_symm ax.h1 ax.h2 e2) e3 h
    ⟨P0, Q0, hPQ, axT, h9, Φ, ⟨X1, h1⟩, o, ⟨Y1, h2⟩, rfl, rfl, rfl, ?_⟩
  rw [e]
  exact ang_out axT Φ (X := x) (Y := o) (Z := y) (X' := ⟨X1, h1⟩) (Z' := ⟨Y1, h2⟩) n' (out_T.2 o1) (out_T.2 o2)

omit pf in
include hup hn in
/-- The foot, on a line of a plane, of a point and of its foot in the plane is the same. -/
theorem foot_foot {P0 Q0 O Y X D E : P} (hOY : O ≠ Y) (hO : G.Cong O P0 O Q0)
    (hY : G.Cong Y P0 Y Q0) (pD : ∀ W, G.Cong W P0 W Q0 → G.Per W D X) (cE : G.Col O Y E)
    (pE : ∀ W, G.Col O Y W → G.Per W E X) : ∀ W, G.Col O Y W → G.Per W E D := by
  have _ := hup
  have _ := hn
  have inP : ∀ {W}, G.Col O Y W → G.Cong W P0 W Q0 := fun k => plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOY hO hY
  obtain ⟨E2, c2, p2⟩ := foot_ex ax D O Y
  have : E2 = E := by
    refine foot_one ax c2 cE (fun W hW => ?_) pE
    obtain ⟨W', m, e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p2 W hW)
    have hW' : G.Cong W' P0 W' Q0 := by
      by_cases h : W = E2
      · have : W' = W := by
          rw [h] at m; rw [h]; exact (ax.h3 _ _ _ (by have := m.2; cg ax this)).symm
        rw [this]; exact inP hW
      · have a := c3 ax h (cll ax W E2) (crr ax W E2) (Or.inl m.1)
        exact inP (line_through ax hOY hW c2 h a)
    have x := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD W (inP hW))) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pD W' hW')) (cong_refl ax.h1 ax.h2 _ _) e
    exact per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ⟨W', m, x⟩
  rw [← this]; exact p2

include hup hn in
/-- **The projections of any point of space on the rays of a plane are linear.** -/
theorem space_lin {P0 Q0 O A C V X : P} {b r s q : ℝ} (hPQ : P0 ≠ Q0) (hO : G.Cong O P0 O Q0)
    (hA : G.Cong A P0 A Q0) (hC : G.Cong C P0 C Q0) (hV : G.Cong V P0 V Q0) (nC : ¬ G.Col O A C)
    (pV : G.Per A O V) (os : G.OS O A C V) (hb : IsAng (G := G) A O C b) (hr : IsPr G f O X A r)
    (hs : IsPr G f O X V s) (hq : IsPr G f O X C q) :
    q = Real.cos (Real.pi / 2 * b) * r + Real.sin (Real.pi / 2 * b) * s := by
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, hO⟩ ⟨A, hA⟩ ⟨C, hC⟩ from nC)
  obtain ⟨Φ⟩ := aframe_exists axT
  have eb := isAng_unique ax pf nC hb ⟨P0, Q0, hPQ, axT, h9, Φ, ⟨A, hA⟩, ⟨O, hO⟩, ⟨C, hC⟩, rfl, rfl, rfl, rfl⟩
  have hOA := (ncne ax nC).1
  have hOC := (ncne ax nC).2.1
  have hOV : O ≠ V := by obtain ⟨_, -, t⟩ := os; exact (ncne ax t.1).2.1
  -- the foot of x in the plane
  obtain ⟨D, hD, pD⟩ : ∃ D, G.Cong D P0 D Q0 ∧ ∀ W, G.Cong W P0 W Q0 → G.Per W D X := by
    by_cases h : G.Cong X P0 X Q0
    · exact ⟨X, h, fun W _ => per_trivial ax.h1 ax.h2 ax.h3 ax.h4 W X⟩
    · exact plane_foot ax hup hn hPQ hO hA hC nC h
  have down : ∀ {Y : P} {k : ℝ}, O ≠ Y → G.Cong Y P0 Y Q0 → IsPr G f O X Y k → IsPr G f O D Y k := by
    rintro Y k hOY hY ⟨K, c, p, h⟩
    exact ⟨K, c, foot_foot ax hup hn hOY hO hY pD c p, h⟩
  have toT := fun {Y : P} {k : ℝ} (hY : G.Cong Y P0 Y Q0) (hOY : O ≠ Y) (h : IsPr G f O X Y k) =>
    (isPr_T ax (o := ⟨O, hO⟩) (x := ⟨D, hD⟩) (y := ⟨Y, hY⟩) (fun e => hOY (congrArg Subtype.val e))).2 (down hOY hY h)
  rw [eb]
  exact pr_lin axT h9 Φ (f := fun X Y => f X.1 Y.1) (fun X => pf.self _)
    (fun n p => pf.rule hPQ axT h9 Φ n p) (O := ⟨O, hO⟩) (A := ⟨A, hA⟩) (C := ⟨C, hC⟩) (V := ⟨V, hV⟩) nC
    (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pV) (os_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA os) (toT hA hOA hr) (toT hV hOV hs) (toT hC hOC hq)

/-- The four points are not in one plane. -/
def Solid4 (G : Tarski P) (O A B C : P) : Prop :=
  ¬ ∃ P0 Q0 : P, P0 ≠ Q0 ∧ G.Cong O P0 O Q0 ∧ G.Cong A P0 A Q0 ∧ G.Cong B P0 B Q0 ∧ G.Cong C P0 C Q0

omit ax pf in
theorem Solid4.swap12 {O A B C : P} (h : Solid4 G O A B C) : Solid4 G O B A C :=
  fun ⟨P0, Q0, a, b, c, d, e⟩ => h ⟨P0, Q0, a, b, d, c, e⟩

omit ax pf in
theorem Solid4.swap23 {O A B C : P} (h : Solid4 G O A B C) : Solid4 G O A C B :=
  fun ⟨P0, Q0, a, b, c, d, e⟩ => h ⟨P0, Q0, a, b, c, e, d⟩

omit pf in
include hn in
theorem Solid4.ncol {O A B C : P} (h : Solid4 G O A B C) : ¬ G.Col O A B := fun k => h (by
  by_cases hOA : O = A
  · obtain ⟨P0, Q0, a, b, c, d⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O B C
    exact ⟨P0, Q0, a, b, hOA ▸ b, c, d⟩
  · obtain ⟨P0, Q0, a, b, c, d⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A C
    exact ⟨P0, Q0, a, b, c, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hOA b c, d⟩)

/-- **The angle of a spherical triangle at a**, measured: the angle of the planes oab, oac. -/
def IsDih (G : Tarski P) (O A B C : P) (a : ℝ) : Prop :=
  ∃ E U V, G.Col O A E ∧ (∀ W, G.Col O A W → G.Per W E U) ∧ (∀ W, G.Col O A W → G.Per W E V) ∧
    G.OS O A B U ∧ G.OS O A C V ∧ IsAng (G := G) U E V a

omit pf in
include hup hn in
/-- The perpendiculars at the centre. -/
theorem dih_frame {O A B C : P} (h : Solid4 G O A B C) : ∃ U V, (∀ W, G.Col O A W → G.Per W O U) ∧
    (∀ W, G.Col O A W → G.Per W O V) ∧ G.OS O A B U ∧ G.OS O A C V := by
  have _ := hup
  have n1 := h.ncol ax hn
  have n2 := h.swap23.ncol ax hn
  have hOA := (ncne ax n1).1
  obtain ⟨P0, Q0, -, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A B
  obtain ⟨P1, Q1, -, k1, k2, k3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A C
  obtain ⟨U, -, pU, -, sU⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOA h1 h2 h3 n1
  obtain ⟨V, -, pV, -, sV⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOA k1 k2 k3 n2
  exact ⟨U, V, pU, pV, sU, sV⟩

omit pf in
include hup hn in
/-- They are not on one line. -/
theorem dih_ncol {O A B C U V : P} (h : Solid4 G O A B C) (sU : G.OS O A B U) (sV : G.OS O A C V) :
    ¬ G.Col O U V := fun k => by
  have _ := hup
  have n1 := h.ncol ax hn
  have hOA := (ncne ax n1).1
  have nU : ¬ G.Col O A U := by obtain ⟨_, -, t⟩ := sU; exact t.1
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A B
  have hU := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA h1 h2 h3 (os_symm sU)
  have hV := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (ncne ax nU).2.1 h1 hU
  exact h ⟨P0, Q0, hPQ, h1, h2, h3, os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA h1 h2 hV sV⟩

include hup hn in
/-- The angle of the planes is the angle of the perpendiculars at the centre. -/
theorem dih_at {O A B C U V : P} {a : ℝ} (h : Solid4 G O A B C) (pU : ∀ W, G.Col O A W → G.Per W O U)
    (pV : ∀ W, G.Col O A W → G.Per W O V) (sU : G.OS O A B U) (sV : G.OS O A C V) :
    IsDih G O A B C a ↔ IsAng (G := G) U O V a := by
  have hOA := (ncne ax (h.ncol ax hn)).1
  constructor
  · rintro ⟨E, U1, V1, cE, qU, qV, tU, tV, k⟩
    have ne : ∀ {X K : P}, G.OS O A K X → ∀ {Z}, G.Col O A Z → X ≠ Z := by
      rintro X K ⟨_, -, t⟩ Z c e
      exact t.1 (by rw [e]; exact c)
    have g : G.CongA U1 E V1 U O V := dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hOA cE (cll ax _ _) qU qV pU pV
      (ne tU cE) (ne tV cE) (ne sU (cll ax _ _)) (ne sV (cll ax _ _)) (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm tU) sU)
      (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm tV) sV)
    have n := dih_ncol ax hup hn h sU sV
    have n1 : ¬ G.Col E U1 V1 := fun k => ncol_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (fun h => n h) (by cp ax k)
    obtain ⟨b, hb⟩ := isAng_exists ax hup hn n
    rw [isAng_conga ax pf n1 n g k hb]; exact hb
  · intro k; exact ⟨O, U, V, cll ax _ _, pU, pV, sU, sV, k⟩

include hup hn in
/-- **The law of cosines of the sphere**, whether Σ or S holds: cos a = cos b cos c + sin b sin c cos α,
for the sides a = boc, b = aoc, c = aob and the angle α at a. -/
theorem sphere_cos {O A B C : P} {a b c α : ℝ} (h : Solid4 G O A B C) (ha : IsAng (G := G) B O C a)
    (hb : IsAng (G := G) A O C b) (hc : IsAng (G := G) A O B c) (hα : IsDih G O A B C α) :
    Real.cos (Real.pi / 2 * a) = Real.cos (Real.pi / 2 * b) * Real.cos (Real.pi / 2 * c) +
      Real.sin (Real.pi / 2 * b) * Real.sin (Real.pi / 2 * c) * Real.cos (Real.pi / 2 * α) := by
  have nB := h.ncol ax hn
  have nC := h.swap23.ncol ax hn
  have nBC := (h.swap12.swap23).ncol ax hn
  obtain ⟨hOA, hOB, -⟩ := ncne ax nB
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  have nUV := dih_ncol ax hup hn h sU sV
  have kα := (dih_at ax hup hn pf h pU pV sU sV).1 hα
  obtain ⟨hOU, hOV, -⟩ := ncne ax nUV
  have f0 := pf.self
  -- the three planes
  obtain ⟨P1, Q1, hP1, o1, a1, c1⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A C
  have v1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o1 a1 c1 (os_symm sV)
  obtain ⟨P2, Q2, hP2, o2, a2, b2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A B
  have u2 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o2 a2 b2 (os_symm sU)
  obtain ⟨P3, Q3, hP3, o3, u3, v3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O U V
  obtain ⟨W, w3, pW, hWO, sW⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOU o3 u3 v3 nUV
  -- ow is perpendicular to the plane oab
  have pA : G.Per A O W := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hP3 o3 u3 v3 (fun k => nUV (by cp ax k)) hOA.symm
    (pU A (crr ax _ _)) (pV A (crr ax _ _)) W w3
  have nU : ¬ G.Col O A U := by obtain ⟨_, -, t⟩ := sU; exact t.1
  have pB : G.Per W O B := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hP2 o2 a2 u2 (fun k => nU (by cp ax k)) hWO
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pA) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pW U (crr ax _ _))) B b2
  -- the projections of b
  obtain ⟨rV, hV⟩ := isPr_exists ax f hOV B
  obtain ⟨rU, hU⟩ := isPr_exists ax f hOU B
  have hA := (isAng_pr ax pf (fun k => nB (by cp ax k)) (isAng_comm ax nB hc)).1
  have hC := (isAng_pr ax pf nBC ha).1
  have hW : IsPr G f O B W 0 := ⟨O, cll ax _ _, fun Z cZ => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB hWO cZ,
    Or.inl ⟨Or.inl rfl, (f0 O).symm⟩⟩
  have hB : IsPr G f O B B (f O B) := (pr_line ax f0 hOB (crr ax _ _)).1 (Or.inr (orefl ax hOB.symm))
  have e1 := space_lin ax hup hn pf hP1 o1 a1 c1 v1 nC (pV A (crr ax _ _)) sV hb hA hV hC
  have e2 := space_lin ax hup hn pf hP2 o2 a2 b2 u2 nB (pU A (crr ax _ _)) sU hc hA hU hB
  have e3 := space_lin ax hup hn pf hP3 o3 u3 v3 w3 nUV (pW U (crr ax _ _)) sW kα hU hW hV
  have p := pf.pos hOB
  have sc := Real.sin_sq_add_cos_sq (Real.pi / 2 * c)
  obtain ⟨-, c0, c2'⟩ := isAng_pr ax pf nB hc
  have pi0 := half_pos Real.pi_pos
  have s0 : 0 < Real.sin (Real.pi / 2 * c) := Real.sin_pos_of_mem_Ioo
    ⟨mul_pos pi0 c0, by linarith [mul_lt_mul_of_pos_left c2' pi0]⟩
  have eU : rU = Real.sin (Real.pi / 2 * c) * f O B := by
    refine mul_left_cancel₀ s0.ne' ?_
    linear_combination -(f O B) * sc - e2
  refine mul_right_cancel₀ p.ne' ?_
  rw [e1, e3, eU]; ring

end SphereCos

/-! ### Angles of planes: addition -/

section Dihedral

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {f : P → P → ℝ} (pf : PrLen G f)
include ax hup hn

omit hup hn in
include pf in
/-- Angles of the same measure are congruent, in any two planes. -/
theorem conga_of_isAng {X O Y X' O' Y' : P} {a : ℝ} (n : ¬ G.Col O X Y) (n' : ¬ G.Col O' X' Y')
    (h : IsAng (G := G) X O Y a) (h' : IsAng (G := G) X' O' Y' a) : G.CongA X O Y X' O' Y' := by
  have hO' := (ncne ax n').1
  obtain ⟨Z, g, os⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := X) (B := O) (C := Y) (D := X') (E := O') (Pp := Y') n hO'.symm n'
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, e⟩ := h'
  subst ex eo ey
  have hZ := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hO' o.2 x.2 y.2 os
  have nZ : ¬ G.Col o.1 x.1 Z := by obtain ⟨_, t, -⟩ := os; exact t.1
  have k := isAng_conga ax pf n nZ g h ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, ⟨Z, hZ⟩, rfl, rfl, rfl, rfl⟩
  have c := (Φ.conga_iff_ameas_eq axT h9 (A := x) (B := o) (C := y) (D := x) (E := o) (F' := ⟨Z, hZ⟩) nZ n').2
    (k.symm.trans e)
  exact conga_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g ((conga_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).1 c)

include pf in
theorem dih_range {O A B C : P} {a : ℝ} (h : Solid4 G O A B C) (ha : IsDih G O A B C a) : 0 < a ∧ a < 2 := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  exact (isAng_pr ax pf (dih_ncol ax hup hn h sU sV) ((dih_at ax hup hn pf h pU pV sU sV).1 ha)).2

include pf in
theorem dih_exists {O A B C : P} (h : Solid4 G O A B C) : ∃ a, IsDih G O A B C a := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  obtain ⟨a, ha⟩ := isAng_exists ax hup hn (dih_ncol ax hup hn h sU sV)
  exact ⟨a, (dih_at ax hup hn pf h pU pV sU sV).2 ha⟩

include pf in
theorem dih_unique {O A B C : P} {a b : ℝ} (h : Solid4 G O A B C) (ha : IsDih G O A B C a)
    (hb : IsDih G O A B C b) : a = b := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  exact isAng_unique ax pf (dih_ncol ax hup hn h sU sV) ((dih_at ax hup hn pf h pU pV sU sV).1 ha)
    ((dih_at ax hup hn pf h pU pV sU sV).1 hb)

include pf in
theorem dih_swap {O A B C : P} {a : ℝ} (h : Solid4 G O A B C) (ha : IsDih G O A B C a) :
    IsDih G O A C B a := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  exact (dih_at ax hup hn pf h.swap23 pV pU sV sU).2 (isAng_comm ax (dih_ncol ax hup hn h sU sV)
    ((dih_at ax hup hn pf h pU pV sU sV).1 ha))

omit hup hn in
/-- Only the half-planes matter. -/
theorem dih_side {O A B B' C C' : P} {a : ℝ} (s1 : G.OS O A B B') (s2 : G.OS O A C C')
    (h : IsDih G O A B C a) : IsDih G O A B' C' a := by
  obtain ⟨E, U, V, c, pU, pV, sU, sV, k⟩ := h
  exact ⟨E, U, V, c, pU, pV, os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm s1) sU, os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm s2) sV, k⟩

omit hup hn in
/-- At the antipode the angle is the same. -/
theorem dih_antipode {O A A' B C : P} {a : ℝ} (hA : O ≠ A) (hA' : O ≠ A') (b : G.Bet A O A')
    (h : IsDih G O A B C a) : IsDih G O A' B C a := by
  obtain ⟨E, U, V, c, pU, pV, sU, sV, k⟩ := h
  have cA : G.Col O A A' := by cb ax b
  have line : ∀ {W}, G.Col O A' W → G.Col O A W := fun k => c3 ax hA' (cll ax _ _) (by cp ax cA) k
  exact ⟨E, U, V, c3 ax hA (cll ax _ _) cA c, fun W h => pU W (line h), fun W h => pV W (line h),
    os_sameline ax hA hA' (cll ax _ _) cA sU, os_sameline ax hA hA' (cll ax _ _) cA sV, k⟩

omit hup in
/-- A point beyond o. -/
theorem Solid4.beyond {O A B C C' : P} (h : Solid4 G O A B C) (hC' : C' ≠ O) (b : G.Bet C O C') :
    Solid4 G O A B C' := by
  have _ := hn
  rintro ⟨P0, Q0, hPQ, a, c, d, e⟩
  exact h ⟨P0, Q0, hPQ, a, c, d, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col O C' C by cb ax b) hC'.symm a e⟩

include pf in
/-- On the other side of the edge the angle is the supplement. -/
theorem dih_supp {O A B C C' : P} {a : ℝ} (h : Solid4 G O A B C) (hC' : C' ≠ O) (b : G.Bet C O C')
    (ha : IsDih G O A B C a) : IsDih G O A B C' (2 - a) := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  have n := dih_ncol ax hup hn h sU sV
  have k := (dih_at ax hup hn pf h pU pV sU sV).1 ha
  have h' := h.beyond ax hn hC' b
  have hOA := (ncne ax (h.ncol ax hn)).1
  have nV : ¬ G.Col O A V := by obtain ⟨_, -, t⟩ := sV; exact t.1
  have hVO := (ncne ax nV).2.1.symm
  obtain ⟨V', bV, hV'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 V O
  have cV : G.Col O V V' := by cb ax bV
  have nV' : ¬ G.Col O A V' := fun k => nV (line_through ax hOA (cll ax _ _) k hV' (by cp ax cV))
  have nC := h.swap23.ncol ax hn
  have nC' := h'.swap23.ncol ax hn
  have t1 : G.TS O A V V' := ⟨nV, nV', O, cll ax _ _, bV⟩
  have t2 : G.TS O A C C' := ⟨nC, nC', O, cll ax _ _, b⟩
  have s' : G.OS O A C' V' := ⟨V, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 (l9_8_2 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 t2 sV),
    ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1⟩
  have pV' : ∀ W, G.Col O A W → G.Per W O V' := fun W cW =>
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pV W cW)) hVO cV)
  refine (dih_at ax hup hn pf h' pU pV' sU s').2 ?_
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, u, o, v, eu, eo, ev, e⟩ := k
  subst eu eo ev
  have hv' := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cV hVO.symm o.2 v.2
  refine ⟨P0, Q0, hPQ, axT, h9, Φ, u, o, ⟨V', hv'⟩, rfl, rfl, rfl, ?_⟩
  have s : ang axT Φ v o u + ang axT Φ u o ⟨V', hv'⟩ = 2 := Φ.ameas_supp axT h9 (A := v) (B := o) (C := u)
    (D := ⟨V', hv'⟩) (fun k => n (by have k' : G.Col o.1 v.1 u.1 := k; cp ax k')) bV
    (fun e => hV' (congrArg Subtype.val e).symm)
  have c := ang_comm axT Φ (X := u) (Y := o) (Z := v) n
  linarith

/-- d is on the arc bc, between b and c. -/
def OnArc (G : Tarski P) (O B C D : P) : Prop := ∃ X, G.Bet B X C ∧ X ≠ B ∧ X ≠ C ∧ G.Out O X D

omit hup hn in
theorem OnArc.symm {O B C D : P} (h : OnArc G O B C D) : OnArc G O C B D := by
  obtain ⟨X, b, h1, h2, o⟩ := h; exact ⟨X, bs ax b, h2, h1, o⟩

omit hup hn in
/-- A point of the arc gives two proper triangles. -/
theorem Solid4.arc {O A B C D : P} (h : Solid4 G O A B C) (s : OnArc G O B C D) : Solid4 G O A B D := by
  obtain ⟨X, b, h1, h2, o⟩ := s
  rintro ⟨P0, Q0, hPQ, a, c, d, e⟩
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  have hX := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col O D X by cp ax cX) o.2.1.symm a e
  exact h ⟨P0, Q0, hPQ, a, c, d, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col B X C from Or.inl b) h1.symm d hX⟩

omit hup hn in
/-- The perpendiculars to oa at o lie in one plane. -/
theorem perp_plane {O A : P} (hOA : O ≠ A) : ∃ P0 Q0 : P, P0 ≠ Q0 ∧ G.Cong O P0 O Q0 ∧
    ∀ X, G.Per A O X → G.Cong X P0 X Q0 := by
  obtain ⟨A', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O A
  have g : ∀ X, G.Per A O X → G.Cong X A X A' := fun X p => by
    obtain ⟨Z, m', e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p
    rw [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m' m] at e; exact e
  exact ⟨A, A', fun e => hOA (by rw [← e] at m; exact ax.h6 _ _ m.1 |>.symm), g O (per_trivial ax.h1 ax.h2 ax.h3 ax.h4 A O), g⟩

/-- d on the arc bc is on b's side of the plane oac: in the plane at o across oa, w is on u's side of ov. -/
theorem half_side {O A B C D U V W : P} (h : Solid4 G O A B C) (s : OnArc G O B C D)
    (pU : ∀ Z, G.Col O A Z → G.Per Z O U) (pV : ∀ Z, G.Col O A Z → G.Per Z O V)
    (pW : ∀ Z, G.Col O A Z → G.Per Z O W) (sU : G.OS O A B U) (sV : G.OS O A C V) (sW : G.OS O A D W) :
    G.OS O V U W := by
  have hDC := (h.swap23).arc ax (s.symm ax)
  have nC := h.swap23.ncol ax hn
  have hOA := (ncne ax nC).1
  obtain ⟨P0, Q0, hPQ, o0, a0, c0⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A C
  have v0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o0 a0 c0 (os_symm sV)
  have b0 : ¬ G.Cong B P0 B Q0 := fun k => h ⟨P0, Q0, hPQ, o0, a0, k, c0⟩
  have d0 : ¬ G.Cong D P0 D Q0 := fun k => hDC ⟨P0, Q0, hPQ, o0, a0, c0, k⟩
  have off : ∀ {K X : P}, ¬ G.Cong K P0 K Q0 → G.OS O A K X → ¬ G.Cong X P0 X Q0 := fun hK s hX =>
    hK (os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o0 a0 hX s)
  have u0 := off b0 sU
  have w0 := off d0 sW
  -- b and d are on one side of the plane
  have bd : G.OSP P0 Q0 B D := by
    obtain ⟨X, b, h1, h2, o⟩ := s
    obtain ⟨Z, bZ, hZ⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B C
    have z0 : ¬ G.Cong Z P0 Z Q0 := fun k =>
      b0 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col C Z B by cb ax bZ) hZ c0 k)
    have x0 : ¬ G.Cong X P0 X Q0 := fun k =>
      b0 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col C X B by cb ax b) (Ne.symm h2) c0 k)
    have bX : G.Bet X C Z := bet_trans_right ax.h3 ax.h4 ax.h6 ax.h7 b bZ
    exact ⟨Z, ⟨b0, z0, C, c0, bZ⟩, tsp_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨x0, z0, C, c0, bX⟩ o0 (out_symm o)⟩
  have o1 := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o0 a0 b0 u0 sU
  have o2 := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA o0 a0 d0 w0 sW
  have uw : G.OSP P0 Q0 U W := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ o0 a0 c0 nC
    (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ o0 a0 c0 nC (by obtain ⟨Z, p, q⟩ := o1; exact ⟨Z, q, p⟩) bd) o2
  -- in the plane of u, v
  have n := dih_ncol ax hup hn h sU sV
  have nW := dih_ncol ax hup hn hDC sV sW
  obtain ⟨hOU, hOV, -⟩ := ncne ax n
  obtain ⟨P1, Q1, hP1, o1', g⟩ := perp_plane ax hOA
  have u1 := g U (pU A (crr ax _ _))
  have v1 := g V (pV A (crr ax _ _))
  have w1 := g W (pW A (crr ax _ _))
  rcases ts_or_os3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hP1 o1' v1 u1 w1 (fun k => n (by cp ax k)) nW with k | k
  · exact absurd (ts_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOV o0 v0 u0 w0 k) (osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ o0 a0 c0 nC uw)
  · exact k

include pf in
/-- **Angles at a add up** along the arc bc. -/
theorem dih_add {O A B C D : P} {a b c : ℝ} (h : Solid4 G O A B C) (s : OnArc G O B C D)
    (ha : IsDih G O A B C a) (hb : IsDih G O A B D b) (hc : IsDih G O A D C c) : a = b + c := by
  have hD := h.arc ax s
  have hDC := ((h.swap23).arc ax (s.symm ax)).swap23
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h
  obtain ⟨-, W, -, pW, -, sW⟩ := dih_frame ax hup hn hD
  have n1 := dih_ncol ax hup hn h sU sV
  have n2 := dih_ncol ax hup hn hD sU sW
  have n3 := dih_ncol ax hup hn hDC sW sV
  have k1 := (dih_at ax hup hn pf h pU pV sU sV).1 ha
  have k2 := (dih_at ax hup hn pf hD pU pW sU sW).1 hb
  have k3 := (dih_at ax hup hn pf hDC pW pV sW sV).1 hc
  have s1 := half_side ax hup hn h s pU pV pW sU sV sW
  have s2 := half_side ax hup hn h.swap23 (s.symm ax) pV pU pW sV sU sW
  have hOA := (ncne ax (h.ncol ax hn)).1
  obtain ⟨P0, Q0, hPQ, o0, g⟩ := perp_plane ax hOA
  have u0 := g U (pU A (crr ax _ _))
  have v0 := g V (pV A (crr ax _ _))
  have w0 := g W (pW A (crr ax _ _))
  have inA : G.InAngle W U O V := by
    rcases os_inangle3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ v0 o0 u0 w0 (fun k => n1 (by cp ax k)) (fun k => n3 (by cp ax k)) s1 with k | k | k
    · exact absurd (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 k; cp ax this) n2
    · -- u inside the angle vow: against w being on v's side of ou
      exact absurd s2 (l9_9 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (inangle_ts ax.h3 ax.h4 ax.h6 ax.h7 n1 n2 k))
    · exact inangle_symm ax.h3 ax.h4 ax.h6 ax.h7 k
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, o0⟩ ⟨U, u0⟩ ⟨V, v0⟩ from n1)
  obtain ⟨Φ⟩ := aframe_exists axT
  have mk : ∀ {X Y : P} (hX : G.Cong X P0 X Q0) (hY : G.Cong Y P0 Y Q0),
      IsAng (G := G) X O Y (ang axT Φ ⟨X, hX⟩ ⟨O, o0⟩ ⟨Y, hY⟩) := fun hX hY =>
    ⟨P0, Q0, hPQ, axT, h9, Φ, ⟨_, hX⟩, ⟨O, o0⟩, ⟨_, hY⟩, rfl, rfl, rfl, rfl⟩
  rw [isAng_unique ax pf n1 k1 (mk u0 v0), isAng_unique ax pf n2 k2 (mk u0 w0),
    isAng_unique ax pf n3 k3 (mk w0 v0)]
  exact Φ.ameas_add axT h9 (A := ⟨U, u0⟩) (B := ⟨O, o0⟩) (C := ⟨V, v0⟩) (X := ⟨W, w0⟩) n1 n2 n3
    ((inangle_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7).2 inA)

include pf in
/-- At a point d of the arc bc the two angles make 2R. -/
theorem dih_flat {O A B C D : P} {a b : ℝ} (h : Solid4 G O A B C) (s : OnArc G O B C D)
    (ha : IsDih G O D A B a) (hb : IsDih G O D A C b) : a + b = 2 := by
  have hD : Solid4 G O D A B := (h.arc ax s).swap23.swap12
  have hDC : Solid4 G O D A C := ((h.swap23).arc ax (s.symm ax)).swap23.swap12
  have nB := hD.swap23.ncol ax hn
  have nC := hDC.swap23.ncol ax hn
  obtain ⟨B', b1, hB'⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 B O
  have nB' := (hD.beyond ax hn hB'.symm b1).swap23.ncol ax hn
  obtain ⟨X, bX, -, -, o⟩ := s
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
  have t1 : G.TS O D B C := ⟨nB, nC, X, by cp ax cX, bX⟩
  have t2 : G.TS O D B B' := ⟨nB, nB', O, cll ax _ _, b1⟩
  have os : G.OS O D B' C := ⟨B, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t2, ts_symm ax.h3 ax.h4 ax.h6 ax.h7 t1⟩
  have k := dih_side ax (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (hD.ncol ax hn)) os (dih_supp ax hup hn pf hD hB'.symm b1 ha)
  have := dih_unique ax hup hn pf hDC k hb
  linarith

end Dihedral

/-! ### The area of a triangle on the sphere, by its properties -/

section SphArea

/-- **A triangle abc on the sphere about o through r**: the vertices are on the sphere, and o, a, b, c are
not in one plane. -/
structure SphTri (T : Tarski P) (O R A B C : P) : Prop where
  a : T.Cong O A O R
  b : T.Cong O B O R
  c : T.Cong O C O R
  solid : Solid4 T O A B C

/-- **An area for the triangles of the sphere** about o through r, by its properties: the order of the
vertices does not matter, triangles with equal chords have equal areas, areas are positive, and an arc
from a to a point d of the side bc cuts the area into two parts. -/
structure IsSphArea (T : Tarski P) (O R : P) (μ : P → P → P → ℝ) : Prop where
  rot : ∀ {A B C : P}, SphTri T O R A B C → μ A B C = μ B C A
  swap : ∀ {A B C : P}, SphTri T O R A B C → μ A B C = μ B A C
  congr : ∀ {A B C A' B' C' : P}, SphTri T O R A B C → SphTri T O R A' B' C' → T.Cong A B A' B' →
    T.Cong B C B' C' → T.Cong A C A' C' → μ A B C = μ A' B' C'
  pos : ∀ {A B C : P}, SphTri T O R A B C → 0 < μ A B C
  add : ∀ {A B C D : P}, SphTri T O R A B C → T.Cong O D O R → OnArc T O B C D →
    μ A B C = μ A B D + μ A D C

theorem SphTri.swap12 {O R A B C : P} (h : SphTri G O R A B C) : SphTri G O R B A C :=
  ⟨h.b, h.a, h.c, h.solid.swap12⟩

theorem SphTri.swap23 {O R A B C : P} (h : SphTri G O R A B C) : SphTri G O R A C B :=
  ⟨h.a, h.c, h.b, h.solid.swap23⟩

theorem IsSphArea.swap23 {O R A B C : P} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : SphTri G O R A B C) : μ A B C = μ A C B := by
  rw [hμ.rot h, hμ.rot h.swap23]
  exact hμ.swap h.swap12.swap23

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

theorem mid_ne {O A A' : P} (hA : A ≠ O) (m : G.Midpoint O A A') : A' ≠ O := fun e => by
  rw [e] at m; exact hA (ax.h3 _ _ _ m.2)

theorem on_mid {O R A A' : P} (m : G.Midpoint O A A') (h : G.Cong O A O R) : G.Cong O A' O R := by
  have := m.2; exact cong_trans ax.h1 ax.h2 (by cg ax this) h

include hn in
/-- The triangle with the antipode of c. -/
theorem SphTri.anti {O R A B C C' : P} (h : SphTri G O R A B C) (m : G.Midpoint O C C') :
    SphTri G O R A B C' :=
  ⟨h.a, h.b, on_mid ax m h.c, h.solid.beyond ax hn
    (mid_ne ax (ncne ax (h.solid.swap23.ncol ax hn)).2.1.symm m) m.1⟩

theorem onArc_of_inangle {O A B X : P} (nA : ¬ G.Col O A X) (nB : ¬ G.Out O B X) (n : ¬ G.Col O A B)
    (h : G.InAngle X A O B) : OnArc G O A B X := by
  obtain ⟨-, -, -, Y, b, o⟩ := h
  rcases o with e | o
  · exact absurd (by rw [e] at b; cb ax b) n
  · exact ⟨Y, b, fun e => nA (by rw [e] at o; exact col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o), fun e => nB (by rw [e] at o; exact o), o⟩

theorem lune_step {O R A A' B B1 C : P} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : SphTri G O R A B C) (h1 : SphTri G O R A B1 C) (g : SphTri G O R A' B C) (g1 : SphTri G O R A' B1 C)
    (s : OnArc G O A B B1) (s' : OnArc G O A' B1 B) : μ A B C + μ A' B C = μ A B1 C + μ A' B1 C := by
  have hC := h.swap23.swap12
  have gC := g1.swap23.swap12
  have k1 := hμ.add hC h1.b s
  have k2 := hμ.add gC h.b s'
  have t : SphTri G O R C B B1 := ⟨h.c, h.b, h1.b, h.solid.swap12.swap23.swap12.arc ax (s.symm ax)⟩
  have e := hμ.swap23 t
  have r : ∀ {X Y : P}, SphTri G O R X Y C → μ C X Y = μ X Y C := fun k => hμ.rot k.swap23.swap12
  rw [r h, r h1] at k1
  rw [r g1, r g] at k2
  linarith

include hup hn in
/-- **A side of a lune may be moved along its half circle.** -/
theorem lune_slide {O R A A' B B1 C : P} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : SphTri G O R A B C) (m : G.Midpoint O A A') (e1 : G.Cong O B1 O R) (s : G.OS O A B B1) :
    SphTri G O R A B1 C ∧ μ A B C + μ A' B C = μ A B1 C + μ A' B1 C := by
  have n := h.solid.ncol ax hn
  have hOA := (ncne ax n).1
  have n1 : ¬ G.Col O A B1 := by obtain ⟨_, -, t⟩ := s; exact t.1
  have h1 : SphTri G O R A B1 C := ⟨h.a, e1, h.c, fun ⟨P0, Q0, a, b, c, d, e⟩ =>
    h.solid ⟨P0, Q0, a, b, c, os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA b c d s, e⟩⟩
  have g : SphTri G O R A' B C := (h.swap12.swap23.anti ax hn m).swap23.swap12
  have g1 : SphTri G O R A' B1 C := (h1.swap12.swap23.anti ax hn m).swap23.swap12
  refine ⟨h1, ?_⟩
  by_cases hB : B = B1
  · rw [hB]
  have no : ¬ G.Out O B B1 := fun o =>
    hB (out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o (cong_trans ax.h1 ax.h2 h.b (cong_symm ax.h1 ax.h2 e1)))
  have no' : ¬ G.Out O B1 B := fun o => no (out_symm o)
  have hA' := mid_ne ax hOA.symm m
  have n' := g.solid.ncol ax hn
  have n1' := g1.solid.ncol ax hn
  obtain ⟨P0, Q0, hPQ, a, b, c⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O A B
  rcases os_inangle3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ b a c (os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA a b c (os_symm s)) n n1 s with k | k | k
  · exact absurd k no
  · have k' := inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n k m.1 hA'
    exact (lune_step ax hμ h1 h g1 g (onArc_of_inangle ax n no' n1 k)
      (onArc_of_inangle ax n1' no n' k')).symm
  · have k' := inangle_supp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n1 k m.1 hA'
    exact lune_step ax hμ h h1 g g1 (onArc_of_inangle ax n1 no n k) (onArc_of_inangle ax n' no' n1' k')

omit ax in
/-- The lune at a with the edge aa′ is given in its normal place: u, v at right angles to oa. -/
structure Quarter (T : Tarski P) (O R A U V : P) (a : ℝ) : Prop where
  tri : SphTri T O R A U V
  pU : T.Per A O U
  pV : T.Per A O V
  ang : IsAng (G := T) U O V a

variable {f : P → P → ℝ} (pf : PrLen G f)

include hup hn pf in
theorem lune_quarter {O R A A' B C : P} {a : ℝ} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : SphTri G O R A B C) (m : G.Midpoint O A A') (ha : IsDih G O A B C a) :
    ∃ U V, Quarter G O R A U V a ∧ μ A B C + μ A' B C = μ A U V + μ A' U V := by
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn h.solid
  have n := h.solid.ncol ax hn
  obtain ⟨hOA, hOB, -⟩ := ncne ax n
  have hOR : O ≠ R := fun e => hOA (by have := h.a; rw [← e] at this; exact ax.h3 _ _ _ this)
  have mk : ∀ {U B : P}, (∀ W, G.Col O A W → G.Per W O U) → G.OS O A B U → ∃ U', G.Cong O U' O R ∧
      (∀ W, G.Col O A W → G.Per W O U') ∧ G.OS O A B U' := by
    intro U B p s
    have nU : ¬ G.Col O A U := by obtain ⟨_, -, t⟩ := s; exact t.1
    have hU := (ncne ax nU).2.1
    obtain ⟨U', o, e⟩ := LFrame.ray_pt ax hU.symm hOR
    have cU := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨U', e, fun W c => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (p W c)) hU.symm (by cp ax cU)),
      os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 s (cll ax _ _) (out_symm o)⟩
  obtain ⟨U1, eU, qU, tU⟩ := mk pU sU
  obtain ⟨V1, eV, qV, tV⟩ := mk pV sV
  obtain ⟨h1, k1⟩ := lune_slide ax hup hn hμ h m eU tU
  obtain ⟨h2, k2⟩ := lune_slide ax hup hn hμ h1.swap23 m eV tV
  have g1 : SphTri G O R A' U1 C := (h1.swap12.swap23.anti ax hn m).swap23.swap12
  have g2 : SphTri G O R A' V1 U1 := (h2.swap12.swap23.anti ax hn m).swap23.swap12
  refine ⟨U1, V1, ⟨h2.swap23, qU A (crr ax _ _), qV A (crr ax _ _),
    (dih_at ax hup hn pf h.solid qU qV tU tV).1 ha⟩, ?_⟩
  rw [k1, hμ.swap23 h1, hμ.swap23 g1, k2, hμ.swap23 h2, hμ.swap23 g2]

include hup hn pf in
/-- Lunes of the same angle have the same area. -/
theorem quarter_congr {O R A A1 U V U1 V1 : P} {a : ℝ} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : Quarter G O R A U V a) (h1 : Quarter G O R A1 U1 V1 a) : μ A U V = μ A1 U1 V1 := by
  have _ := hup
  have t : ∀ {X Y : P}, G.Cong O X O R → G.Cong O Y O R → G.Cong O X O Y := fun a b =>
    cong_trans ax.h1 ax.h2 a (cong_symm ax.h1 ax.h2 b)
  have t' : ∀ {X Y : P}, G.Cong O X O R → G.Cong O Y O R → G.Cong X O Y O := fun a b => by
    have := t a b; cg ax this
  have n : ¬ G.Col O U V := (h.tri.solid.swap12.swap23).ncol ax hn
  have n1 : ¬ G.Col O U1 V1 := (h1.tri.solid.swap12.swap23).ncol ax hn
  have k := conga_of_isAng ax pf n n1 h.ang h1.ang
  exact hμ.congr h.tri h1.tri (l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.pU h1.pU (t' h.tri.a h1.tri.a) (t h.tri.b h1.tri.b))
    (k.2.2.2.2 U V U1 V1 (orefl ax k.1) (orefl ax k.2.1) (orefl ax k.2.2.1) (orefl ax k.2.2.2.1)
      (t h.tri.b h1.tri.b) (t h.tri.c h1.tri.c))
    (l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h.pV h1.pV (t' h.tri.a h1.tri.a) (t h.tri.c h1.tri.c))

include hn in
theorem Quarter.anti {O R A A' U V : P} {a : ℝ} (h : Quarter G O R A U V a) (m : G.Midpoint O A A') :
    Quarter G O R A' U V a := by
  have hOA := (ncne ax (h.tri.solid.ncol ax hn)).1
  have c : G.Col O A A' := by have := m.1; cb ax this
  exact ⟨(h.tri.swap12.swap23.anti ax hn m).swap23.swap12, per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pU hOA.symm c,
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h.pV hOA.symm c, h.ang⟩

include hup hn pf in
/-- **The area of a lune**: it is twice the triangle in the normal place. -/
theorem lune_area {O R A A' B C A1 U1 V1 : P} {a : ℝ} {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ)
    (h : SphTri G O R A B C) (m : G.Midpoint O A A') (ha : IsDih G O A B C a)
    (q : Quarter G O R A1 U1 V1 a) : μ A B C + μ A' B C = 2 * μ A1 U1 V1 := by
  obtain ⟨U, V, k, e⟩ := lune_quarter ax hup hn pf hμ h m ha
  rw [e, quarter_congr ax hup hn pf hμ k q, quarter_congr ax hup hn pf hμ (k.anti ax hn m) q]; ring

include hup hn in
/-- A right angle at o over two directions of a plane is off the plane. -/
theorem solid_of_perp {O A U V : P} (hA : A ≠ O) (n : ¬ G.Col O U V) (pU : G.Per A O U) (pV : G.Per A O V) :
    Solid4 G O A U V := by
  have _ := hn
  rintro ⟨P0, Q0, hPQ, o, a, u, v⟩
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨O, o⟩ ⟨U, u⟩ ⟨V, v⟩ from n)
  have k := per_per_col axT.h1 axT.h2 axT.h3 axT.h5 axT.h6 h9 (A := ⟨U, u⟩) (B := ⟨V, v⟩) (C := ⟨A, a⟩)
    (X := ⟨O, o⟩) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pU)) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pV))
    (fun e => hA (congrArg Subtype.val e).symm)
  have k' : G.Col U V O := k
  exact n (by cp ax k')

include hup hn pf in
/-- Every angle between 0 and 2R occurs. -/
theorem quarter_exists {O R : P} (hOR : O ≠ R) {a : ℝ} (a0 : 0 < a) (a2 : a < 2) :
    ∃ A U V, Quarter G O R A U V a := by
  obtain ⟨Φ0⟩ := aframe_exists ax
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Φ0.O Φ0.A0 Φ0.E0
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨Φ0.O, h1⟩ ⟨Φ0.A0, h2⟩ ⟨Φ0.E0, h3⟩ from Φ0.nE)
  obtain ⟨Φ⟩ := aframe_exists axT
  obtain ⟨Z, nZ, eZ⟩ := Φ.ameas_surj axT h9 a0 a2
  have iZ : IsAng (G := G) Φ.A0.1 Φ.O.1 Z.1 a := ⟨P0, Q0, hPQ, axT, h9, Φ, _, _, _, rfl, rfl, rfl, eZ.symm⟩
  obtain ⟨Y, nY⟩ : ∃ Y, ¬ G.Col O R Y := by
    by_contra k
    push Not at k
    exact Φ0.nE (c3 ax hOR (k _) (k _) (k _))
  obtain ⟨V0, g, os⟩ := l11_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (A := Φ.A0.1) (B := Φ.O.1) (C := Z.1) (D := R) (E := O) (Pp := Y) nZ hOR.symm nY
  have nV0 : ¬ G.Col O R V0 := by obtain ⟨_, t, -⟩ := os; exact t.1
  obtain ⟨V, oV, eV⟩ := LFrame.ray_pt ax (ncne ax nV0).2.1.symm hOR
  have cV := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oV
  have nV : ¬ G.Col O R V := fun k => nV0 (line_through ax hOR (cll ax _ _) k oV.1.symm cV)
  have g' := conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax g.1) (orefl ax g.2.1) (orefl ax hOR.symm) oV
  obtain ⟨b, hb⟩ := isAng_exists ax hup hn nV
  have e := isAng_conga ax pf nZ nV g' iZ hb
  obtain ⟨N, hN, pR, pV⟩ := hn O R V
  obtain ⟨A, oA, eA⟩ := LFrame.ray_pt ax hN hOR
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have p : ∀ {X : P}, G.Per X O N → G.Per A O X := fun k =>
    per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k) hN (by cp ax cA)
  exact ⟨A, R, V, ⟨eA, cong_refl ax.h1 ax.h2 O R, eV, solid_of_perp ax hup hn oA.1 nV (p pR) (p pV)⟩, p pR, p pV, e ▸ hb⟩

include hup hn in
/-- In the normal place the angle at a is uov. -/
theorem Quarter.dih {O R A U V : P} {a : ℝ} (h : Quarter G O R A U V a) : IsDih G O A U V a := by
  have _ := hup
  have n := h.tri.solid.ncol ax hn
  have hOA := (ncne ax n).1
  exact ⟨O, U, V, cll ax _ _, foot_all ax hOA (cll ax _ _) (crr ax _ _) hOA.symm h.pU,
    foot_all ax hOA (cll ax _ _) (crr ax _ _) hOA.symm h.pV, os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n,
    os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (h.tri.solid.swap23.ncol ax hn), h.ang⟩

include hup hn pf in
/-- Cutting an angle. -/
theorem quarter_cut {O R A U V : P} {a b : ℝ} (h : Quarter G O R A U V (a + b)) (a0 : 0 < a) (b0 : 0 < b) :
    ∃ D, OnArc G O U V D ∧ Quarter G O R A U D a ∧ Quarter G O R A D V b := by
  have n : ¬ G.Col O U V := (h.tri.solid.swap12.swap23).ncol ax hn
  obtain ⟨hOU, hOV, -⟩ := ncne ax n
  have hOR : O ≠ R := fun e => hOU (by have := h.tri.b; rw [← e] at this; exact ax.h3 _ _ _ this)
  obtain ⟨P0, Q0, hPQ, axT, h9, Φ, u, o, v, eu, eo, ev, e⟩ := h.ang
  subst eu eo ev
  have lt : a < ang axT Φ u o v := by rw [← e]; linarith
  obtain ⟨z, bz, hz, mz⟩ := Φ.ameas_ivt axT h9 (U := u) (B := o) (V := v) n a0 lt
  have bz' : G.Bet u.1 z.1 v.1 := bz
  have hzu : z.1 ≠ u.1 := fun k => hz (Subtype.ext k)
  have hzv : z.1 ≠ v.1 := fun k => by
    have : z = v := Subtype.ext k
    rw [this] at mz; exact lt.ne mz.symm
  have nz : ¬ G.Col o.1 u.1 z.1 := ncol_seg ax n bz' hzu
  have iz : IsAng (G := G) u.1 o.1 z.1 a := ⟨P0, Q0, hPQ, axT, h9, Φ, u, o, z, rfl, rfl, rfl, mz.symm⟩
  obtain ⟨D, oD, eD⟩ := LFrame.ray_pt ax (ncne ax nz).2.1.symm hOR
  have cD := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oD
  have arc : OnArc G o.1 u.1 v.1 D := ⟨z.1, bz', hzu, hzv, out_symm oD⟩
  have nD : ¬ G.Col o.1 u.1 D := fun k => nz (line_through ax hOU (cll ax _ _) k oD.1.symm cD)
  obtain ⟨a', ha'⟩ := isAng_exists ax hup hn nD
  have ea := isAng_conga ax pf nz nD (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hOU.symm (ncne ax nz).2.1.symm)
    (orefl ax hOU.symm) (orefl ax (ncne ax nz).2.1.symm) (orefl ax hOU.symm) oD) iz ha'
  rw [← ea] at ha'
  have pD : G.Per A o.1 D := by
    obtain ⟨P1, Q1, -, a1, a2, a3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn o.1 u.1 v.1
    obtain ⟨P2, Q2, hP2, o2, u2, v2⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn o.1 u.1 v.1
    have z2 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col u.1 v.1 z.1 by cb ax bz') (ncne ax n).2.2 u2 v2
    exact normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hP2 o2 u2 v2 (fun k => n (by cp ax k))
      (ncne ax (h.tri.solid.ncol ax hn)).1.symm h.pU h.pV D
      (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col o.1 z.1 D by cp ax cD) (ncne ax nz).2.1 o2 z2)
  have t1 : SphTri G o.1 R A u.1 D := ⟨h.tri.a, h.tri.b, eD, h.tri.solid.arc ax arc⟩
  have t2 : SphTri G o.1 R A D v.1 := ⟨h.tri.a, eD, h.tri.c, (h.tri.solid.swap23.arc ax (arc.symm ax)).swap23⟩
  have q1 : Quarter G o.1 R A u.1 D a := ⟨t1, h.pU, pD, ha'⟩
  have nD2 : ¬ G.Col o.1 D v.1 := (t2.solid.swap12.swap23).ncol ax hn
  obtain ⟨b', hb'⟩ := isAng_exists ax hup hn nD2
  have q2 : Quarter G o.1 R A D v.1 b' := ⟨t2, pD, h.pV, hb'⟩
  have := dih_add ax hup hn pf h.tri.solid arc (h.dih ax hup hn) (q1.dih ax hup hn) (q2.dih ax hup hn)
  have eb : b' = b := by linarith
  exact ⟨D, arc, q1, eb ▸ q2⟩

include hup hn pf in
/-- **The area of a lune is as its angle.** -/
theorem lune_linear {O R : P} (hOR : O ≠ R) {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ) :
    ∃ k : ℝ, 0 < k ∧ ∀ {A U V : P} {a : ℝ}, Quarter G O R A U V a → μ A U V = k * a := by
  have ex : ∀ a : ℝ, ∃ c : ℝ, ∀ {A U V : P}, Quarter G O R A U V a → μ A U V = c := fun a => by
    by_cases h : ∃ A U V, Quarter G O R A U V a
    · obtain ⟨A, U, V, h⟩ := h
      exact ⟨_, fun q => quarter_congr ax hup hn pf hμ q h⟩
    · exact ⟨0, fun q => absurd ⟨_, _, _, q⟩ h⟩
  choose g hg using ex
  have rng : ∀ {A U V a}, Quarter G O R A U V a → 0 < a ∧ a < 2 := fun q =>
    dih_range ax hup hn pf q.tri.solid (q.dih ax hup hn)
  have gp : ∀ {a}, 0 < a → a < 2 → 0 < g a := fun a0 a2 => by
    obtain ⟨A, U, V, q⟩ := quarter_exists ax hup hn pf hOR a0 a2
    rw [← hg _ q]; exact hμ.pos q.tri
  have ga : ∀ {a b}, 0 < a → 0 < b → a + b < 2 → g (a + b) = g a + g b := fun a0 b0 ab => by
    obtain ⟨A, U, V, q⟩ := quarter_exists ax hup hn pf hOR (add_pos a0 b0) ab
    obtain ⟨D, s, q1, q2⟩ := quarter_cut ax hup hn pf q a0 b0
    rw [← hg _ q, ← hg _ q1, ← hg _ q2]; exact hμ.add q.tri q1.tri.c s
  refine ⟨g 1, gp one_pos one_lt_two, fun {A U V a} q => ?_⟩
  obtain ⟨a0, a2⟩ := rng q
  rw [hg _ q]
  have x2 : max a 1 < 2 := max_lt a2 one_lt_two
  have x0 : 0 < max a 1 := lt_of_lt_of_le a0 (le_max_left _ _)
  have lin := fun {y : ℝ} (hy : 0 < y) (h : y ≤ max a 1) => additive_linear (h := g) x0
    (fun y y0 yx => gp y0 (lt_of_le_of_lt yx x2)) (fun y z y0 z0 yz => ga y0 z0 (lt_of_le_of_lt yz x2)) hy h
  rw [lin a0 (le_max_left _ _), lin one_pos (le_max_right _ _)]; ring

/-- The surface of the sphere, cut by the three great circles of the triangle abc into eight triangles. -/
def eight (μ : P → P → P → ℝ) (A A' B B' C C' : P) : ℝ :=
  μ A B C + μ A' B C + μ A B' C + μ A' B' C + (μ A B C' + μ A' B C' + μ A B' C' + μ A' B' C')

include hup hn pf in
/-- **The area is as the excess of the angles over 2R**, and the whole surface is as 8R. -/
theorem sph_excess {O R : P} (hOR : O ≠ R) {μ : P → P → P → ℝ} (hμ : IsSphArea G O R μ) :
    ∃ k : ℝ, 0 < k ∧ (∀ {A B C : P} {a b c : ℝ}, SphTri G O R A B C → IsDih G O A B C a →
      IsDih G O B C A b → IsDih G O C A B c → μ A B C = k * (a + b + c - 2)) ∧
      ∀ {A A' B B' C C' : P}, SphTri G O R A B C → G.Midpoint O A A' → G.Midpoint O B B' →
        G.Midpoint O C C' → eight μ A A' B B' C C' = k * 8 := by
  obtain ⟨k, k0, hk⟩ := lune_linear ax hup hn pf hOR hμ
  have L : ∀ {A A' B C : P} {a : ℝ}, SphTri G O R A B C → G.Midpoint O A A' → IsDih G O A B C a →
      μ A B C + μ A' B C = 2 * (k * a) := fun h m ha => by
    obtain ⟨a0, a2⟩ := dih_range ax hup hn pf h.solid ha
    obtain ⟨A1, U, V, q⟩ := quarter_exists ax hup hn pf hOR a0 a2
    rw [lune_area ax hup hn pf hμ h m ha q, hk q]
  have supp : ∀ {A B C C' : P} {a : ℝ}, SphTri G O R A B C → G.Midpoint O C C' → IsDih G O A B C a →
      IsDih G O A B C' (2 - a) := fun h m ha =>
    dih_supp ax hup hn pf h.solid (mid_ne ax (ncne ax (h.solid.swap23.ncol ax hn)).2.1.symm m) m.1 ha
  refine ⟨k, k0, fun {A B C a b c} h ha hb hc => ?_, fun {A A' B B' C C'} h mA mB mC => ?_⟩
  · obtain ⟨A', mA⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O A
    obtain ⟨B', mB⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O B
    obtain ⟨C', mC⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O C
    have hB := h.swap12.swap23
    have hC := h.swap23.swap12
    have l1 := L h mA ha
    have l2 := L hB mB hb
    have l3 := L hC mC hc
    have tB : SphTri G O R A B' C := (h.swap23.anti ax hn mB).swap23
    have tC : SphTri G O R A B C' := h.anti ax hn mC
    have tAB : SphTri G O R A' B' C := (tB.swap12.swap23.anti ax hn mA).swap23.swap12
    have l4 := L tB mA (dih_swap ax hup hn pf tB.solid.swap23
      (supp h.swap23 mB (dih_swap ax hup hn pf h.solid ha)))
    have e1 : μ A' B' C = μ A B C' := hμ.congr tAB tC (cong_symm ax.h1 ax.h2 (l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mA mB))
      (cong_symm ax.h1 ax.h2 (l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mB (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mC)))
      (cong_symm ax.h1 ax.h2 (l7_13 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 mA (midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 mC)))
    have r2 : μ B' C A = μ A B' C := (hμ.rot tB).symm
    have r3 : μ C' A B = μ A B C' := hμ.rot tC.swap23.swap12
    rw [← hμ.rot h, r2] at l2
    rw [hμ.rot hC, r3] at l3
    rw [e1] at l4
    linarith
  · obtain ⟨a, ha⟩ := dih_exists ax hup hn pf h.solid
    have hB : SphTri G O R A B' C := (h.swap23.anti ax hn mB).swap23
    have hbB : IsDih G O A B' C (2 - a) := dih_swap ax hup hn pf hB.solid.swap23
      (supp h.swap23 mB (dih_swap ax hup hn pf h.solid ha))
    have l1 := L h mA ha
    have l2 := L hB mA hbB
    have l3 := L (h.anti ax hn mC) mA (supp h mC ha)
    have l4 := L (hB.anti ax hn mC) mA (supp hB mC hbB)
    unfold eight
    linarith

end SphArea

/-! ### The excess is an area -/

section Excess

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {f : P → P → ℝ} (pf : PrLen G f)

/-- **Three angles of a spherical triangle make more than 2R**, by the law of cosines alone: x, y, z are
the cosines of the sides, p, q, r their sines, and a, b, c the angles. -/
theorem excess_pos {x y z p q r a b c : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (px : p ^ 2 = 1 - x ^ 2)
    (qy : q ^ 2 = 1 - y ^ 2) (rz : r ^ 2 = 1 - z ^ 2) (a0 : 0 < a) (b0 : 0 < b)
    (b1 : b < Real.pi) (c0 : 0 < c) (c1 : c < Real.pi) (ha : x = y * z + q * r * Real.cos a)
    (hb : y = z * x + r * p * Real.cos b) (hc : z = x * y + p * q * Real.cos c) : Real.pi < a + b + c := by
  by_contra k
  push Not at k
  have sb := Real.sin_pos_of_pos_of_lt_pi b0 b1
  have sc := Real.sin_pos_of_pos_of_lt_pi c0 c1
  have x1 : x < 1 := by nlinarith [pow_pos hp 2]
  have ib := Real.sin_sq_add_cos_sq b
  have ic := Real.sin_sq_add_cos_sq c
  -- the determinant of the three sides
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z := ⟨_, rfl⟩
  have eb : (r * p * Real.sin b) ^ 2 = D := by
    have : (r * p * Real.cos b) ^ 2 = (y - z * x) ^ 2 := by rw [show r * p * Real.cos b = y - z * x by linarith]
    have e : (r * p * Real.sin b) ^ 2 = r ^ 2 * p ^ 2 - (r * p * Real.cos b) ^ 2 := by
      linear_combination r ^ 2 * p ^ 2 * ib
    rw [e, this, rz, px, hD]; ring
  have ec : (p * q * Real.sin c) ^ 2 = D := by
    have : (p * q * Real.cos c) ^ 2 = (z - x * y) ^ 2 := by rw [show p * q * Real.cos c = z - x * y by linarith]
    have e : (p * q * Real.sin c) ^ 2 = p ^ 2 * q ^ 2 - (p * q * Real.cos c) ^ 2 := by
      linear_combination p ^ 2 * q ^ 2 * ic
    rw [e, this, qy, px, hD]; ring
  have u : 0 < r * p * Real.sin b := by positivity
  have v : 0 < p * q * Real.sin c := by positivity
  have uv : r * p * Real.sin b = p * q * Real.sin c := (sq_eq_sq₀ u.le v.le).1 (eb.trans ec.symm)
  have D0 : 0 < D := eb ▸ pow_pos u 2
  have prod : (r * p * Real.sin b) * (p * q * Real.sin c) = D := by rw [← uv, ← sq, eb]
  -- cos a < - cos (b + c)
  have key : p ^ 2 * (q * r) * (Real.cos a + Real.cos (b + c)) = (x - 1) * D := by
    have h1 : p ^ 2 * (q * r * Real.cos a) = (1 - x ^ 2) * (x - y * z) := by
      rw [px, show q * r * Real.cos a = x - y * z by linarith]
    have h2 : (r * p * Real.cos b) * (p * q * Real.cos c) = (y - z * x) * (z - x * y) := by
      rw [show r * p * Real.cos b = y - z * x by linarith, show p * q * Real.cos c = z - x * y by linarith]
    rw [Real.cos_add]
    linear_combination h1 + h2 - prod + (x : ℝ) * (-hD)
  have neg : Real.cos a + Real.cos (b + c) < 0 := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ p ^ 2 * (q * r) * (Real.cos a + Real.cos (b + c)) := by positivity
    rw [key] at h1
    have : (x - 1) * D < 0 := mul_neg_of_neg_of_pos (by linarith) D0
    linarith
  have m : Real.cos (Real.pi - (b + c)) ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi a0.le (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at m
  linarith

/-- The excess over 2R of the three angles, in right angles. -/
noncomputable def excess (G : Tarski P) (O A B C : P) : ℝ := by
  classical
  exact if h : ∃ e a b c, IsDih G O A B C a ∧ IsDih G O B C A b ∧ IsDih G O C A B c ∧ e = a + b + c - 2
    then h.choose else 0

include ax hup hn pf

theorem excess_eq {O A B C : P} {a b c : ℝ} (h : Solid4 G O A B C) (ha : IsDih G O A B C a)
    (hb : IsDih G O B C A b) (hc : IsDih G O C A B c) : excess G O A B C = a + b + c - 2 := by
  have k : ∃ e a b c, IsDih G O A B C a ∧ IsDih G O B C A b ∧ IsDih G O C A B c ∧ e = a + b + c - 2 :=
    ⟨_, a, b, c, ha, hb, hc, rfl⟩
  unfold excess
  split
  swap
  · rename_i no; exact absurd k no
  rename_i k'
  obtain ⟨a', b', c', ha', hb', hc', e⟩ := k'.choose_spec
  rw [e, dih_unique ax hup hn pf h ha ha', dih_unique ax hup hn pf h.swap12.swap23 hb hb',
    dih_unique ax hup hn pf h.swap23.swap12 hc hc']

theorem excess_spec {O A B C : P} (h : Solid4 G O A B C) : ∃ a b c, IsDih G O A B C a ∧
    IsDih G O B C A b ∧ IsDih G O C A B c ∧ excess G O A B C = a + b + c - 2 := by
  obtain ⟨a, ha⟩ := dih_exists ax hup hn pf h
  obtain ⟨b, hb⟩ := dih_exists ax hup hn pf h.swap12.swap23
  obtain ⟨c, hc⟩ := dih_exists ax hup hn pf h.swap23.swap12
  exact ⟨a, b, c, ha, hb, hc, excess_eq ax hup hn pf h ha hb hc⟩

/-- **Side, side, side on the sphere**: equal chords, equal angles. -/
theorem dih_sss {O R A B C A' B' C' : P} {a a' : ℝ} (h : SphTri G O R A B C) (h' : SphTri G O R A' B' C')
    (e1 : G.Cong A B A' B') (e2 : G.Cong B C B' C') (e3 : G.Cong A C A' C') (ha : IsDih G O A B C a)
    (ha' : IsDih G O A' B' C' a') : a = a' := by
  have t : ∀ {X Y : P}, G.Cong O X O R → G.Cong O Y O R → G.Cong O X O Y := fun a b =>
    cong_trans ax.h1 ax.h2 a (cong_symm ax.h1 ax.h2 b)
  have n1 := (h.solid.swap12.swap23).ncol ax hn
  have n2 := h.solid.swap23.ncol ax hn
  have n3 := h.solid.ncol ax hn
  have m1 := (h'.solid.swap12.swap23).ncol ax hn
  have m2 := h'.solid.swap23.ncol ax hn
  have m3 := h'.solid.ncol ax hn
  obtain ⟨x, hx⟩ := isAng_exists ax hup hn n1
  obtain ⟨y, hy⟩ := isAng_exists ax hup hn n2
  obtain ⟨z, hz⟩ := isAng_exists ax hup hn n3
  obtain ⟨x', hx'⟩ := isAng_exists ax hup hn m1
  obtain ⟨y', hy'⟩ := isAng_exists ax hup hn m2
  obtain ⟨z', hz'⟩ := isAng_exists ax hup hn m3
  have ex := isAng_cong ax pf n1 m1 (t h.b h'.b) (t h.c h'.c) e2 hx hx'
  have ey := isAng_cong ax pf n2 m2 (t h.a h'.a) (t h.c h'.c) e3 hy hy'
  have ez := isAng_cong ax pf n3 m3 (t h.a h'.a) (t h.b h'.b) e1 hz hz'
  subst ex ey ez
  have k := sphere_cos ax hup hn pf h.solid hx hy hz ha
  have k' := sphere_cos ax hup hn pf h'.solid hx' hy' hz' ha'
  obtain ⟨-, y0, y2⟩ := isAng_pr ax pf n2 hy
  obtain ⟨-, z0, z2⟩ := isAng_pr ax pf n3 hz
  obtain ⟨a0, a2⟩ := dih_range ax hup hn pf h.solid ha
  obtain ⟨b0, b2⟩ := dih_range ax hup hn pf h'.solid ha'
  have pi0 := half_pos Real.pi_pos
  have sp : ∀ {x : ℝ}, 0 < x → x < 2 → 0 < Real.sin (Real.pi / 2 * x) := fun h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 h1) (by linarith [mul_lt_mul_of_pos_left h2 pi0])
  exact cos_right_inj a0 a2 b0 b2
    (mul_left_cancel₀ (mul_pos (sp y0 y2) (sp z0 z2)).ne' (by linarith))

theorem excess_gt {O A B C : P} (h : Solid4 G O A B C) : 0 < excess G O A B C := by
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h
  have hB := h.swap12.swap23
  have hC := h.swap23.swap12
  have n1 := hB.ncol ax hn
  have n2 := hC.ncol ax hn
  have n3 := h.ncol ax hn
  obtain ⟨x, hx⟩ := isAng_exists ax hup hn n1
  obtain ⟨y, hy⟩ := isAng_exists ax hup hn n2
  obtain ⟨z, hz⟩ := isAng_exists ax hup hn n3
  have hx' := isAng_comm ax n1 hx
  have hy' := isAng_comm ax n2 hy
  have hz' := isAng_comm ax n3 hz
  have k1 := sphere_cos ax hup hn pf h hx hy' hz ha
  have k2 := sphere_cos ax hup hn pf hB hy hz' hx hb
  have k3 := sphere_cos ax hup hn pf hC hz hx' hy hc
  have pi0 := half_pos Real.pi_pos
  have r : ∀ {x : ℝ}, 0 < x ∧ x < 2 → 0 < Real.pi / 2 * x ∧ Real.pi / 2 * x < Real.pi := fun h =>
    ⟨mul_pos pi0 h.1, by linarith [mul_lt_mul_of_pos_left h.2 pi0]⟩
  have sp : ∀ {x : ℝ}, 0 < x ∧ x < 2 → 0 < Real.sin (Real.pi / 2 * x) := fun h =>
    Real.sin_pos_of_pos_of_lt_pi (r h).1 (r h).2
  have ra := r (dih_range ax hup hn pf h ha)
  have rb := r (dih_range ax hup hn pf hB hb)
  have rc := r (dih_range ax hup hn pf hC hc)
  have k := excess_pos (sp (isAng_pr ax pf n1 hx).2) (sp (isAng_pr ax pf n2 hy).2)
    (sp (isAng_pr ax pf n3 hz).2) (Real.sin_sq _) (Real.sin_sq _) (Real.sin_sq _) ra.1 rb.1 rb.2
    rc.1 rc.2 k1 k2 k3
  have : Real.pi / 2 * 2 < Real.pi / 2 * (a + b + c) := by linarith
  rw [e]; linarith [lt_of_mul_lt_mul_left this pi0.le]

/-- c and a point of the arc bc are on the same side of the plane through o, b and any edge. -/
theorem arc_side {O A B C D : P} (h : Solid4 G O A B C) (s : OnArc G O B C D) : G.OS O B C D := by
  have _ := pf
  have _ := hup
  have n := (h.swap12.swap23).ncol ax hn
  obtain ⟨X, b, h1, h2, o⟩ := s
  have hBC := (ncne ax n).2.2
  exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n) (crr ax _ _) ⟨hBC.symm, h1, Or.inr b⟩) (cll ax _ _) o

/-- **The excess is an area**, and so is every multiple of it. -/
theorem excess_area {O R : P} {k : ℝ} (k0 : 0 < k) : IsSphArea G O R (fun A B C => k * excess G O A B C) := by
  have sw : ∀ {A B C : P}, Solid4 G O A B C → ∀ {a : ℝ}, IsDih G O A B C a → IsDih G O A C B a :=
    fun h _ q => dih_swap ax hup hn pf h q
  refine ⟨fun {A B C} h => ?_, fun {A B C} h => ?_, fun {A B C A' B' C'} h h' e1 e2 e3 => ?_,
    fun h => mul_pos k0 (excess_gt ax hup hn pf h.solid), fun {A B C D} h hD s => ?_⟩
  · obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h.solid
    rw [e, excess_eq ax hup hn pf h.solid.swap12.swap23 hb hc ha]; ring
  · obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h.solid
    rw [e, excess_eq ax hup hn pf h.solid.swap12 (sw h.solid.swap12.swap23 hb) (sw h.solid ha)
      (sw h.solid.swap23.swap12 hc)]; ring
  · obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h.solid
    obtain ⟨a', b', c', ha', hb', hc', e'⟩ := excess_spec ax hup hn pf h'.solid
    rw [e, e', dih_sss ax hup hn pf h h' e1 e2 e3 ha ha',
      dih_sss ax hup hn pf h.swap12.swap23 h'.swap12.swap23 e2 (by cg ax e3) (by cg ax e1) hb hb',
      dih_sss ax hup hn pf h.swap23.swap12 h'.swap23.swap12 (by cg ax e3) e1 (by cg ax e2) hc hc']
  · have s1 := h.solid.arc ax s
    have s2 := (h.solid.swap23.arc ax (s.symm ax)).swap23
    obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h.solid
    obtain ⟨a1, b1, d1, ha1, hb1, hd1, e1⟩ := excess_spec ax hup hn pf s1
    obtain ⟨a2, d2, c2, ha2, hd2, hc2, e2⟩ := excess_spec ax hup hn pf s2
    have k1 := dih_add ax hup hn pf h.solid s ha ha1 ha2
    have k2 := dih_flat ax hup hn pf h.solid s hd1 (sw s2.swap12.swap23 hd2)
    have oB := arc_side ax hup hn pf h.solid s
    have oC := arc_side ax hup hn pf h.solid.swap23 (s.symm ax)
    have rA : ∀ {U : P}, ¬ G.Col O U A → G.OS O U A A := fun n => os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 n
    have k3 := dih_unique ax hup hn pf s1.swap12.swap23
      (dih_side ax oB (rA (h.solid.swap12.ncol ax hn)) hb) hb1
    have k4 := dih_unique ax hup hn pf s2.swap23.swap12
      (dih_side ax (rA (h.solid.swap23.swap12.ncol ax hn)) oC hc) hc2
    have := hD
    rw [e, e1, e2, k1, k3, k4, ← mul_add]; congr 1; linarith

omit pf in
/-- The circumference of a circle is positive. -/
theorem girth_pos (F : G.Frame) {O R : P} (hOR : O ≠ R) : 0 < LFrame.girth ax F O R := by
  obtain ⟨Φ⟩ := aframe_exists ax
  obtain ⟨Y, nY⟩ : ∃ Y, ¬ G.Col O R Y := by
    by_contra k
    push Not at k
    exact Φ.nE (c3 ax hOR (k _) (k _) (k _))
  have n : ¬ G.Col O Y R := fun k => nY (by cp ax k)
  obtain ⟨_, P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, -⟩ := isAng_exists ax hup hn n
  obtain ⟨H, cH, pH⟩ := foot_ex ax R O Y
  exact (isSin_circ ax hup hn F ⟨P0, Q0, hPQ, axT, h9, Φ, x, o, y, ex, eo, ey, rfl⟩ n cH pH).2

omit pf in
/-- **Bolyai, Appendix §42, the end: triangles on the sphere**, in absolute space.  "Eodem modo demonstratur
Δla in superficie sphaerica esse uti excessus summarum ∠lorum eorundem supra 2R.  Si 2 ∠li Δli sphaerici
recti fuerint, tertius z erit excessus dictus; est autem Δ istud (peripheria maxima p dicta) manifesto
= (z/2π)·(p²/2π) (§32. VI.); consequ. quodvis Δ, cujus ∠lorum excessus = e, est = ep²/4π²."

The sphere is about o through r, and p is the circumference of its great circle, for any unit of length.
An area is given by its properties (`IsSphArea`), and angles are counted in right angles.
1. Any area of triangles is as the excess, and the excess is positive.
2. If the eight triangles into which three great circles cut the sphere make together the surface p² : π
   of §32, VI, then a triangle whose angles make the excess e over 2R has the area ep² : 4π²;
3. in particular (z/2π)·(p²/2π), if two of its angles are right and the third is z.
4. There is one and only one such area. -/
theorem bolyai_42_sphere (F : G.Frame) {O R : P} (hOR : O ≠ R) :
    (∀ {μ : P → P → P → ℝ}, IsSphArea G O R μ → ∀ {A B C A' B' C' : P} {a b c a' b' c' : ℝ},
      SphTri G O R A B C → SphTri G O R A' B' C' →
      IsDih G O A B C a → IsDih G O B C A b → IsDih G O C A B c →
      IsDih G O A' B' C' a' → IsDih G O B' C' A' b' → IsDih G O C' A' B' c' →
      0 < a' + b' + c' - 2 ∧
        μ A B C / μ A' B' C' = (a + b + c - 2) / (a' + b' + c' - 2)) ∧
    (∀ {μ : P → P → P → ℝ}, IsSphArea G O R μ →
      (∃ A A' B B' C C', SphTri G O R A B C ∧ G.Midpoint O A A' ∧ G.Midpoint O B B' ∧ G.Midpoint O C C' ∧
        eight μ A A' B B' C C' = LFrame.girth ax F O R ^ 2 / Real.pi) →
      ∀ {A B C : P} {a b c : ℝ}, SphTri G O R A B C →
        IsDih G O A B C a → IsDih G O B C A b → IsDih G O C A B c →
        (∀ {e : ℝ}, e = Real.pi / 2 * (a + b + c - 2) →
          μ A B C = e * LFrame.girth ax F O R ^ 2 / (4 * Real.pi ^ 2)) ∧
        ∀ {z : ℝ}, z = Real.pi / 2 * a → b = 1 → c = 1 →
          μ A B C = z / (2 * Real.pi) * (LFrame.girth ax F O R ^ 2 / (2 * Real.pi))) ∧
    ∃ μ : P → P → P → ℝ, IsSphArea G O R μ ∧
      ∀ {A A' B B' C C' : P}, SphTri G O R A B C → G.Midpoint O A A' → G.Midpoint O B B' →
        G.Midpoint O C C' → eight μ A A' B B' C C' = LFrame.girth ax F O R ^ 2 / Real.pi := by
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  have pi0 := Real.pi_pos
  refine ⟨fun {μ} hμ {A B C A' B' C' a b c a' b' c'} h h' ha hb hc ha' hb' hc' => ?_,
    fun {μ} hμ w {A B C a b c} h ha hb hc => ?_, ?_⟩
  · obtain ⟨k, k0, K, -⟩ := sph_excess ax hup hn pf hOR hμ
    have g := excess_gt ax hup hn pf h'.solid
    rw [excess_eq ax hup hn pf h'.solid ha' hb' hc'] at g
    refine ⟨g, ?_⟩
    rw [K h ha hb hc, K h' ha' hb' hc', mul_div_mul_left _ _ k0.ne']
  · obtain ⟨k, k0, K, W⟩ := sph_excess ax hup hn pf hOR hμ
    obtain ⟨A1, A2, B1, B2, C1, C2, t, mA, mB, mC, e⟩ := w
    rw [W t mA mB mC] at e
    have ek : k = LFrame.girth ax F O R ^ 2 / (8 * Real.pi) := by
      rw [eq_div_iff pi0.ne'] at e
      rw [eq_div_iff (by positivity)]; linarith
    refine ⟨fun {e} he => ?_, fun {z} hz b1 c1 => ?_⟩
    · rw [K h ha hb hc, he, ek]; field_simp; ring
    · rw [K h ha hb hc, hz, ek, b1, c1]; field_simp; ring
  · have p0 : 0 < LFrame.girth ax F O R := girth_pos ax hup hn F hOR
    have k0 : 0 < LFrame.girth ax F O R ^ 2 / (8 * Real.pi) := by positivity
    have hμ := excess_area ax hup hn pf (O := O) (R := R) k0
    refine ⟨_, hμ, fun {A A' B B' C C'} h mA mB mC => ?_⟩
    obtain ⟨k, -, K, W⟩ := sph_excess ax hup hn pf hOR hμ
    rw [W h mA mB mC]
    obtain ⟨a, b, c, ha, hb, hc, e⟩ := excess_spec ax hup hn pf h.solid
    have g := excess_gt ax hup hn pf h.solid
    have q := K h ha hb hc
    rw [← e] at q
    rw [← mul_right_cancel₀ g.ne' q]; field_simp

end Excess

end Tarski
end Bolyai.Absolute
