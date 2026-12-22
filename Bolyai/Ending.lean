import Bolyai.OwnWay
import Bolyai.Ratio

/-!
# The end of the Appendix (§43) by Bolyai's own constructions

* `LFrame.tan_sq_37`: tang² z by §37, as the third proportional on an L-line of F;
* `root_angle`, `LFrame.F_sinOf`, `LFrame.x_on_F`: "poterit X per meras radices quadraticas
  exprimi, et (per §37) construi: habitoque X, (per §38) x ipsum determinari potest";
* `LFrame.bolyai_43_end`: the circle of radius cd is tang² z times eight triangles with the angles
  R, ½R, ¼R, all of it constructed with ruler and compass by §34, §37 and §38;
* `LFrame.bolyai_43_strips`: the unit of area by the strips of §32: bdcn : bacn = tang z : z, and
  thin strips are r · dx exactly if Δ = zi².
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### §43: tang² z by §37 -/

section Third

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) (F : G.Frame) (hS : ¬ G.SPar)
include ax h9 Φ hS

/-- **The third proportional, in Σ**: let edn be right at d.  Ruler and compass give t on ed beyond d with dt · ed = dn²: the
circle through e and n with its centre on ed meets ed again at t. -/
theorem third_prop {S : Set P} {E D N : P} (p : G.Per E D N) (hED : E ≠ D) (hDN : D ≠ N) (re : RC G S E) (rd : RC G S D)
    (rn : RC G S N) : ∃ T, RC G S T ∧ G.Bet E D T ∧ T ≠ D ∧ F.len ax D T * F.len ax E D = F.len ax D N ^ 2 := by
  have l1 := F.len_pos ax hED
  have l2 := F.len_pos ax hDN
  have py := pyth_plane ax h9 Φ F hS p
  have hEN : E ≠ N := fun k => by
    rw [← k, F.len_comm ax D E, F.len_self ax] at py
    nlinarith
  -- the centre o
  obtain ⟨O, oO, lO⟩ := ray_len ax F hED (show 0 < (F.len ax E D ^ 2 + F.len ax D N ^ 2) / (2 * F.len ax E D) by positivity)
  have cO := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oO
  have pO : G.Per O D N := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p hED (by cp ax cO)
  have py2 := pyth_plane ax h9 Φ F hS pO
  have hOD : F.len ax O D ^ 2 = (F.len ax E O - F.len ax E D) ^ 2 := by
    rcases oO.2.2 with b | b
    · rw [F.len_add ax b]; ring
    · rw [F.len_add ax b, F.len_comm ax O D]; ring
  have key : F.len ax E O * (2 * F.len ax E D) = F.len ax E D ^ 2 + F.len ax D N ^ 2 := by rw [lO]; field_simp
  have eON : G.Cong O E O N := by
    refine (F.cong_iff_len_eq ax).2 ((sq_eq_sq₀ (F.len_nonneg ax _ _) (F.len_nonneg ax _ _)).1 ?_)
    rw [py2, hOD, F.len_comm ax O E]
    linear_combination key
  obtain ⟨U, V, ru, rv, hUV, cUV, rf⟩ := rc_perp_bisect ax h9 re rn hEN eON
  have rO : RC G S O := by
    refine .ll re rd ru rv hED hUV (fun k => ?_) (by cp ax cO) cUV
    -- e is not on the bisector
    obtain ⟨X, cX, m, e⟩ := rf
    have cE : G.Col U V E := by
      have q1 := k.1
      have q2 := k.2
      exact c3 ax hED q1 q2 (cll ax _ _)
    have := e E cE
    exact hEN (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 this))
  obtain ⟨T, mT⟩ := reflect_exists ax.h1 ax.h2 ax.h4 O E
  have lT := F.len_add ax mT.1
  rw [← F.len_cong ax mT.2] at lT
  have hET : T ≠ E := fun k => by rw [k, F.len_self ax] at lT; linarith [F.len_pos ax oO.1.symm]
  have oT : G.Out E D T := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oO) (obet ax mT.1 oO.1)
  have big : F.len ax E D < F.len ax E T := by
    rw [lT]
    have : F.len ax E D * F.len ax E D < (F.len ax E O + F.len ax E O) * F.len ax E D := by nlinarith
    exact lt_of_mul_lt_mul_right this l1.le
  have b : G.Bet E D T := by
    rcases oT.2.2 with b | b
    · exact b
    · have := F.len_add ax b
      linarith [F.len_nonneg ax T D]
  have a := F.len_add ax b
  refine ⟨T, rc_reflect ax re rO mT, b, fun k => by rw [k] at big; exact lt_irrefl _ big, ?_⟩
  have e : F.len ax D T = F.len ax E O + F.len ax E O - F.len ax E D := by linarith
  rw [e]
  linear_combination key

end Third

section RcPoint

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {S : Set P}
include ax hup hn

/-- The point of F on the line of an axis through a constructed point is constructed. -/
theorem rc3_F_pt {A M U : P} (a : RC3 G S A) (m : RC3 G S M) (u : RC3 G S U) {x : {X : P // G.FSurf A M X}} {N : P} (i : IsAxis G A M x.1 N)
    (hAM : A ≠ M) (c : G.Col x.1 N U) : RC3 G S x.1 := by
  by_cases e : U = x.1
  · rw [← e]; exact u
  · exact rc3_axis_pt ax hup hn a m i u e (crr ax _ _) (c3 ax (isAxis_ne hAM i) c (cll ax _ _) (crr ax _ _))

/-- A perpendicular to the plane of three constructed points at one of them. -/
theorem rc3_plane_perp {C A B T P0 Q0 : P} (hPQ : P0 ≠ Q0) (cc : RC3 G S C) (ca : RC3 G S A) (cb : RC3 G S B) (ct : RC3 G S T)
    (n : ¬ G.Col C A B) (rC : G.Cong C P0 C Q0) (rA : G.Cong A P0 A Q0) (rB : G.Cong B P0 B Q0) (rT : ¬ G.Cong T P0 T Q0) :
    ∃ M, RC3 G S M ∧ M ≠ C ∧ ∀ W, G.Cong W P0 W Q0 → G.Per M C W := by
  obtain ⟨F0, cF, rF, pF⟩ := rc3_normal ax hup hn hPQ cc ca cb n rC rA rB ct rT
  have hTF : T ≠ F0 := fun e => rT (by rw [e]; exact rF)
  by_cases h : F0 = C
  · rw [h] at pF hTF; exact ⟨T, ct, hTF, pF⟩
  have nT : ¬ G.Col C F0 T := fun k => rT (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k (Ne.symm h) rC rF)
  obtain ⟨M, cM, hM, pM, sM⟩ := rc3_perp_side ax hup hn cc cF ct nT
  -- the normal at c, in the plane of c, f₀, t
  obtain ⟨W1, rW1, nW1⟩ : ∃ W0, G.Cong W0 P0 W0 Q0 ∧ ¬ G.Col F0 C W0 := by
    by_cases k : G.Col F0 C A
    · exact ⟨B, rB, fun k' => n (c3 ax h (crr ax _ _) k k')⟩
    · exact ⟨A, rA, k⟩
  obtain ⟨M', nM', eM', os, -⟩ := erect ax hup hn hPQ rF rC rW1 nW1 pF hTF hTF
  have hM' : M' ≠ C := fun e => hTF (by rw [e] at eM'; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eM'))
  obtain ⟨R, S', hRS, k1, k2, k3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C F0 T
  have q1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Ne.symm h) k1 k2 k3 (os_symm sM)
  have q2 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 h k2 k1 k3 (os_symm os)
  -- both are equally far from f₀ and its mirror image in c
  obtain ⟨F1, m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 C F0
  have hF : F0 ≠ F1 := fun e => h (by have b := m.1; rw [← e] at b; exact ax.h6 _ _ b)
  have eq : ∀ {X}, G.Per X C F0 → G.Cong X F0 X F1 := fun ⟨F2, m2, e⟩ => by
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 m] at e
  have c : G.Col C M' M := hup R S' C M' M F0 F1 hRS hF k2 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (Or.inl m.1) h k2 k1) k1 q2 q1 (by have := m.2; cg ax this)
    (eq (nM' F0 rF)) (eq (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pM F0 (crr ax _ _))))
  exact ⟨M, cM, hM, fun W hW => per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (nM' W hW) hM' (by cp ax c)⟩

end RcPoint

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame) {S : Set P}
include ax hup hn

/-- The figure on F with the squares of ○: cg ⊥ ca, n in the angle acg, h and k the feet of n.  In space ruler and compass
give, on one L-line of F, three points e, d, t, d between e and t, with arc dt : arc ed = (○hn : ○kn)². -/
theorem tan_sq_F (hS : G.SPar) {C A G' N H K T : P} (p : G.Per A C G') (hA : A ≠ C) (hG : G' ≠ C) (os : G.OS C A N G')
    (oH : G.Out C H A) (oK : G.Out C K G') (fH : ∀ U, G.Col C A U → G.Per U H N) (fK : ∀ U, G.Col C G' U → G.Per U K N)
    (cC : RC3 G S C) (cA : RC3 G S A) (cG : RC3 G S G') (cN : RC3 G S N) (cT : RC3 G S T)
    (nT : ¬ ∃ P0 Q0, P0 ≠ Q0 ∧ G.Cong C P0 C Q0 ∧ G.Cong A P0 A Q0 ∧ G.Cong G' P0 G' Q0 ∧ G.Cong T P0 T Q0) :
    ∃ (Pc : P) (e d t : {X : P // G.FSurf N Pc X}), N ≠ Pc ∧ (RC3 G S Pc ∧ RC3 G S e.1 ∧ RC3 G S d.1 ∧ RC3 G S t.1) ∧
      e ≠ d ∧ t ≠ d ∧ (geomF G N Pc).Bet e d t ∧ 0 < L.arcLen ax hup hn e.1 d.1 ∧
      L.arcLen ax hup hn d.1 t.1 = (L.rho ax hup hn H N / L.rho ax hup hn K N) ^ 2 * L.arcLen ax hup hn e.1 d.1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have nG : ¬ G.Col C A G' := by obtain ⟨_, -, t⟩ := os; exact t.1
  have nN : ¬ G.Col C A N := by obtain ⟨_, t, -⟩ := os; exact t.1
  obtain ⟨P0, Q0, hPQ, rC, rA, rG⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn C A G'
  have rT : ¬ G.Cong T P0 T Q0 := fun k => nT ⟨P0, Q0, hPQ, rC, rA, rG, k⟩
  have rN : G.Cong N P0 N Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hA.symm rC rA rG os
  obtain ⟨M, cM, hMC, norm⟩ := rc3_plane_perp ax hup hn hPQ cC cA cG cT nG rC rA rG rT
  obtain ⟨Pc, cP, hPc⟩ := rc3_par ax hup hn cC cM cN (fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm _ rN) (by cp ax k) with q | q
    · exact hMC q
    · exact (ncne ax nN).2.1 q.symm)
  have hNP : N ≠ Pc := hPc.2.1.symm
  obtain ⟨n, e, d, d', en, f1, ⟨J, f2⟩, ⟨J', f3⟩, q1, q2, q3, o, ⟨Ne, ie, ce⟩, Nd, id, cd⟩ :=
    F_rect ax hup hn p hA hG os oH oK fH fK hMC (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm A rA)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (norm G' rG)) hPc
  -- constructed points
  have cH := rc3_foot ax hup hn cC cA cN nN (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oH; cp ax this) fH
  have re := rc3_F_pt ax hup hn cN cP cC ie hNP ce
  have rd := rc3_F_pt ax hup hn cN cP cH id hNP cd
  -- F is a plane Σ, and the arcs are a length on it
  obtain ⟨hF, h9, nS⟩ := F_plane ax hup hn hNP
  obtain ⟨Φ⟩ := aframe_exists hF
  let F : (geomF G N Pc).Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs hF Φ.bA, Φ.hAp, (ncne hF Φ.nE).1⟩
  obtain ⟨k, k0, hk⟩ := L.F_arc_len ax hup hn hS hNP hF F
  have ne : ∀ {K J : P} {t : {X : P // G.FSurf N Pc X}}, G.CircFig K J N t.1 → t ≠ n := fun f k => by
    obtain ⟨-, m, c, -⟩ := f
    exact m (by rw [← en, ← k]; exact c)
  have nd := o
  have hed : e ≠ d := by obtain ⟨_, a, -⟩ := nd; exact (ncne hF a.1).1.symm
  have c := lambert_eq hF h9 nS (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 q1) q3 q2 o
  have ec := F.len_cong hF c
  let S' : Set {X : P // G.FSurf N Pc X} := {e, d, n}
  obtain ⟨t, rt, bt, htd, et⟩ := third_prop hF h9 Φ F nS (S := S') q1 hed (ne f2) (.given (by simp [S'])) (.given (by simp [S']))
    (.given (by simp [S']))
  have nc : ∀ R S0 : P, R ≠ S0 → ∃ E, RC3 G S E ∧ ¬ G.Cong E R E S0 := fun R S0 h => by
    by_contra q
    push Not at q
    exact nT ⟨R, S0, h, q C cC, q A cA, q G' cG, q T cT⟩
  have ct := rc3_of_rcF ax hup hn hNP cN cP nc (S' := S') (fun y hy => by
    rcases hy with rfl | rfl | rfl
    · exact re
    · exact rd
    · rw [en]; exact cN) rt
  -- the arcs
  have v1 : L.arcLen ax hup hn d.1 N = k * F.len hF d n := by have a := hk (ne f2); rwa [en] at a
  have v2 : L.arcLen ax hup hn d'.1 N = k * F.len hF d' n := by have a := hk (ne f3); rwa [en] at a
  have r1 : L.arcLen ax hup hn d.1 N = L.arcGamma ax hup hn * L.rho ax hup hn H N := by rw [← L.rho_circ ax hup hn hArc f2]; rfl
  have r2 : L.arcLen ax hup hn d'.1 N = L.arcGamma ax hup hn * L.rho ax hup hn K N := by rw [← L.rho_circ ax hup hn hArc f3]; rfl
  have l1 := F.len_pos hF hed
  have l3 := F.len_pos hF (ne f3)
  have hKN : K ≠ N := by obtain ⟨-, m, -, -⟩ := f3; exact fun e => m (by rw [e]; exact cll ax _ _)
  have p2 := L.rho_pos ax hup hn hArc hKN
  have Γ0 : L.arcGamma ax hup hn ≠ 0 := fun z => by
    rw [z, zero_mul, v2] at r2
    exact (mul_pos k0 l3).ne' r2
  have e1 : k * F.len hF d n = L.arcGamma ax hup hn * L.rho ax hup hn H N := by rw [← v1, r1]
  have e2 : k * F.len hF e d = L.arcGamma ax hup hn * L.rho ax hup hn K N := by
    have y1 := pyth_plane hF h9 Φ F nS q1
    have y2 := pyth_plane hF h9 Φ F nS q2
    have : F.len hF e d = F.len hF d' n := (sq_eq_sq₀ l1.le l3.le).1 (by rw [ec] at y1; linarith)
    rw [← r2, v2, this]
  refine ⟨Pc, e, d, t, hNP, ⟨cP, re, rd, ct⟩, hed, htd, bt, by rw [hk hed]; exact mul_pos k0 l1, ?_⟩
  rw [hk hed, hk htd.symm]
  have q : L.rho ax hup hn H N / L.rho ax hup hn K N = F.len hF d n / F.len hF e d := by
    rw [div_eq_div_iff p2.ne' l1.ne']
    refine mul_left_cancel₀ (mul_ne_zero Γ0 k0.ne') ?_
    linear_combination (k * F.len hF e d) * (-e1) + (k * F.len hF d n) * e2
  rw [q]
  field_simp
  linear_combination et

end LFrame

/-! ### §43: the squared circle by §36–§38 -/

section SigmaLen

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) (F : G.Frame) (hS : ¬ G.SPar) {S : Set P}
include ax h9 Φ hS

/-- **An acute angle whose sine s is given by square roots**, in Σ: s + 1/s = 2√(2 + √2).  From the unit oe one constructs
in turn √2, √(1 + √2), √(2 + √2) and √(1 + √2) + √(2 + √2) = 1/s; the last is the hypotenuse of a right triangle ofx with the
leg fx = oe. -/
theorem root_angle {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) : ∃ f x, RC G S f ∧ RC G S x ∧ G.Per O f x ∧ O ≠ f ∧
    f ≠ x ∧ (F.len ax f x / F.len ax O x + F.len ax O x / F.len ax f x) ^ 2 = 4 * (2 + √2) := by
  obtain ⟨W, w, nW, pW⟩ := rc_perp ax h9 o e hOE
  have hOW := (ncne ax nW).2.1
  have pyth : ∀ {X Y}, G.Out O X E → G.Out O Y W → F.len ax X Y ^ 2 = F.len ax O X ^ 2 + F.len ax O Y ^ 2 := fun {X Y} oX oY => by
    have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
    have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
    have p1 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pW hOE.symm (by cp ax cX))
    have p2 := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p1 hOW.symm (by cp ax cY))
    rw [pyth_plane ax h9 Φ F hS p2, F.len_comm ax X O]
  -- the square root of a sum and of a difference of two squares
  have hyp : ∀ {U V U' V'}, RC G S U → RC G S V → RC G S U' → RC G S V' → U ≠ V → U' ≠ V' → ∃ X Y, RC G S X ∧ RC G S Y ∧ X ≠ Y ∧
      F.len ax X Y ^ 2 = F.len ax U V ^ 2 + F.len ax U' V' ^ 2 := fun u v u' v' h h' => by
    obtain ⟨X, x, oX, eX⟩ := rc_ray ax o e u v hOE h
    obtain ⟨Y, y, oY, eY⟩ := rc_ray ax o w u' v' hOW h'
    have k := pyth oX oY
    rw [F.len_cong ax eX, F.len_cong ax eY] at k
    refine ⟨X, Y, x, y, fun q => ?_, k⟩
    rw [q, F.len_self ax] at k
    nlinarith [F.len_pos ax h, F.len_pos ax h']
  have leg : ∀ {U V U' V'}, RC G S U → RC G S V → RC G S U' → RC G S V' → U' ≠ V' → F.len ax U' V' < F.len ax U V →
      ∃ X Y, RC G S X ∧ RC G S Y ∧ X ≠ Y ∧ F.len ax X Y ^ 2 = F.len ax U V ^ 2 - F.len ax U' V' ^ 2 := fun {U V U' V'} u v u' v' h' l => by
    obtain ⟨X, x, oX, eX⟩ := rc_ray ax o e u' v' hOE h'
    have l0 := F.len_pos ax h'
    have d0 : 0 < F.len ax U V ^ 2 - F.len ax U' V' ^ 2 := by nlinarith
    obtain ⟨Y, oY, lY⟩ := ray_len ax F hOW (Real.sqrt_pos.2 d0)
    have k := pyth oX oY
    rw [F.len_cong ax eX, lY, Real.sq_sqrt d0.le] at k
    have eU : G.Cong X Y U V := (F.cong_iff_len_eq ax).2
      ((sq_eq_sq₀ (F.len_nonneg ax _ _) (F.len_nonneg ax _ _)).1 (by rw [k]; ring))
    have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
    exact ⟨O, Y, o, .lc o w x u v hOW (by cp ax cY) eU, oY.1.symm, by rw [lY, Real.sq_sqrt d0.le]⟩
  have add : ∀ {U V U' V'}, RC G S U → RC G S V → RC G S U' → RC G S V' → U ≠ V → U' ≠ V' → ∃ X Y, RC G S X ∧ RC G S Y ∧ X ≠ Y ∧
      F.len ax X Y = F.len ax U V + F.len ax U' V' := fun u v u' v' h h' => by
    obtain ⟨X, x, oX, eX⟩ := rc_ray ax o e u v hOE h
    obtain ⟨O', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 X O
    have hXO : X ≠ O' := fun k => oX.1 (by have := m.2; rw [← k] at this; exact (ax.h3 _ _ _ (by cg ax this)))
    obtain ⟨Y, y, oY, eY⟩ := rc_ray ax x (rc_reflect ax o x m) u' v' hXO h'
    have b : G.Bet O X Y := bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (out_symm oY) (bs ax m.1))
    have k := F.len_add ax b
    rw [F.len_cong ax eX, F.len_cong ax eY] at k
    refine ⟨O, Y, o, y, fun q => ?_, k⟩
    rw [← q, F.len_self ax] at k
    linarith [F.len_pos ax h, F.len_pos ax h']
  set u := F.len ax O E with hu
  have u0 : 0 < u := F.len_pos ax hOE
  -- √2
  obtain ⟨A, B, a, b, hAB, e1⟩ := hyp o e o e hOE hOE
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
  have rM := rc_mid ax h9 a b mM
  have lM := F.len_add ax mM.1
  rw [← F.len_cong ax mM.2] at lM
  have ab0 := F.len_pos ax hAB
  have hAM : A ≠ M := fun k => by rw [k, F.len_self ax] at lM; rw [k] at ab0; linarith
  -- √(1 + √2)
  obtain ⟨C, D, c, d, hCD, e2⟩ := add o e a rM hOE hAM
  obtain ⟨A2, B2, a2, b2, h2, e3⟩ := leg c d a rM hAM (by rw [e2]; linarith)
  -- √(2 + √2), and 1/s
  obtain ⟨A3, B3, a3, b3, h3, e4⟩ := hyp a2 b2 o e h2 hOE
  obtain ⟨A4, B4, a4, b4, h4, e5⟩ := add a2 b2 a3 b3 h2 h3
  have v2 := F.len_pos ax h2
  have v3 := F.len_pos ax h3
  have l3 : u < F.len ax A3 B3 := by
    by_contra k
    push Not at k
    nlinarith
  obtain ⟨A5, B5, a5, b5, h5, e6⟩ := leg a4 b4 o e hOE (by rw [← hu, e5]; linarith)
  obtain ⟨f, rf, oF, eF⟩ := rc_ray ax o e a5 b5 hOE h5
  obtain ⟨Z, z, nZ, pZ⟩ := rc_perp ax h9 rf o oF.1
  have hfZ := (ncne ax nZ).2.1
  obtain ⟨x, rx, oX, eX⟩ := rc_ray ax rf z o e hfZ hOE
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have p := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pZ) hfZ.symm (by cp ax cX))
  refine ⟨f, x, rf, rx, p, oF.1.symm, oX.1.symm, ?_⟩
  have k := pyth_plane ax h9 Φ F hS p
  have lx : F.len ax f x = u := F.len_cong ax eX
  rw [lx, F.len_cong ax eF, e6, ← hu] at k
  have k2 : F.len ax O x = F.len ax A4 B4 := (sq_eq_sq₀ (F.len_nonneg ax _ _) (F.len_nonneg ax _ _)).1 (by rw [k]; ring)
  rw [lx, k2, e5]
  have r2 : F.len ax A B = u * √2 := (sq_eq_sq₀ ab0.le (by positivity)).1 (by
    rw [e1, mul_pow, Real.sq_sqrt (by norm_num)]; ring)
  have s1 : F.len ax A2 B2 ^ 2 = u ^ 2 * (1 + √2) := by
    rw [e3, e2]
    linear_combination 2 * u * (1 / 2) * r2 - u * lM
  have s2 : F.len ax A3 B3 ^ 2 = u ^ 2 * (2 + √2) := by rw [e4, s1]; ring
  set p2 := F.len ax A2 B2
  set p3 := F.len ax A3 B3
  have inv : u / (p2 + p3) = (p3 - p2) / u := by
    rw [div_eq_div_iff (by linarith) u0.ne']
    linear_combination s1 - s2
  rw [inv, ← add_div, div_pow, div_eq_iff (by positivity)]
  linear_combination 4 * s2

end SigmaLen

section FSin

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- The perpendicular of F: on F each right angle comes from the foot in space.  In a triangle yfx of F right at f, with the
axis of f in a plane α through the axis of y, f is the leg point of x (§25). -/
theorem leg_of_F {Y Ym P1 V1 : P} (hY : Y ≠ Ym) {f x : {X : P // G.FSurf Y Ym X}} (p : (geomF G Y Ym).Per ⟨Y, Or.inl rfl⟩ f x)
    (hyf : (⟨Y, Or.inl rfl⟩ : {X : P // G.FSurf Y Ym X}) ≠ f) (hPV : P1 ≠ V1) (kY : G.Cong Y P1 Y V1) (kM : G.Cong Ym P1 Ym V1) (kf : G.Cong f.1 P1 f.1 V1)
    (kx : ¬ G.Cong x.1 P1 x.1 V1) : G.IsLeg Y Ym P1 V1 x.1 f.1 := by
  obtain ⟨hF, h9, -⟩ := F_plane ax hup hn hY
  have a := axial_of kY kM (Or.inl ⟨rfl, rfl⟩ : IsAxis G Y Ym Y Ym)
  have nf : ¬ G.Col Y Ym f.1 := fun k => hyf (Subtype.ext (by
    obtain ⟨N, i⟩ := isAxis_exists f.2
    by_contra q
    exact axes_disj ax hup hn (Or.inl ⟨rfl, rfl⟩ : IsAxis G Y Ym Y Ym) i q k (cll ax _ _)))
  obtain ⟨B, kB, pB⟩ := plane_foot ax hup hn hPV kY kM kf nf kx
  obtain ⟨t, Nt, it, cB⟩ := axis_hit ax hup hn (A := Y) (M := Ym) B
  have kt := axial_hit ax hup hn hY hPV a kB it cB
  have kN := isAxis_in ax hup hn hPV a kt it
  obtain ⟨N', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 B x.1
  have eq : ∀ W, G.Cong W P1 W V1 → G.Cong W x.1 W N' := fun W hW => by
    obtain ⟨N2, m2, e⟩ := pB W hW
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 m] at e
  have q : ∀ {w : {X : P // G.FSurf Y Ym X}}, G.Cong w.1 P1 w.1 V1 → (geomF G Y Ym).Per w t x := fun hw =>
    F_right ax hup hn hY it cB m kt kN hw eq
  -- the foot on F is unique
  have e : t = f := by
    by_contra ne
    have c : (geomF G Y Ym).Col ⟨Y, Or.inl rfl⟩ f t := colF_of_plane ax hup hn hY hPV a _ _ _ kY kf kt
    have q1 := q (w := f) kf
    have q2 : (geomF G Y Ym).Per t f x := per_col hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p hyf (by cp hF c)
    exact ne (per_per_eq hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 q1)
      (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 q2))
  rw [← e]
  exact ⟨t.2, kt, B, Nt, kB, fun W hW => per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pB W hW), it, cB⟩

end FSin

section FSin2

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **An angle that is right in space is right on F**: this cannot be the angle at y of a triangle yfx of F right at f. -/
theorem not_right_F {Y Ym U V : P} (hY : Y ≠ Ym) {f x : {X : P // G.FSurf Y Ym X}}
    (p : (geomF G Y Ym).Per ⟨Y, Or.inl rfl⟩ f x) (hyf : (⟨Y, Or.inl rfl⟩ : {X : P // G.FSurf Y Ym X}) ≠ f)
    (pU : ∀ W, G.Col Y Ym W → G.Per W Y U) (pV : ∀ W, G.Col Y Ym W → G.Per W Y V)
    (sU : G.OS Y Ym x.1 U) (sV : G.OS Y Ym f.1 V) : ¬ G.Per U Y V := fun q => by
  obtain ⟨hF, h9, -⟩ := F_plane ax hup hn hY
  have nU : ¬ G.Col Y Ym U := by obtain ⟨_, -, t⟩ := sU; exact t.1
  have nV : ¬ G.Col Y Ym V := by obtain ⟨_, -, t⟩ := sV; exact t.1
  have nf : ¬ G.Col Y Ym f.1 := by obtain ⟨_, t, -⟩ := sV; exact t.1
  obtain ⟨P0, Q0, hPQ, k1, k2, k3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Y Ym U
  have kx := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY k1 k2 k3 sU
  -- the foot g of f on the axis, and the mirror image f′
  obtain ⟨H0, cG, fG⟩ := foot_ex ax f.1 Y Ym
  have hfG : f.1 ≠ H0 := fun k => nf (by rw [k]; exact cG)
  have kG := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cG hY k1 k2
  obtain ⟨Z, cZ, hZ⟩ : ∃ Z, G.Col Y Ym Z ∧ Z ≠ H0 := by
    by_cases e : Y = H0
    · exact ⟨Ym, crr ax _ _, fun k => hY (e.trans k.symm)⟩
    · exact ⟨Y, cll ax _ _, e⟩
  have w1 : G.Col H0 Z Y := c3 ax hY cG cZ (cll ax _ _)
  have w2 : G.Col H0 Z Ym := c3 ax hY cG cZ (crr ax _ _)
  obtain ⟨U1, -, pU1', hU1, sU1'⟩ := perp_at_side ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hZ.symm kG (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cZ hY k1 k2) k3 (fun k => nU (c3 ax hZ.symm w1 w2 k))
  have pU1 : ∀ W, G.Col Y Ym W → G.Per W H0 U1 := fun W k => pU1' W (c3 ax hY cG cZ k)
  have sU1 : G.OS Y Ym U U1 := os_sameline ax hZ.symm hY w1 w2 sU1'
  have g := dihedral_move ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hY (cll ax _ _) cG pU pV pU1 fG (ncne ax nU).2.1.symm (ncne ax nV).2.1.symm hU1 hfG sU1 (os_symm sV)
  have q1 := per_of_conga ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g q
  have kU1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY k1 k2 k3 (os_symm sU1)
  have n1 : ¬ G.Col Y Ym U1 := by obtain ⟨_, -, t⟩ := sU1; exact t.1
  have all := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ kG kU1 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cZ hY k1 k2) (fun k => n1 (c3 ax hZ.symm w1 w2 (by cp ax k))) hfG
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q1) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fG Z cZ))
  obtain ⟨N', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 H0 f.1
  have eq : ∀ W, G.Cong W P0 W Q0 → G.Cong W f.1 W N' := fun W hW => by
    obtain ⟨N2, m2, e⟩ := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (all W hW)
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 m] at e
  have q2 : (geomF G Y Ym).Per x ⟨Y, Or.inl rfl⟩ f := F_right ax hup hn hY (Or.inl ⟨rfl, rfl⟩) cG m k1 k2 kx eq
  exact hyf (per_per_eq hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 q2
    (per_symm hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p))

end FSin2

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame) {S : Set P}
include ax hup hn

/-- **The sine is read on F**: if the triangle yfx of F is right at f, the angle of the planes through the axis of y has the
sine fx : yx. -/
theorem F_sinOf (hS : G.SPar) {Y Ym U V P1 V1 : P} (hY : Y ≠ Ym) {f x : {X : P // G.FSurf Y Ym X}}
    (p : (geomF G Y Ym).Per ⟨Y, Or.inl rfl⟩ f x) (hyf : (⟨Y, Or.inl rfl⟩ : {X : P // G.FSurf Y Ym X}) ≠ f) (hfx : f ≠ x)
    (hF : (geomF G Y Ym).Abs) (F : (geomF G Y Ym).Frame)
    (pU : ∀ W, G.Col Y Ym W → G.Per W Y U) (sU : G.OS Y Ym x.1 U) (hPV : P1 ≠ V1) (kY : G.Cong Y P1 Y V1)
    (kM : G.Cong Ym P1 Ym V1) (kf : G.Cong f.1 P1 f.1 V1) (kV : G.Cong V P1 V V1) (hV : V ≠ Y) (pV : G.Per Ym Y V) :
    L.SinOf ax hup hn U Y V (F.len hF f x / F.len hF ⟨Y, Or.inl rfl⟩ x) := by
  have nU : ¬ G.Col Y Ym U := by obtain ⟨_, -, t⟩ := sU; exact t.1
  have hU := (ncne ax nU).2.1.symm
  obtain ⟨P0, Q0, hPQ, k1, k2, k3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Y Ym U
  have kx := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY k1 k2 k3 sU
  have a := axial_of kY kM (Or.inl ⟨rfl, rfl⟩ : IsAxis G Y Ym Y Ym)
  have hyx : (⟨Y, Or.inl rfl⟩ : {X : P // G.FSurf Y Ym X}) ≠ x := fun k => hyf (by
    rw [← k] at p; exact per_self hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p)
  have nx : ¬ G.Cong x.1 P1 x.1 V1 := fun k => by
    have c : (geomF G Y Ym).Col ⟨Y, Or.inl rfl⟩ f x := colF_of_plane ax hup hn hY hPV a _ _ _ kY kf k
    rcases per_col_eq hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p c with q | q
    · exact hyf q
    · exact hfx q.symm
  have leg := leg_of_F ax hup hn hY p hyf hPV kY kM kf nx
  obtain ⟨k, k0, hk⟩ := L.F_arc_len ax hup hn hS hY hF F
  have Γ0 := L.arcGamma_pos ax hup hn hS
  refine ⟨Y, Ym, P0, Q0, P1, V1, x.1, f.1, U, V, ⟨hY, hPQ, hPV, k1, k2, kx, k3, kY, kM, kV, pU Ym (crr ax _ _), pV,
    hU, hV, sU, nx, x.2, leg⟩, conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hU hV, ?_⟩
  have e1 := hk hyx
  have e2 := hk hfx
  have l0 := F.len_pos hF hyx
  unfold arcLen at e1 e2
  refine mul_left_cancel₀ Γ0.ne' ?_
  rw [e2, mul_left_comm, e1, div_mul_eq_mul_div, div_eq_iff l0.ne']
  ring

/-- For an acute angle the sine of §25 is the sine. -/
theorem sinOf_real (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) {u y v : {X : P // G.Cong X P0 X Q0}} (n : ¬ (G.planeG P0 Q0).Col y v u)
    (ac : (G.planeG P0 Q0).Acute u y v) {s : ℝ} (h : L.SinOf ax hup hn u.1 y.1 v.1 s) :
    Real.sin (Real.pi / 2 * ang axT Φ u y v) = s := by
  obtain ⟨j, hj, -, h31⟩ := L.bolyai_31_S ax hup hn hS
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hj h31
  have hu := (ncne axT n).2.1.symm
  obtain ⟨q, oq, cq, pq, -⟩ := ray_foot axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 n ac (orefl axT hu)
  have nq : ¬ (G.planeG P0 Q0).Col y q u := fun k => n (c3 axT oq.1.symm (cll axT _ _) (by cp axT cq) k)
  have pr := pq y (cll axT _ _)
  have a := ang_out axT Φ (X := u) (Y := y) (Z := v) (fun k => n (by cp axT k)) (orefl axT hu) oq
  have h' : L.SinOf ax hup hn u.1 y.1 q.1 s := by
    obtain ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
    exact ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g (orefl ax (fun k => hu (Subtype.ext k)))
      ⟨fun k => oq.1 (Subtype.ext k), fun k => oq.2.1 (Subtype.ext k), oq.2.2⟩ (orefl ax hY) (orefl ax hZ), e⟩
  have hyq := (ncne axT nq).1
  have hqu := (ncne axT nq).2.2
  have pS : G.Per y.1 q.1 u.1 := per_of_T pr
  obtain ⟨-, ⟨_, cα, sβ, cβ, -, b2, b3, b4⟩, all⟩ := h31 pS (fun k => hyq (Subtype.ext k)) (fun k => hqu (Subtype.ext k).symm) rfl rfl rfl
  have r1 := (all h' b2 b3 b4).1.1
  have r2 := trig_sin axT h9 Φ t hT nq pr
  have c1 : (L.amFrame ax).len ax q.1 u.1 = (L.amFrame ax).len ax u.1 q.1 := (L.amFrame ax).len_comm ax _ _
  have c2 : (L.amFrame ax).len ax u.1 y.1 = (L.amFrame ax).len ax y.1 u.1 := (L.amFrame ax).len_comm ax _ _
  beta_reduce at r2
  rw [a]
  refine mul_right_cancel₀ (sinh_pos_of_pos (div_pos ((L.amFrame ax).len_pos ax (fun k => hu (Subtype.ext k).symm)) hj)).ne' (r2.symm.trans ?_)
  rw [r1]

end LFrame

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame) {S : Set P}
include ax hup hn

/-- **§38 used backwards**: "habitoque X, per §38 x ipsum determinari potest".  From an angle uyv that is not right, with the
sine s, ruler and compass give a length jh with X = 1 : s. -/
theorem x_of_sine (hS : G.SPar) {i : ℝ}
    (T : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9) (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i))
    {U Y V : P} (ru : RC3 G S U) (ry : RC3 G S Y) (rv : RC3 G S V) (n : ¬ G.Col Y V U) (hr : ¬ G.Per U Y V) {s : ℝ}
    (h : ∀ V', G.Col Y V V' → V' ≠ Y → L.SinOf ax hup hn U Y V' s) :
    ∃ J H, RC3 G S J ∧ RC3 G S H ∧ J ≠ H ∧ Real.exp ((L.amFrame ax).len ax J H / i) * s = 1 := by
  obtain ⟨P0, Q0, hPQ, kY, kV, kU⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Y V U
  have hYV := (ncne ax n).1
  let u : {X : P // G.Cong X P0 X Q0} := ⟨U, kU⟩
  let y : {X : P // G.Cong X P0 X Q0} := ⟨Y, kY⟩
  have nT : ¬ (G.planeG P0 Q0).Col y ⟨V, kV⟩ u := n
  obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ nT
  obtain ⟨Φ⟩ := aframe_exists axT
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  -- one of the two angles is acute
  obtain ⟨v, rv', cv, hv, ac⟩ : ∃ v : {X : P // G.Cong X P0 X Q0}, RC3 G S v.1 ∧ G.Col Y V v.1 ∧ v.1 ≠ Y ∧ ang axT Φ u y v < 1 := by
    rcases lt_trichotomy (ang axT Φ u y ⟨V, kV⟩) 1 with q | q | q
    · exact ⟨⟨V, kV⟩, rv, crr ax _ _, hYV.symm, q⟩
    · exact absurd (per_of_T (per_of_ang axT h9 Φ (fun k => nT (by cp axT k)) q)) hr
    · obtain ⟨V', m⟩ := reflect_exists ax.h1 ax.h2 ax.h4 Y V
      have hV' : V' ≠ Y := fun k => hYV (by have := m.2; rw [k] at this; exact (ax.h3 _ _ _ this).symm)
      have cV : G.Col Y V V' := by cb ax m.1
      refine ⟨⟨V', plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cV hYV kY kV⟩, rc3_reflect ax rv ry m, cV, hV', ?_⟩
      have e := Φ.ameas_supp axT h9 (A := ⟨V, kV⟩) (B := y) (C := u) (D := ⟨V', plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cV hYV kY kV⟩) nT m.1
        (fun k => hV' (congrArg Subtype.val k))
      have e1 := ang_comm axT Φ (X := u) (Y := y) (Z := ⟨V, kV⟩) (fun k => nT (by cp axT k))
      simp only [ang] at *
      linarith
  have nv : ¬ (G.planeG P0 Q0).Col y v u := fun k => n (c3 ax hv.symm (cll ax _ _) (by cp ax cv) k)
  have acu := acute_of_ang axT Φ h9 (A := u) (B := y) (C := v) (fun k => nv (by cp axT k)) ac
  have sn := L.sinOf_real ax hup hn hS hPQ axT h9 Φ nv acu (h v.1 cv hv)
  obtain ⟨h, _, j, _, rh, -, rj, -, -, -, -, -, -, hjh, -, -, e⟩ :=
    core38 axT h9 Φ (T hPQ axT h9 Φ) hT (fun h h' k => plane_corr ax hup hn hPQ h h' k) nv acu
  rw [sn] at e
  have go : ∀ {z}, RC (G.planeG P0 Q0) {y, u, v} z → RC3 G S z.1 := fun r => rc3_of_rc hPQ ry rv' ru nv kY v.2 kU
    (rc_trans (fun Z hZ => by
      rcases hZ with k | k | k
      · rw [k]; exact .given ry
      · rw [k]; exact .given ru
      · rw [k]; exact .given rv') r)
  exact ⟨j.1, h.1, go rj, go rh, fun k => hjh (Subtype.ext k), e⟩

/-- **"Poterit X per meras radices quadraticas exprimi, et (per §37) construi: habitoque X, (per §38) x ipsum determinari
potest"**: with the angles R, ½R, ¼R the side x between R and ¼R has cosh x = √(2 + √2), so X + X⁻¹ = 2√(2 + √2).  On the F of
the line ym the number X is constructed as a ratio of L-lines, the angle with the sine 1 : X is read in space, and §38 gives x. -/
theorem x_on_F (hS : G.SPar) {i : ℝ}
    (T : ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9) (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => (L.amFrame ax).len ax X.1 Y.1 / i))
    {Y Ym E0 : P} (ry : RC3 G S Y) (rm : RC3 G S Ym) (re : RC3 G S E0) (n : ¬ G.Col Y Ym E0)
    (nc : ∀ P0 Q0 : P, P0 ≠ Q0 → ∃ E, RC3 G S E ∧ ¬ G.Cong E P0 E Q0) :
    ∃ J H, RC3 G S J ∧ RC3 G S H ∧ J ≠ H ∧ Real.cosh ((L.amFrame ax).len ax J H / i) ^ 2 = 2 + √2 := by
  have hY := (ncne ax n).1
  obtain ⟨hF, h9, nS⟩ := F_plane ax hup hn hY
  obtain ⟨Φ⟩ := aframe_exists hF
  let F : (geomF G Y Ym).Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs hF Φ.bA, Φ.hAp, (ncne hF Φ.nE).1⟩
  let y : {X : P // G.FSurf Y Ym X} := ⟨Y, Or.inl rfl⟩
  have iy : IsAxis G Y Ym y.1 Ym := Or.inl ⟨rfl, rfl⟩
  have off : ∀ {z : {X : P // G.FSurf Y Ym X}}, z ≠ y → ¬ G.Col Y Ym z.1 := fun {z} h k => by
    obtain ⟨N, j⟩ := isAxis_exists z.2
    exact axes_disj ax hup hn iy j (fun q => h (Subtype.ext q).symm) k (cll ax _ _)
  obtain ⟨t, Nt, it, ct⟩ := axis_hit ax hup hn (A := Y) (M := Ym) E0
  have rt := rc3_F_pt ax hup hn ry rm re it hY ct
  have hyt : y ≠ t := fun k => n (by
    have i2 := it
    have c := ct
    rw [← k] at i2 c
    have o := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 (isAxis_out ax hup hn hY iy i2)
    exact c3 ax (isAxis_ne hY i2) (cll ax _ _) (by cp ax o) c)
  obtain ⟨f, x, rf, rx, p, hyf, hfx, e⟩ := root_angle hF h9 Φ F nS (S := {y, t}) (.given (by simp)) (.given (by simp)) hyt
  have go : ∀ {z}, RC (geomF G Y Ym) {y, t} z → RC3 G S z.1 := fun r => rc3_of_rcF ax hup hn hY ry rm nc (fun w hw => by
    rcases hw with rfl | rfl
    · exact ry
    · exact rt) r
  have hyx : y ≠ x := fun k => hyf (by rw [← k] at p; exact per_self hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p)
  have nf := off hyf.symm
  have nx := off hyx.symm
  obtain ⟨U, ru, hU, pU, sU⟩ := rc3_perp_side ax hup hn ry rm (go rx) nx
  obtain ⟨V, rv, hV, pV, sV⟩ := rc3_perp_side ax hup hn ry rm (go rf) nf
  obtain ⟨P1, V1, hPV, k1, k2, k3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn Y Ym f.1
  have kV := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hY k1 k2 k3 (os_symm sV)
  have ncl : ¬ (geomF G Y Ym).Col y x f := fun k => by
    rcases per_col_eq hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 p (by cp hF k) with q | q
    · exact hyf q
    · exact hfx q.symm
  have nUV := dih_ncol ax hup hn (F_solid ax hup hn hY iy ncl) sU sV
  obtain ⟨J, H, rJ, rH, hJH, eX⟩ := L.x_of_sine ax hup hn hS T ru ry rv (fun k => nUV (by cp ax k))
    (not_right_F ax hup hn hY p hyf pU pV sU sV) (fun V' cV' hV' =>
      L.F_sinOf ax hup hn hS hY p hyf hfx hF F pU sU hPV k1 k2 k3 (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cV' hV.symm k1 kV) hV'
        (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pV Ym (crr ax _ _))) hV cV')))
  refine ⟨J, H, rJ, rH, hJH, ?_⟩
  have l1 := F.len_pos hF hfx
  have l2 := F.len_pos hF hyx
  have e2 : Real.exp ((L.amFrame ax).len ax J H / i) = F.len hF y x / F.len hF f x := by
    rw [eq_div_iff l1.ne']
    have := mul_right_cancel₀ (b := F.len hF y x) l2.ne' (show _ * F.len hF y x = _ from by
      rw [show Real.exp ((L.amFrame ax).len ax J H / i) * F.len hF f x / F.len hF y x * F.len hF y x = _ from
        div_mul_cancel₀ _ l2.ne'])
    rw [mul_div_assoc'] at eX
    exact (div_eq_one_iff_eq l2.ne').1 eX
  rw [Real.cosh_eq, Real.exp_neg, e2, inv_div, div_pow, add_comm, e]
  ring

end LFrame

section Tri

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) {S : Set P}
include ax h9 t

/-- **The triangle with the angles R at b, ½R at a, ¼R at c, from its side bc**, which has cosh bc = √(2 + √2). -/
theorem tri_of_side (hS : G.SPar) {B C : P} (o : RC G S B) (z : RC G S C) (hCB : C ≠ B) (hx : Real.cosh (l B C / i) ^ 2 = 2 + √2) :
    ∃ A, RC G S A ∧ ¬ G.Col A B C ∧ G.Per A B C ∧ ang ax Φ B A C = 1 / 2 ∧ ang ax Φ A C B = 1 / 4 := by
  have pi0 := Real.pi_pos
  have s0 := Real.sqrt_nonneg 2
  have r2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s4 := Real.sin_pos_of_mem_Ioo (x := Real.pi / 2 * (1 / 4)) ⟨by linarith [pi0], by linarith [pi0]⟩
  have s24 := Real.sin_pos_of_mem_Ioo (x := Real.pi / 2 * (1 / 2)) ⟨by linarith [pi0], by linarith [pi0]⟩
  have hsw : l C B / i = l B C / i := t.cong (ax.h1 _ _)
  have side : Real.cosh (l C B / i) * Real.sin (Real.pi / 2 * (1 / 4)) = Real.sin (Real.pi / 2 * (1 / 2)) := by
    refine (sq_eq_sq₀ (mul_pos (Real.cosh_pos _) s4).le s24.le).1 ?_
    rw [mul_pow, hsw, hx, show Real.pi / 2 * (1 / 4) = Real.pi / 8 by ring, show Real.pi / 2 * (1 / 2) = Real.pi / 4 by ring,
      Real.sin_pi_div_eight, Real.sin_pi_div_four, div_pow, div_pow, Real.sq_sqrt (by nlinarith), r2]
    linear_combination -(1 / 4) * r2
  obtain ⟨A0, B0, C0, n0, p0, ea, eg⟩ := right_angles ax h9 Φ t hS
    (show 0 < Real.pi / 4 by linarith [pi0]) (show Real.pi / 4 < 3 * Real.pi / 8 by linarith [pi0]) (by linarith [pi0])
  obtain ⟨-, -, -, b4, -, -⟩ := sector ax h9 Φ t hS n0 p0 ea.symm eg.symm
  have h2 := (half_pos pi0).ne'
  have aA : ang ax Φ B0 A0 C0 = 1 / 2 := mul_left_cancel₀ h2 (by linarith [ea])
  have aB : ang ax Φ A0 B0 C0 = 1 / 4 := mul_left_cancel₀ h2 (by linarith [b4])
  have nB0 : ¬ G.Col B0 C0 A0 := fun k => n0 (by cp ax k)
  have i1 := trig_cos ax h9 Φ t hS n0 p0
  have i2 := trig_sin ax h9 Φ t hS nB0 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p0)
  rw [aA] at i1
  rw [aB] at i2
  have l3 : l B0 A0 / i = l A0 B0 / i := t.cong (ax.h1 _ _)
  simp only [l3] at i2
  have sc := (trig_sinh_pos ax Φ t (ncne ax n0).2.1).ne'
  have side0 : Real.cosh (l B0 C0 / i) * Real.sin (Real.pi / 2 * (1 / 4)) = Real.sin (Real.pi / 2 * (1 / 2)) := by
    apply mul_right_cancel₀ sc
    rw [mul_assoc, ← i2, ← i1, ← Real.sin_pi_div_two_sub]
    congr 2; ring
  have cZ : G.Cong C B B0 C0 := t.eq (cosh_inj (t.pos hCB) (t.pos (ncne ax n0).2.2.symm) (mul_right_cancel₀ s4.ne' (side.trans side0.symm)))
  obtain ⟨K, k, nK, pK⟩ := rc_perp ax h9 o z hCB.symm
  have hBK := (ncne ax nK).2.1
  obtain ⟨-, -, M2, -, -, m2, -, -, -, n2, p2, a2⟩ := rc_angles ax h9 Φ hS o z hCB.symm
  obtain ⟨M, m, oM, aM⟩ := rc_copy ax h9 Φ z o m2 n2 p2 z o (N := K) (fun k => nK (by cp ax k))
  obtain ⟨A, oA, eA⟩ := LFrame.ray_pt ax hBK.symm (ncne ax n0).1.symm
  have cA := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oA
  have nA : ¬ G.Col A B C := fun k => nK (c3 ax oA.1.symm (by cp ax k) (cll ax _ _) cA |> fun q => by cp ax q)
  have pA : G.Per A B C := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pK) hBK.symm (by cp ax cA)
  have eAZ := l10_12 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 pA p0 (by cg ax eA) (by cg ax cZ)
  have a3 := ang_cong ax Φ (X := A) (Y := C) (Z := B) (X' := A0) (Y' := B0) (Z' := C0) (fun k => nA (by cp ax k)) (by cg ax eAZ) cZ
    (by cg ax eA)
  have a4 := ang_cong ax Φ (X := C) (Y := A) (Z := B) (X' := B0) (Y' := A0) (Z' := C0) (fun k => nA (by cp ax k)) eAZ (by cg ax eA) cZ
  have oAK : G.OS C B K A := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (fun k => nK (by cp ax k))) (crr ax _ _) (out_symm oA)
  have os1 : G.OS C B A M := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oAK) (os_symm oM)
  have nM : ¬ G.Col C B M := by obtain ⟨_, u, -⟩ := oM; exact u.1
  have oo := conga_os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ((Φ.conga_iff_ameas_eq ax h9 (fun k => nA (by cp ax k)) nM).2 (by
    have e1 := ang_comm ax Φ (X := B) (Y := C) (Z := A) (fun k => nA (by cp ax k))
    have e2 := ang_comm ax Φ (X := B) (Y := C) (Z := M) nM
    simp only [ang] at *
    linarith [e1, e2, a3, aM, a2, aB])) os1
  have rA : RC G S A := .ll z m o k (ncne ax nM).2.1 hBK (fun k => nM (by have := k.1; cp ax this))
    (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oo; cp ax this) (by cp ax cA)
  exact ⟨A, rA, nA, pA, (ang_comm ax Φ (fun k => nA k)).trans (a4.trans aA), a3.trans aB⟩

end Tri

section Quad

variable (ax : G.Abs) (h9 : G.A9)
include ax h9

/-- In a quadrangle with three right angles at c, h and on cy, the side nh does not meet cy. -/
theorem quad_side {C X Y N H : P} (p : G.Per X C Y) (hXC : X ≠ C) (nN : ¬ G.Col C Y N) (cH : G.Col C X H) (hH : H ≠ C) (hNH : N ≠ H)
    (hY : Y ≠ C) (f : G.Per C H N) : G.OS C Y N H := by
  have pY : ∀ {W}, G.Col C Y W → G.Per W C H := fun {W} k =>
    per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p) hY k)) hXC cH)
  have nH : ¬ G.Col C Y H := fun k => by
    exact hH (per_self ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (pY k))
  rcases ts_or_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 nN nH with ⟨-, -, t, ct, bt⟩ | o
  · have q : G.Per t H C := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 f) hNH (by cb ax bt)
    exact absurd (per_per_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 q (pY ct)).symm (fun k => hH k.symm)
  · exact o

end Quad

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame) {S : Set P}
include ax hup hn

/-- The sine of an angle does not depend on the points of its sides. -/
theorem sinOf_out {X Y Z X' Z' : P} {s : ℝ} (h : L.SinOf ax hup hn X Y Z s) (oX : G.Out Y X' X) (oZ : G.Out Y Z' Z) :
    L.SinOf ax hup hn X' Y Z' s := by
  obtain ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t, g, e⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hZ, -⟩ := id t
  exact ⟨A', M1, P0', Q0', P1', V1', C', D', Y', Z', t, conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 g oX oZ (orefl ax hY) (orefl ax hZ), e⟩

/-- **tang² z by §37**: in Fig. 15 let cn ≏ db, a the foot of c on db, z = R − acn.  With cm ⊥ ca, the triangle of n and its foot
on cm, carried to F, has the angle z, and the third proportional on an L-line of F is tang² z times the unit. -/
theorem tan_sq_37 (hS : G.SPar) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (h9 : (G.planeG P0 Q0).A9)
    (Φ : (G.planeG P0 Q0).AFrame) {c a n m' : {X : P // G.Cong X P0 X Q0}} {T : P} (rT : ¬ G.Cong T P0 T Q0)
    (h : (G.planeG P0 Q0).BolyaiPar c n a m') (p : (G.planeG P0 Q0).Per c a m')
    (hz : ang axT Φ a c n < 1) (cC : RC3 G S c.1) (cA : RC3 G S a.1) (cN : RC3 G S n.1) (cT : RC3 G S T) :
    ∃ (Pc : P) (e f t : {X : P // G.FSurf n.1 Pc X}), n.1 ≠ Pc ∧ (RC3 G S Pc ∧ RC3 G S e.1 ∧ RC3 G S f.1 ∧ RC3 G S t.1) ∧
      e ≠ f ∧ t ≠ f ∧ (geomF G n.1 Pc).Bet e f t ∧ 0 < L.arcLen ax hup hn e.1 f.1 ∧
      L.arcLen ax hup hn f.1 t.1 = Real.tan (Real.pi / 2 * (1 - ang axT Φ a c n)) ^ 2 * L.arcLen ax hup hn e.1 f.1 := by
  have hArc := fun L' : G.LFrame => L'.arcCont_S ax hup hn hS
  have nT : ¬ (G.planeG P0 Q0).Col c a n := fun k => (bolyai_par_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h).1 (by cp axT k)
  have nN : ¬ G.Col c.1 a.1 n.1 := nT
  have hCA := (ncne ax nN).1
  have hCN := (ncne ax nN).2.1
  have ac := par_acute ax hup hn hS (per_of_T p) (par_of_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h)
  -- cm ⊥ ca, and the feet of n
  obtain ⟨M, rM, hMC, pM, sM⟩ := rc3_perp_side ax hup hn cC cA cN nN
  have nM : ¬ G.Col c.1 a.1 M := by obtain ⟨_, -, q⟩ := sM; exact q.1
  have kM := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hCA c.2 a.2 n.2 (os_symm sM)
  have pMa := pM a.1 (crr ax _ _)
  have ac2 := acute_compl ax hup hn pMa hCA.symm hMC sM ac
  have nMN : ¬ G.Col c.1 M n.1 := fun k => by
    obtain ⟨U, V, W, q, hU, hW, l⟩ := ac
    exact per_not_lta3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMa) hMC (by cp ax k))) q hCA.symm hCN.symm hU hW l
  obtain ⟨K, oK, fK⟩ := foot_ray3 ax hup hn nN (acute_swap ax ac hCA.symm hCN.symm)
  obtain ⟨H0, oH, fH⟩ := foot_ray3 ax hup hn nMN (acute_swap ax ac2 hMC hCN.symm)
  have cK := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oK
  have kK := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cK) hCA c.2 a.2
  have hNK : n.1 ≠ K := fun k => nN (by rw [k]; cp ax cK)
  have os : G.OS c.1 M n.1 a.1 := by
    have q := quad_side axT h9 (C := c) (X := a) (Y := ⟨M, kM⟩) (N := n) (H := ⟨K, kK⟩) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMa) (fun k => hCA (congrArg Subtype.val k).symm)
      nMN (by have : G.Col c.1 a.1 K := by cp ax cK
              exact this) (fun k => oK.1 (congrArg Subtype.val k)) (fun k => hNK (congrArg Subtype.val k))
      (fun k => hMC (congrArg Subtype.val k)) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (fK c.1 (cll ax _ _)))
    exact os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_of_T q) (cll ax _ _) oK
  have nCM : ¬ ∃ P1 Q1, P1 ≠ Q1 ∧ G.Cong c.1 P1 c.1 Q1 ∧ G.Cong M P1 M Q1 ∧ G.Cong a.1 P1 a.1 Q1 ∧ G.Cong T P1 T Q1 :=
    fun ⟨_, _, hh, a1, a2, a3, a4⟩ => rT (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hh a1 a2 a3 c.2 kM a.2 (fun k => nM (by cp ax k)) a4)
  obtain ⟨Pc, e, f, t, h1, h2, h3, h4, h5, h6, h7⟩ := L.tan_sq_F ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMa) hMC hCA.symm os oH oK fH fK cC rM cA cN cT nCM
  refine ⟨Pc, e, f, t, h1, h2, h3, h4, h5, h6, ?_⟩
  -- sin² + cos² = 1, and the sine of acn
  have py := L.rho_pyth ax hup hn hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pMa) hMC hCA.symm os oH oK fH fK
  have pK := fK c.1 (cll ax _ _)
  obtain ⟨s, hs⟩ := L.sinOf_exists ax hup hn hS hArc pK oK.1.symm hNK
  have r := L.sinOf_rho ax hup hn hS hArc pK oK.1.symm hNK hs
  have acT := acute_of_ang axT Φ h9 (A := n) (B := c) (C := a) (fun k => nT (by cp axT k)) (by
    rwa [ang_comm axT Φ (X := n) (Y := c) (Z := a) (fun k => nT (by cp axT k))])
  have sn := L.sinOf_real ax hup hn hS hPQ axT h9 Φ nT acT (L.sinOf_out ax hup hn hs (orefl ax hCN.symm) (out_symm oK))
  rw [ang_comm axT Φ (X := n) (Y := c) (Z := a) (fun k => nT (by cp axT k))] at sn
  set θ := Real.pi / 2 * ang axT Φ a c n with hθ
  have r0 := L.rho_pos ax hup hn hArc hCN
  have rK := L.rho_pos ax hup hn hArc hNK.symm
  rw [← sn] at r
  have s0 : Real.sin θ ≠ 0 := fun k => by rw [k, zero_mul] at r; exact rK.ne r
  rw [h7, show Real.pi / 2 * (1 - ang axT Φ a c n) = Real.pi / 2 - θ by rw [hθ]; ring, Real.tan_pi_div_two_sub, inv_pow, Real.tan_eq_sin_div_cos,
    div_pow, div_pow, inv_div]
  congr 1
  rw [div_eq_div_iff (pow_pos rK 2).ne' (pow_ne_zero 2 s0), ← r]
  have q := Real.sin_sq_add_cos_sq θ
  rw [← r] at py
  linear_combination (-(Real.sin θ ^ 2)) * py - (L.rho ax hup hn c.1 n.1 ^ 2 * Real.sin θ ^ 2) * q

end LFrame

/-! ### §43: the unit area by the strips of §32 -/

/-- **"du/dx → y"** (§32.V): the strip between an arc r of an L-line and the next L-line at the distance x is, for small x, as
nearly as one likes r · x. -/
def FlatStrip (T : Tarski P) (μ : P → P → P → ℝ) (l σ : P → P → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → ∀ u : ℝ, StripArea T μ l σ r x u → |u - r * x| ≤ ε * (r * x)

section StripUnit

/-- The strips are measured by any multiple of an area. -/
theorem strip_scale {T : Tarski P} {μ : P → P → P → ℝ} {l σ : P → P → ℝ} {κ r x u : ℝ} (hκ : 0 < κ)
    (h : StripArea T μ l σ r x u) : StripArea T (fun A B C => κ * μ A B C) l σ r x (κ * u) := by
  refine ⟨fun a ⟨n, E, M, B, N, C, D, K, T0, f, s, e⟩ => ?_, fun a ⟨n, E, M, B, N, C, D, K, T0, f, s, e⟩ => ?_⟩
  · have := h.1 _ ⟨n, E, M, B, N, C, D, K, T0, f, s, rfl⟩
    rw [e]
    simp only [← mul_add, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left this hκ.le
  · have := h.2 _ ⟨n, E, M, B, N, C, D, K, T0, f, s, rfl⟩
    rw [e]
    simp only [← mul_add, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left this hκ.le

/-- sinh y sinh x : (1 + cosh y cosh x) tends to tanh y. -/
theorem defect_limit (y : ℝ) : Filter.Tendsto (fun x => Real.sinh y * Real.sinh x / (1 + Real.cosh y * Real.cosh x)) Filter.atTop
    (nhds (Real.sinh y / Real.cosh y)) := by
  have c0 := Real.cosh_pos y
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have k : Filter.Tendsto (fun x => Real.sinh y * (1 - Real.exp (-x) ^ 2) / (2 * Real.exp (-x) + Real.cosh y * (1 + Real.exp (-x) ^ 2)))
      Filter.atTop (nhds (Real.sinh y * (1 - 0 ^ 2) / (2 * 0 + Real.cosh y * (1 + 0 ^ 2)))) :=
    ((h.pow 2).const_sub 1 |>.const_mul _).div ((h.const_mul 2).add ((h.pow 2).const_add 1 |>.const_mul _)) (by
      simpa using c0.ne')
  have e : Real.sinh y * (1 - 0 ^ 2) / (2 * 0 + Real.cosh y * (1 + 0 ^ 2)) = Real.sinh y / Real.cosh y := by norm_num
  rw [e] at k
  refine k.congr fun x => ?_
  have m : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-x)
  rw [Real.sinh_eq x, Real.cosh_eq x, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(Real.sinh y + Real.sinh y * Real.cosh y * Real.exp (-x)) * m

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i))
include ax h9 hi t

/-- **§43 by the strips.**  Let the area be κ times the angle R − u − v and the like (§42), cn ≏ db (Fig. 15), a the foot of c on
db, z = R − acn. -/
theorem strips (hS : G.SPar) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {μ : P → P → P → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hμ : ∀ A B C, μ A B C = κ * (Real.pi / 2 * defect ax Φ A B C)) :
    (∀ {C N D B A : P}, G.Corr C N D B → IsFoot G D B A C → ∀ {z : ℝ}, z = Real.pi / 2 * (1 - ang ax Φ A C N) →
      0 < z ∧ z < Real.pi / 2 ∧ σ D C = i * Real.tan z ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ B', G.Out A B' B → R < l A B' → |μ C A B' - κ * z| < ε) ∧
    (∀ {r x : ℝ}, 0 < r → 0 < x → ∀ u : ℝ, StripArea G μ l σ r x u ↔ u = κ / i * r * (1 - Real.exp (-(x / i)))) ∧
    (∀ r : ℝ, Filter.Tendsto (fun x => κ / i * r * (1 - Real.exp (-(x / i)))) Filter.atTop (nhds (κ / i * r))) ∧
    (FlatStrip G μ l σ ↔ κ = i ^ 2) := by
  have pi0 := Real.pi_pos
  have i2 := pow_pos hi 2
  have st : ∀ {r x : ℝ}, 0 < r → 0 < x → ∀ u : ℝ, StripArea G μ l σ r x u ↔ u = κ / i * r * (1 - Real.exp (-(x / i))) := by
    intro r x hr hx u
    have key := fun v => strip_area ax h9 Φ t (μ := fun A B C => i ^ 2 * (Real.pi / 2 * defect ax Φ A B C)) (fun _ _ _ => rfl)
      hi hS al hr hx v
    have q0 : 0 < i ^ 2 / κ := by positivity
    constructor
    · intro h
      have h' := strip_scale q0 h
      have e : (fun A B C => i ^ 2 / κ * μ A B C) = fun A B C => i ^ 2 * (Real.pi / 2 * defect ax Φ A B C) := by
        funext A B C; rw [hμ]; field_simp
      rw [e, key, div_mul_eq_mul_div, div_eq_iff hκ.ne'] at h'
      field_simp
      refine mul_left_cancel₀ hi.ne' ?_
      linear_combination h'
    · intro h
      have h' := strip_scale (show 0 < κ / i ^ 2 by positivity) ((key _).2 rfl)
      have e : (fun A B C => κ / i ^ 2 * (i ^ 2 * (Real.pi / 2 * defect ax Φ A B C))) = μ := by
        funext A B C; rw [hμ]; field_simp
      rw [e] at h'
      rw [h]
      convert h' using 1
      field_simp
  refine ⟨fun {C N D B A} c f {z} hz => ?_, st, fun r => ?_, ?_⟩
  · obtain ⟨z0, z1, e1, -⟩ := arc_tan ax h9 Φ t hS hi al c f hz
    refine ⟨z0, z1, e1, fun ε hε => ?_⟩
    obtain ⟨o, -⟩ := line_eq ax h9 Φ hi t hS al c f
    have nC : ¬ G.Col D B C := c.1.1
    have hCA : C ≠ A := fun k => nC (by rw [k]; exact f.1)
    -- sin z = tanh ac
    obtain ⟨M', p, bM, hM'⟩ := par_from_foot ax h9 c.1 o
    have cB := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    have cM' : G.Col D B M' := c3 ax o.1.symm (cll ax _ _) (by cp ax cB) (Or.inl bM)
    obtain ⟨-, e2⟩ := par_pi ax h9 Φ t hS p (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (f.2 M' cM'))
    have nN : ¬ G.Col C N A := fun k => (bolyai_par_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 p).1 (by cp ax k)
    rw [ang_comm ax Φ nN, show Real.pi / 2 * ang ax Φ A C N = Real.pi / 2 - z by rw [hz]; ring, Real.sin_pi_div_two_sub] at e2
    have cz := Real.cos_pos_of_mem_Ioo (x := z) ⟨by linarith, z1⟩
    have sz := Real.sin_pos_of_mem_Ioo (x := z) ⟨z0, by linarith⟩
    set y := l C A / i with hy
    have y0 : 0 < y := t.pos hCA
    have ty : Real.sinh y / Real.cosh y = Real.sin z := by
      have c0 := Real.cosh_pos y
      have q := Real.sin_sq_add_cos_sq z
      have q2 := Real.cosh_sq y
      rw [div_eq_iff c0.ne']
      refine (sq_eq_sq₀ (LFrame.sinh_pos_of_pos y0).le (mul_pos sz c0).le).1 ?_
      have e3 : Real.cosh y ^ 2 * Real.cos z ^ 2 = 1 := by rw [← mul_pow, e2, one_pow]
      linear_combination -q2 - Real.cosh y ^ 2 * q + e3
    -- the limit
    have lim := (Real.continuous_arcsin.tendsto _).comp (defect_limit y)
    rw [ty, Real.arcsin_sin (by linarith) z1.le] at lim
    obtain ⟨R0, hR⟩ := (Metric.tendsto_atTop.1 (lim.const_mul κ)) ε hε
    refine ⟨max 0 (R0 * i), fun B' oB hB => ?_⟩
    have hB0 := (max_lt_iff.1 hB).1
    have hBR : R0 ≤ l A B' / i := by rw [le_div_iff₀ hi]; exact (max_lt_iff.1 hB).2.le
    have k := hR _ hBR
    rw [Real.dist_eq] at k
    have cB' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oB
    have hAB : A ≠ B := oB.2.1.symm
    have cD : G.Col A B D := by cp ax cB
    have pB : G.Per B' A C := f.2 B' (c3 ax hAB cD (crr ax _ _) (by cp ax cB'))
    have n : ¬ G.Col C A B' := fun q => by
      rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB (by cp ax q) with w | w
      · exact oB.1 w
      · exact hCA w
    have pC := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pB
    have td := trig_defect ax h9 Φ t hS n pC
    beta_reduce at td
    obtain ⟨a0, a1, a2, -⟩ := sector ax h9 Φ t hS n pC rfl rfl
    rw [show l B' A / i = l A B' / i from t.cong (ax.h1 _ _), ← hy, mul_comm (Real.sinh _), mul_comm (Real.cosh _)] at td
    simp only [Function.comp_apply] at k
    rw [← td, Real.arcsin_sin (by linarith) (by linarith)] at k
    rw [hμ]
    exact k
  · have h1 : Filter.Tendsto (fun x : ℝ => x / i) Filter.atTop Filter.atTop := Filter.tendsto_id.atTop_div_const hi
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1 |>.const_mul (κ / i * r)
    simpa using h2
  · -- 1 − e^(−w) is nearly w
    have small : ∀ {w : ℝ}, 0 < w → |1 - Real.exp (-w) - w| ≤ w ^ 2 := fun {w} hw => by
      have a := Real.add_one_le_exp (-w)
      have b := Real.add_one_le_exp w
      have c : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
      have d := Real.exp_pos (-w)
      rw [abs_le]
      constructor
      · have : Real.exp (-w) * (w + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left b d.le
          rwa [c] at this
        nlinarith
      · nlinarith
    have near : ∀ {x : ℝ}, 0 < x → |κ / i * 1 * (1 - Real.exp (-(x / i))) - κ / i ^ 2 * x| ≤ κ / i ^ 2 * x * (x / i) := fun {x} hx => by
      have k := mul_le_mul_of_nonneg_left (small (div_pos hx hi)) (div_pos hκ hi).le
      rw [← abs_of_pos (div_pos hκ hi), ← abs_mul, abs_of_pos (div_pos hκ hi)] at k
      convert k using 1
      · congr 1; field_simp
      · field_simp
    constructor
    · intro h
      by_contra hne
      have g0 : 0 < |κ / i ^ 2 - 1| := abs_pos.2 (fun q => hne (by rw [sub_eq_zero, div_eq_one_iff_eq i2.ne'] at q; exact q))
      set g := |κ / i ^ 2 - 1| with hg
      obtain ⟨δ, d0, H⟩ := h 1 one_pos (g / 3) (by positivity)
      have κ0 : 0 < κ / i ^ 2 := by positivity
      set w := min (δ / 2) (g / 3 * i / (κ / i ^ 2)) with hw
      have w0 : 0 < w := lt_min (by positivity) (by positivity)
      have w1 : w < δ := (min_le_left _ _).trans_lt (by linarith)
      have w2 : κ / i ^ 2 * (w / i) ≤ g / 3 := by
        have := min_le_right (δ / 2) (g / 3 * i / (κ / i ^ 2))
        rw [← hw, le_div_iff₀ κ0] at this
        rw [mul_div_assoc', div_le_iff₀ hi]; linarith
      have a := H w w0 w1 _ ((st one_pos w0 _).2 rfl)
      have b := near w0
      have c : |κ / i ^ 2 - 1| * w ≤ 2 * (g / 3) * w := by
        rw [← abs_of_pos w0, ← abs_mul, abs_of_pos w0]
        rw [abs_le] at a b ⊢
        have b' := mul_le_mul_of_nonneg_right w2 w0.le
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      rw [← hg] at c
      have := le_of_mul_le_mul_right c w0
      linarith
    · intro e r hr ε hε
      refine ⟨ε * i, by positivity, fun x hx hxd u hu => ?_⟩
      have a := near hx
      rw [(st hr hx u).1 hu]
      have k1 : κ / i ^ 2 = 1 := by rw [e, div_self i2.ne']
      rw [k1] at a
      have x1 : x / i ≤ ε := by rw [div_le_iff₀ hi]; exact hxd.le
      have b := mul_le_mul_of_nonneg_left a hr.le
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr] at b
      have c : κ / i * r * (1 - Real.exp (-(x / i))) - r * x = r * (κ / i * 1 * (1 - Real.exp (-(x / i))) - 1 * x) := by ring
      rw [c]
      refine b.trans ?_
      have d := mul_le_mul_of_nonneg_left x1 (mul_pos hr hx).le
      linarith

end StripUnit

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §43, the area of the triangle in his way, by the strips of §32.**  "Si ab crescat in infinitum: erit (§42)
Δabc : (R − u − v) constans.  Est vero Δabc → bacn (§32. V.), et R − u − v → z; … Est porro bdcn : bd'c'n' = r : r' = tang z :
tang z' (§30.) … consequ. bdcn : bacn = tang z : z.  Erat vero (§32) bdcn = ri = i² tang z; est igitur bacn = zi²."
In a plane of S take any area; by §42 it is κ(2R − angle sum).  Let cn ≏ db (Fig. 15), a the foot of c on db, z = R − acn.  Then
1. as b′ goes off on the ray ab, Δcab′ tends to bacn = κz;
2. the arc dc is i tang z, and the strip of an arc r of an L-line to the depth x is (κ/i) r (1 − e^{−x/i}), so with x
   growing it tends to (κ/i) r, and bdcn = κ tang z;
3. so bdcn : bacn = tang z : z, whatever κ is;
4. thin strips are r · dx ("du/dx → y", §32.V) exactly if κ = i², and then bdcn = ri, bacn = zi², and Δ = zi² for every triangle.
The unit of area is here fixed by the strips; no small triangle is measured.  Thin strips and small triangles fix the same
unit. -/
theorem bolyai_43_strips (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {l σ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) (_ : σ = fun X Y => L.arcLen ax hup hn X.1 Y.1)
      {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : IsArea (G.planeG P0 Q0) μ), ∃ κ : ℝ, 0 < κ ∧
        (∀ a b c, μ a b c = κ * (Real.pi / 2 * defect axT Φ a b c)) ∧
        (∀ {c n d b a : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr c n d b → IsFoot (G.planeG P0 Q0) d b a c →
          ∀ {z : ℝ}, z = Real.pi / 2 * (1 - ang axT Φ a c n) →
          0 < z ∧ z < Real.pi / 2 ∧ σ d c = i * Real.tan z ∧
          (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ b', (G.planeG P0 Q0).Out a b' b → R < l a b' → |μ c a b' - κ * z| < ε) ∧
          (κ / i * σ d c) / (κ * z) = Real.tan z / z) ∧
        (∀ {r x : ℝ}, 0 < r → 0 < x → ∀ u : ℝ,
          StripArea (G.planeG P0 Q0) μ l σ r x u ↔ u = κ / i * r * (1 - Real.exp (-(x / i)))) ∧
        (∀ r : ℝ, Filter.Tendsto (fun x => κ / i * r * (1 - Real.exp (-(x / i)))) Filter.atTop (nhds (κ / i * r))) ∧
        (FlatStrip (G.planeG P0 Q0) μ l σ ↔ κ = i ^ 2) ∧
        (FlatStrip (G.planeG P0 Q0) μ l σ → ∀ a b c, μ a b c = i ^ 2 * (Real.pi / 2 * defect axT Φ a b c)) ∧
        (FlatStrip (G.planeG P0 Q0) μ l σ ↔ FlatSmall (G.planeG P0 Q0) μ l) := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {l σ} hl hσ {μ} m => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  subst hl hσ
  have pi0 := half_pos Real.pi_pos
  obtain ⟨k, k0, e⟩ := bolyai_42 axT h9 Φ hT m
  have hκ : 0 < k / (Real.pi / 2) := div_pos k0 pi0
  have hμ : ∀ a b c, μ a b c = k / (Real.pi / 2) * (Real.pi / 2 * defect axT Φ a b c) := fun a b c => by
    rw [e, ← mul_assoc, div_mul_cancel₀ _ pi0.ne']
  obtain ⟨h1, h2, h3, h4⟩ := strips axT h9 Φ hi t hT al hκ hμ
  refine ⟨_, hκ, hμ, fun {c n d b a} hc f {z} hz => ?_, h2, h3, h4, fun q a b c => by rw [← h4.1 q]; exact hμ a b c, fun q => ?_, fun q => ?_⟩
  · obtain ⟨z0, z1, e1, lim⟩ := h1 hc f hz
    refine ⟨z0, z1, e1, lim, ?_⟩
    beta_reduce at e1 ⊢
    rw [e1]
    field_simp
  · have ex := (area_flat axT h9 Φ hi t hT).2
    have : μ = fun A B C => i ^ 2 * (Real.pi / 2 * defect axT Φ A B C) := by
      funext a b c; rw [hμ, h4.1 q]
    rw [this]; exact ex
  · refine h4.2 ?_
    have a := area_unit axT h9 Φ hi t hT m q Φ.A0 Φ.O Φ.E0
    have n : ¬ (G.planeG P0 Q0).Col Φ.A0 Φ.O Φ.E0 := fun k => Φ.nE (by cp axT k)
    rw [hμ] at a
    exact mul_right_cancel₀ (mul_pos pi0 (defect_pos axT h9 Φ hT n)).ne' a

/-- **The end of the Appendix in Bolyai's way: the circle squared by §34, §37, §36–§38.**  "Si jam radio dato s … construatur
(per §34) db ≏ cn; demissa ⊥ri ca ad db, et erecta ⊥ri cm ad ca; habebitur z; unde (per §37) tang z², radio Lformi ad lubitum pro
unitate assumto, geometrice determinari potest, per duas lineas uniformes ejusdem curvaturae … Sit abc = R, bac = ½R, acb = ¼R, et
bc = x; poterit X (ex §31. II) per meras radices quadraticas exprimi, et (per §37) construi: habitoque X, (per §38) x ipsum
determinari potest.  Estque octuplum Δabc manifesto = □, atque per hoc, circulus planus radii s, per figuram rectilineam, et
lineas uniformes ejusdem generis geometrice quadratus."
In S let cd be the radius of a circle, w a third point of its plane, t₀ a point outside.  Ruler and compass in space give from
c, d, w, t₀
* cn ≏ db and the foot a of c on db, hence z = R − acn;
* on the F of an axis npₑ three points e, f, t of one L-line, f between e and t, with arc ft : arc ef = tang² z (§37);
* in the plane a triangle a′b′c′ with the angles R at b′, ½R at a′, ¼R at c′; its side b′c′ comes from X, constructed on F, by §38.
Eight of these triangles are □ = πi², and the circle of radius cd is tang² z · □. -/
theorem bolyai_43_end (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {c d w : {X : P // G.Cong X P0 X Q0}} {T : P}, ¬ (G.planeG P0 Q0).Col c d w → ¬ G.Cong T P0 T Q0 →
      ∃ n b a a' b' c' : {X : P // G.Cong X P0 X Q0},
        (RC3 G {c.1, d.1, w.1, T} n.1 ∧ RC3 G {c.1, d.1, w.1, T} b.1 ∧ RC3 G {c.1, d.1, w.1, T} a.1) ∧
        (RC3 G {c.1, d.1, w.1, T} a'.1 ∧ RC3 G {c.1, d.1, w.1, T} b'.1 ∧ RC3 G {c.1, d.1, w.1, T} c'.1) ∧
        ((G.planeG P0 Q0).Corr c n d b ∧ IsFoot (G.planeG P0 Q0) d b a c) ∧
        ∃ z, z = Real.pi / 2 * (1 - ang axT Φ a c n) ∧ 0 < z ∧ z < Real.pi / 2 ∧
        ∃ (Pc : P) (e f t : {X : P // G.FSurf n.1 Pc X}), n.1 ≠ Pc ∧
          (RC3 G {c.1, d.1, w.1, T} Pc ∧ RC3 G {c.1, d.1, w.1, T} e.1 ∧ RC3 G {c.1, d.1, w.1, T} f.1 ∧
            RC3 G {c.1, d.1, w.1, T} t.1) ∧ e ≠ f ∧ t ≠ f ∧ (geomF G n.1 Pc).Bet e f t ∧
          0 < L.arcLen ax hup hn e.1 f.1 ∧
          L.arcLen ax hup hn f.1 t.1 = Real.tan z ^ 2 * L.arcLen ax hup hn e.1 f.1 ∧
          (¬ (G.planeG P0 Q0).Col a' b' c' ∧ ang axT Φ a' b' c' = 1 ∧ ang axT Φ b' a' c' = 1 / 2 ∧ ang axT Φ a' c' b' = 1 / 4) ∧
          (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (hCM : C ≠ Lg.M), G.Cong Lg.A C b'.1 c'.1 →
            (Lg.bigX ax hup hn C bC hCM + (Lg.bigX ax hup hn C bC hCM)⁻¹) / 2 = √(2 + √2)) ∧
          ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ},
            IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) →
            8 * μ a' b' c' = Real.pi * i ^ 2 ∧
            ∀ s, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ (fun X Y => (L.amFrame ax).len ax X.1 Y.1) ((L.amFrame ax).len ax c.1 d.1) s ↔
              s = L.arcLen ax hup hn f.1 t.1 / L.arcLen ax hup hn e.1 f.1 * (8 * μ a' b' c') := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {c d w T} nw rT => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  set S : Set P := {c.1, d.1, w.1, T} with hSet
  have rc : RC3 G S c.1 := .given (by simp [S])
  have rd : RC3 G S d.1 := .given (by simp [S])
  have rw' : RC3 G S w.1 := .given (by simp [S])
  have rT0 : RC3 G S T := .given (by simp [S])
  have hcd := (ncne axT nw).1
  have go : ∀ {z}, RC (G.planeG P0 Q0) (InPl G S P0 Q0) z → RC3 G S z.1 := fun r => rc3_of_rc hPQ rc rd rw' nw c.2 d.2 w.2 r
  have gc : RC (G.planeG P0 Q0) (InPl G S P0 Q0) c := .given rc
  have gd : RC (G.planeG P0 Q0) (InPl G S P0 Q0) d := .given rd
  -- z
  obtain ⟨n, b, rn, rb, k⟩ := rc_axes axT h9 Φ t hT gc gd hcd
  have nd : ¬ (G.planeG P0 Q0).Col d b c := k.1.1
  obtain ⟨a, ca, pa⟩ := perp_foot axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 nd
  have ra := rc_foot axT h9 gd rb (ncne axT nd).1 gc ca pa
  obtain ⟨z0, z1, -, -⟩ := arc_tan axT h9 Φ t hT hi al k ⟨ca, pa⟩ rfl
  obtain ⟨o, -⟩ := line_eq axT h9 Φ hi t hT al k ⟨ca, pa⟩
  obtain ⟨m', p, bM, hM'⟩ := par_from_foot axT h9 k.1 o
  have co := col_of_out axT.h3 axT.h4 axT.h6 axT.h7 o
  have pm := pa m' (c3 axT o.1.symm (cll axT _ _) (by cp axT co) (Or.inl bM))
  have pi0 := Real.pi_pos
  obtain ⟨Pc, e, f, t', h1, h2, h3, h4, h5, h6, h7⟩ := L.tan_sq_37 ax hup hn hS hPQ axT h9 Φ rT p
    (per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 pm)
    (by
      have := pos_of_mul_pos_right z0 (half_pos pi0).le
      linarith) rc (go ra) (go rn) rT0
  -- the triangle
  have nc : ∀ R S' : P, R ≠ S' → ∃ E, RC3 G S E ∧ ¬ G.Cong E R E S' := fun R S' h => by
    by_contra q
    push Not at q
    exact rT (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup h (q _ rc) (q _ rd) (q _ rw') c.2 d.2 w.2 nw (q T rT0))
  obtain ⟨J, H0, rJ, rH, hJH, ch⟩ := L.x_on_F ax hup hn hS (fun hh aT h9' Φ' => (H hh aT h9' Φ').1) rc rd rw' nw nc
  obtain ⟨Z, rZ, oZ, eZ⟩ := rc3_lay ax hup hn rc rd rJ rH (fun k => hcd (Subtype.ext k).symm) hJH
  have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ
  have kZ := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax cZ) (fun k => hcd (Subtype.ext k)) c.2 d.2
  have hZc : (⟨Z, kZ⟩ : {X : P // G.Cong X P0 X Q0}) ≠ c := fun k => oZ.1 (congrArg Subtype.val k)
  have cZ2 : Real.cosh ((L.amFrame ax).len ax c.1 Z / i) ^ 2 = 2 + √2 := by rw [(L.amFrame ax).len_cong ax eZ]; exact ch
  obtain ⟨a', ra', n', p', a1, a2⟩ := tri_of_side axT h9 Φ t hT gc (.given rZ) hZc cZ2
  refine ⟨n, b, a, a', c, ⟨Z, kZ⟩, ⟨go rn, go rb, go ra⟩, ⟨go ra', rc, rZ⟩, ⟨k, ca, pa⟩, _, rfl, z0, z1, Pc, e, f, t', h1, h2, h3, h4,
    h5, h6, h7, ⟨n', ang_right axT h9 Φ p' (ncne axT n').1 (ncne axT n').2.2.symm, a1, a2⟩, fun Lg C bC hCM eC => ?_, fun {μ} m hf => ?_⟩
  · have hCA : C ≠ Lg.A := fun q => oZ.1 (by
      rw [q] at eC; exact (ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 eC)).symm)
    rw [hX Lg bC hCA hCM, (L.amFrame ax).len_cong ax eC, ← Real.exp_neg, ← Real.cosh_eq, ← cZ2, Real.sqrt_sq (Real.cosh_pos _).le]
  · have hμ := area_unit axT h9 Φ hi t hT m hf
    have D := (defect_right axT h9 Φ hT n' p').1
    have cm := ang_comm axT Φ (X := c) (Y := a') (Z := ⟨Z, kZ⟩) n'
    have eight : 8 * μ a' c ⟨Z, kZ⟩ = Real.pi * i ^ 2 := by
      rw [hμ, show defect axT Φ a' c ⟨Z, kZ⟩ = 1 / 4 by linarith [D, cm, a1, a2]]; ring
    refine ⟨eight, fun s => ?_⟩
    have k0 : 0 < Real.pi * i ^ 2 := by positivity
    have q := disc_tan axT h9 Φ t hT hi al hμ k ⟨ca, pa⟩ hcd s
    rw [eight, h7, mul_div_cancel_right₀ _ h6.ne']
    exact q

end LFrame

end Tarski
end Bolyai.Absolute
