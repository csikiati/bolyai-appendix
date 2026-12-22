import Bolyai.Excess
import Bolyai.Sigma

/-!
# §37 by Bolyai's Fig. 7: the point a of am with am ≏ bn

"… ponaturque tgd ita, ut efficiat cum tgb ∠lum illi aequalem, quem pca cum pcb facit; … fiatque
ba ⊥ dq.  Erit enimvero ob Δlorum Llineorum in F ipsius bn exortorum similitudinem (§21.) manifesto
db = da, et am ≏ bn."

* `mid_half`, `mid_cong`: the midline of a triangle in a plane Σ, and so on F (`F_mid_cong`);
* `F_dih`: equal triangles on F have equal angles between their axial planes;
* `dih_same`: at one edge, on one side, there is one half-plane at a given angle;
* `bolyai_37_fig7`: the construction of Fig. 7 gives a with am ≏ bn, in Σ and in S;
* `bolyai_37_fig7_rc`: the last steps with ruler and compass (§36).
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The midline of a triangle, in a plane Σ -/

section Midline

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) (F : G.Frame) (hS : ¬ G.SPar)
include ax h9 Φ hS

theorem pyth_plane {W H Y : P} (p : G.Per W H Y) : F.len ax W Y ^ 2 = F.len ax W H ^ 2 + F.len ax H Y ^ 2 := by
  by_cases h1 : W = H
  · rw [h1, F.len_self ax]; ring
  by_cases h2 : H = Y
  · rw [← h2, F.len_self ax]; ring
  have n : ¬ G.Col W H Y := fun k => by
    rcases per_col_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p k with e | e
    · exact h1 e
    · exact h2 e.symm
  have s1 := sigma_sin ax h9 Φ F hS n p
  have s2 := sigma_cos ax h9 Φ F hS n p
  rw [F.len_comm ax Y H] at s1
  rw [s1, s2]
  linear_combination -(F.len ax W Y ^ 2) * Real.sin_sq_add_cos_sq (Real.pi / 2 * ang ax Φ Y W H)

/-- The median: 2·xm² = xy² + xz² − 2·ym², for the midpoint m of yz. -/
theorem median_sigma {M X Y Z : P} (m : G.Midpoint M Y Z) :
    2 * F.len ax X M ^ 2 = F.len ax X Y ^ 2 + F.len ax X Z ^ 2 - 2 * F.len ax Y M ^ 2 := by
  by_cases h : Y = Z
  · have b := m.1
    rw [← h] at b ⊢
    rw [← ax.h6 _ _ b, F.len_self ax]; ring
  obtain ⟨H, cH, f⟩ := foot_ex ax X Y Z
  have p := fun {V} (k : G.Col Y Z V) => pyth_plane ax h9 Φ F hS (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (f V k))
  have s := stewart_line ax F m.1 cH
  have e := F.len_cong ax m.2
  have l := F.len_pos ax h
  rw [F.len_add ax m.1] at l
  rw [← e] at s l
  rw [p (cll ax _ _), p (crr ax _ _), p (by cb ax m.1)]
  have l' : 0 < F.len ax Y M := by linarith
  have : F.len ax Y M * (2 * F.len ax H M ^ 2 - (F.len ax H Y ^ 2 + F.len ax H Z ^ 2 - 2 * F.len ax Y M ^ 2)) = 0 := by
    linear_combination s
  have := (mul_eq_zero.1 this).resolve_left l'.ne'
  linarith

/-- **The midline is half of the third side.** -/
theorem mid_half {M K X Y Z : P} (m : G.Midpoint M X Y) (k : G.Midpoint K X Z) :
    2 * F.len ax M K = F.len ax Y Z := by
  have s1 := median_sigma ax h9 Φ F hS (X := M) k
  have s2 := median_sigma ax h9 Φ F hS (X := Z) m
  have e2 := F.len_cong ax k.2
  have a2 := F.len_add ax k.1
  rw [F.len_comm ax M X] at s1
  rw [F.len_comm ax Z M, F.len_comm ax Z X, F.len_comm ax Z Y, a2, ← e2] at s2
  have q : (2 * F.len ax M K) ^ 2 = F.len ax Y Z ^ 2 := by linear_combination 2 * s1 + s2
  exact (sq_eq_sq₀ (by have := F.len_nonneg ax M K; positivity) (F.len_nonneg ax _ _)).1 q

include F in
/-- **The midlines cut off an equal triangle**: with the midpoints g, d, h of bc, ba, ca the triangle cgh is equal to gbd. -/
theorem mid_cong {B C A M D H : P} (g : G.Midpoint M B C) (d : G.Midpoint D B A) (h : G.Midpoint H C A) :
    G.Cong C M M B ∧ G.Cong C H M D ∧ G.Cong M H B D := by
  have g' := midpoint_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 g
  have k1 := mid_half ax h9 Φ F hS g d
  have k2 := mid_half ax h9 Φ F hS g' h
  have a1 := F.len_add ax h.1
  have a2 := F.len_add ax d.1
  have e1 := F.len_cong ax h.2
  have e2 := F.len_cong ax d.2
  exact ⟨by have := g.2; cg ax this, (F.cong_iff_len_eq ax).2 (by linarith), (F.cong_iff_len_eq ax).2 (by linarith)⟩

end Midline

/-! ### On F: the midline and the angles of the axial planes -/

section OnF7

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {A M : P} (hAM : A ≠ M)
include ax hup hn hAM

/-- F is a plane Σ, with a frame. -/
theorem F_plane : ∃ (_ : (geomF G A M).Abs), (geomF G A M).A9 ∧ ¬ (geomF G A M).SPar := by
  obtain ⟨g, -⟩ := bolyai_21_F ax hup hn hAM
  have hF : (geomF G A M).Abs := ⟨g.a1, g.a2, g.a3, g.a4, g.a5, g.a6, g.a7, g.a8, g.a11⟩
  refine ⟨hF, g.a9, fun h => ?_⟩
  obtain ⟨x, y, z, n, no⟩ := no_circle_S hF g.a9 h
  exact no (F_circle ax hup hn hAM n)

theorem F_mid_cong {b c a g d h : {X : P // G.FSurf A M X}} (mg : (geomF G A M).Midpoint g b c)
    (md : (geomF G A M).Midpoint d b a) (mh : (geomF G A M).Midpoint h c a) :
    G.Cong c.1 g.1 g.1 b.1 ∧ G.Cong c.1 h.1 g.1 d.1 ∧ G.Cong g.1 h.1 b.1 d.1 := by
  obtain ⟨hF, h9, hS⟩ := F_plane ax hup hn hAM
  obtain ⟨Φ⟩ := aframe_exists hF
  let F : (geomF G A M).Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs hF Φ.bA, Φ.hAp, (ncne hF Φ.nE).1⟩
  exact mid_cong hF h9 Φ F hS mg md mh

/-- The axes of two points of F are on one side of a third one, with their points of F. -/
theorem F_side {t y : {X : P // G.FSurf A M X}} {Nt N Y' : P} (it : IsAxis G A M t.1 Nt) (i : IsAxis G A M y.1 N)
    (cy : G.Col y.1 N Y') (e : t ≠ y) : G.OS t.1 Nt y.1 Y' := by
  have _ := hAM
  have c := isAxis_corr ax hup hn it i (fun k => e (Subtype.ext k))
  obtain ⟨P0, Q0, hPQ, h1, h2, h3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn y.1 N t.1
  exact line_os ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ h1 h2 h3 (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h1 h2 h3 c.1) c.1 cy

/-- Three points of F on no line of F, and the axis of the first, are in no plane. -/
theorem F_solid {x y z : {X : P // G.FSurf A M X}} {N : P} (i : IsAxis G A M x.1 N) (n : ¬ (geomF G A M).Col x y z) :
    Solid4 G x.1 N y.1 z.1 := fun ⟨_, _, hPQ, h1, h2, h3, h4⟩ =>
  n (colF_of_plane ax hup hn hAM hPQ (axial_of h1 h2 i) x y z h1 h3 h4)

/-- **Equal triangles on F have equal angles between their axial planes.** -/
theorem F_dih {f : P → P → ℝ} (pf : PrLen G f) {x y z x' y' z' : {X : P // G.FSurf A M X}} {N N' : P} (i : IsAxis G A M x.1 N)
    (i' : IsAxis G A M x'.1 N') (n : ¬ (geomF G A M).Col x y z) (n' : ¬ (geomF G A M).Col x' y' z')
    (e1 : G.Cong x.1 y.1 x'.1 y'.1) (e2 : G.Cong x.1 z.1 x'.1 z'.1) (e3 : G.Cong y.1 z.1 y'.1 z'.1) {α β : ℝ}
    (h : IsDih G x.1 N y.1 z.1 α) (h' : IsDih G x'.1 N' y'.1 z'.1 β) : α = β := by
  obtain ⟨hF, -, -⟩ := F_plane ax hup hn hAM
  have s := F_solid ax hup hn hAM i n
  have s' := F_solid ax hup hn hAM i' n'
  -- the angle of the axis with a chord depends on the chord only
  have axang : ∀ {u u' : {X : P // G.FSurf A M X}}, x ≠ u → x' ≠ u' → G.Cong x.1 u.1 x'.1 u'.1 → ∀ {a b : ℝ},
      IsAng (G := G) N x.1 u.1 a → IsAng (G := G) N' x'.1 u'.1 b → a = b := by
    intro u u' hu hu' e a b ha hb
    have hu1 : x.1 ≠ u.1 := fun k => hu (Subtype.ext k)
    have hu1' : x'.1 ≠ u'.1 := fun k => hu' (Subtype.ext k)
    obtain ⟨L1, a1, a2, a3⟩ := frame_of ax hup hn hAM i u.2 hu1
    obtain ⟨L2, b1, b2, b3⟩ := frame_of ax hup hn hAM i' u'.2 hu1'
    obtain ⟨φ, iso, hA, ray, -, hE⟩ := L1.frame_transport ax hup hn L2 (by rw [a1, a3, b1, b3]; exact e)
    rw [a1, b1] at hA; rw [b1, a2, b2] at ray; rw [a3, b3] at hE
    have c1 := iso.1 x.1 N
    have c2 := iso.1 N u.1
    rw [hA] at c1
    rw [hE] at c2
    obtain ⟨Ku, iu⟩ := isAxis_exists u.2
    obtain ⟨Ku', iu'⟩ := isAxis_exists u'.2
    have m1 : ¬ G.Col x.1 N u.1 := fun k => axes_disj ax hup hn i iu hu1 k (cll ax _ _)
    have m2 : ¬ G.Col x'.1 N' u'.1 := fun k => axes_disj ax hup hn i' iu' hu1' k (cll ax _ _)
    have m3 : ¬ G.Col x'.1 (φ N) u'.1 := fun k => m2 (by
      have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 ray
      exact c3 ax ray.1.symm (cll ax _ _) (by cp ax this) k)
    obtain ⟨g, hg⟩ := isAng_exists ax hup hn m3
    have r1 := isAng_cong ax pf m1 m3 c1 e c2 ha hg
    have r2 := isAng_conga ax pf m3 m2 (conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ray.1 hu1'.symm) (orefl ax ray.1) (orefl ax hu1'.symm)
      (out_symm ray) (orefl ax hu1'.symm)) hg hb
    rw [r1, r2]
  have q : ∀ {x y z : {X : P // G.FSurf A M X}} {N : P}, IsAxis G A M x.1 N → ¬ (geomF G A M).Col x y z →
      ¬ G.Col x.1 y.1 z.1 ∧ ¬ G.Col x.1 N y.1 ∧ ¬ G.Col x.1 N z.1 ∧ x ≠ y ∧ x ≠ z := fun {x y z N} i n =>
    have s := F_solid ax hup hn hAM i n
    ⟨s.swap12.swap23.ncol ax hn, s.ncol ax hn, s.swap23.ncol ax hn, (ncne hF n).1, (ncne hF n).2.1⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := q i n
  obtain ⟨p1', p2', p3', p4', p5'⟩ := q i' n'
  obtain ⟨a, ha⟩ := isAng_exists ax hup hn p1
  obtain ⟨b, hb⟩ := isAng_exists ax hup hn p3
  obtain ⟨c, hc⟩ := isAng_exists ax hup hn p2
  obtain ⟨a', ha'⟩ := isAng_exists ax hup hn p1'
  obtain ⟨b', hb'⟩ := isAng_exists ax hup hn p3'
  obtain ⟨c', hc'⟩ := isAng_exists ax hup hn p2'
  have ea := isAng_cong ax pf p1 p1' e1 e2 e3 ha ha'
  have eb := axang p5 p5' e2 hb hb'
  have ec := axang p4 p4' e1 hc hc'
  have k := sphere_cos ax hup hn pf s ha hb hc h
  have k' := sphere_cos ax hup hn pf s' ha' hb' hc' h'
  rw [← ea, ← eb, ← ec, k] at k'
  have pi0 := Real.pi_pos
  have sn : ∀ {a : ℝ}, 0 < a ∧ a < 2 → 0 < Real.sin (Real.pi / 2 * a) := fun {a} h =>
    Real.sin_pos_of_pos_of_lt_pi (by have := h.1; positivity) (by nlinarith [h.2])
  have s1 := sn (isAng_pr ax pf p3 hb).2
  have s2 := sn (isAng_pr ax pf p2 hc).2
  obtain ⟨r1, r2⟩ := dih_range ax hup hn pf s h
  obtain ⟨r3, r4⟩ := dih_range ax hup hn pf s' h'
  refine cos_right_inj r1 r2 r3 r4 (mul_left_cancel₀ (mul_pos s1 s2).ne' ?_)
  linarith

end OnF7

/-! ### Half-planes at a line -/

section HalfPlanes

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax

/-- The edge may be named by any two of its points. -/
theorem dih_edge {O A O' A' B C : P} {a : ℝ} (hO : O ≠ A) (hO' : O' ≠ A') (c1 : G.Col O A O') (c2 : G.Col O A A')
    (h : IsDih G O A B C a) : IsDih G O' A' B C a := by
  obtain ⟨E, U, V, cE, pU, pV, sU, sV, k⟩ := h
  have back : ∀ {W}, G.Col O' A' W → G.Col O A W := fun {W} k =>
    c3 ax hO' (c3 ax hO c1 c2 (cll ax _ _)) (c3 ax hO c1 c2 (crr ax _ _)) k
  exact ⟨E, U, V, c3 ax hO c1 c2 cE, fun W k => pU W (back k), fun W k => pV W (back k), os_sameline ax hO hO' c1 c2 sU,
    os_sameline ax hO hO' c1 c2 sV, k⟩

include hup hn in
/-- **Two half-planes at one edge, on one side of a third one and at the same angle with it, are one.** -/
theorem dih_same {f : P → P → ℝ} (pf : PrLen G f) {O A B C D P0 Q0 : P} {a : ℝ} (hPQ : P0 ≠ Q0) (rO : G.Cong O P0 O Q0)
    (rA : G.Cong A P0 A Q0) (rB : G.Cong B P0 B Q0) (n : ¬ G.Col O A B) (os : G.OSP P0 Q0 C D) (hC : IsDih G O A B C a)
    (hD : IsDih G O A B D a) {P1 Q1 : P} (kO : G.Cong O P1 O Q1) (kA : G.Cong A P1 A Q1)
    (kD : G.Cong D P1 D Q1) : G.Cong C P1 C Q1 := by
  have nC : ¬ G.Cong C P0 C Q0 := by obtain ⟨_, t, -⟩ := os; exact t.1
  have nD : ¬ G.Cong D P0 D Q0 := by obtain ⟨_, -, t⟩ := os; exact t.1
  have hOA := (ncne ax n).1
  -- a plane that holds o, a, b is the given one
  have sol : ∀ {X}, ¬ G.Cong X P0 X Q0 → Solid4 G O A B X := fun nX ⟨_, _, h, a1, a2, a3, a4⟩ =>
    nX (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup h a1 a2 a3 rO rA rB n a4)
  have sC := sol nC
  have sD := sol nD
  obtain ⟨U, V, pU, pV, sU, sV⟩ := dih_frame ax hup hn sC
  obtain ⟨-, V', -, pV', -, sV'⟩ := dih_frame ax hup hn sD
  have k1 := (dih_at ax hup hn pf sC pU pV sU sV).1 hC
  have k2 := (dih_at ax hup hn pf sD pU pV' sU sV').1 hD
  have m1 := dih_ncol ax hup hn sC sU sV
  have m2 := dih_ncol ax hup hn sD sU sV'
  have g := conga_of_isAng ax pf m1 m2 k1 k2
  have rU : G.Cong U P0 U Q0 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA rO rA rB (os_symm sU)
  -- v and v′ are off the plane, on one side
  have off : ∀ {X V : P}, ¬ G.Cong X P0 X Q0 → G.OS O A X V → ¬ G.Cong V P0 V Q0 := fun nX s k =>
    nX (os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA rO rA k s)
  have nV := off nC sV
  have nV' := off nD sV'
  have o1 := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA rO rA nC nV sV
  have o2 := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA rO rA nD nV' sV'
  have sy : ∀ {X Y : P}, G.OSP P0 Q0 X Y → G.OSP P0 Q0 Y X := fun ⟨R, a, b⟩ => ⟨R, b, a⟩
  have o3 : G.OSP P0 Q0 V V' := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ rO rA rB n (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ rO rA rB n (sy o1) os) o2
  -- the plane perpendicular to oa at o
  obtain ⟨R, S, hRS, qO, qU, qV⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn O U V
  have all := normal_all ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS qO qU qV (fun k => m1 (by cp ax k)) hOA.symm (pU A (crr ax _ _)) (pV A (crr ax _ _))
  have qV' := normal_mem ax hup m1 qO qU qV hOA.symm all (pV' A (crr ax _ _))
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hRS (u := ⟨O, qO⟩) (v := ⟨U, qU⟩) (w := ⟨V, qV⟩) m1
  have s : G.OS O U V V' := by
    have t1 : ¬ (G.planeG R S).Col ⟨O, qO⟩ ⟨U, qU⟩ ⟨V, qV⟩ := m1
    have t2 : ¬ (G.planeG R S).Col ⟨O, qO⟩ ⟨U, qU⟩ ⟨V', qV'⟩ := m2
    rcases ts_or_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 h9 t1 t2 with ⟨-, -, T, cT, bT⟩ | h
    · exfalso
      refine osp_not_tsp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ rO rA rB n o3 ⟨nV, nV', T.1, ?_, bT⟩
      exact plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 cT (ncne ax m1).1 rO rU
    · exact LFrame.os_of_T h
  have o := conga_os_out3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn g s
  have kV' : G.Cong V' P1 V' Q1 := os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA kO kA kD (os_symm sV')
  have kV : G.Cong V P1 V Q1 := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o; cp ax this) o.2.1.symm kO kV'
  exact os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hOA kO kA kV sV

end HalfPlanes

/-! ### §37, by Fig. 7 -/

section Fig7

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- **Bolyai, Appendix §37, by his Fig. 7**: "In am ||| bn reperitur tale a, ut sit am ≏ bn: si (per §34.) construatur extra
nbm, gt ||| bn, et fiant bg ⊥ gt, gc = gb, atque cp ||| gt; ponaturque tgd ita, ut efficiat cum tgb angulum illi aequalem,
quem pca cum pcb facit; atque quaeratur (per §36.) sectio dq ipsorum tgd, nba; fiatque ba ⊥ dq."
Let am ∥ bn in the plane α, t off α, gt ∥ bn, bg ⊥ gt, g the midpoint of bc, cp ∥ gt, and let θ be the angle of the
half-planes pcb and pca.
1. There is a half-plane tgd at the angle θ with tgb, on the side of a.
2. For every such d the planes tgd and α have a line dq in common; and if a′ is the mirror image of b in dq (so that
   ba′ ⊥ dq, and dq halves ba′), then a′ is on the line am, and a′m ≏ bn.
Proof, as Bolyai's: on the surface F of bn the L-lined triangles bgd and bca are similar, "manifesto db = da".
The theorem is absolute: it holds in Σ and in S. -/
theorem bolyai_37_fig7 {A M B N G0 T C P' P0 Q0 P1 Q1 : P} (h : G.BolyaiPar B N A M) (hPQ : P0 ≠ Q0)
    (rA : G.Cong A P0 A Q0) (rM : G.Cong M P0 M Q0) (rB : G.Cong B P0 B Q0) (rT : ¬ G.Cong T P0 T Q0)
    (hT : G.BolyaiPar G0 T B N) (pG : G.Per B G0 T) (mC : G.Midpoint G0 B C) (hP : G.BolyaiPar C P' G0 T)
    (hPQ1 : P1 ≠ Q1) (kG : G.Cong G0 P1 G0 Q1) (kT : G.Cong T P1 T Q1) (kB : G.Cong B P1 B Q1)
    {θ : ℝ} (hθ : IsDih G C P' B A θ) :
    (∃ D, G.OSP P1 Q1 A D ∧ IsDih G G0 T B D θ) ∧
    ∀ {D}, G.OSP P1 Q1 A D → IsDih G G0 T B D θ → ∀ {P2 Q2 : P}, P2 ≠ Q2 → G.Cong G0 P2 G0 Q2 → G.Cong T P2 T Q2 →
      G.Cong D P2 D Q2 →
      (∃ X Y, X ≠ Y ∧ ∀ Z, G.Col X Y Z ↔ (G.Cong Z P0 Z Q0 ∧ G.Cong Z P2 Z Q2)) ∧
      ∀ {X Y A'}, X ≠ Y → G.Cong X P0 X Q0 → G.Cong X P2 X Q2 → G.Cong Y P0 Y Q0 → G.Cong Y P2 Y Q2 → G.ReflectL X Y B A' →
        G.Col A M A' ∧ ∃ W, G.Col A M W ∧ G.Corr A' W B N := by
  obtain ⟨f, pf⟩ := prLen_exists ax hup hn
  have rN := par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rA rM rB h
  have h' := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hPQ rA rM rB h
  have hAMne := (ncne ax h.1).1
  have hBN := (ncne ax hT.1).1
  -- the line bn does not meet am, nor gt
  have nBA : ∀ {Z}, G.Col B N Z → ¬ G.Col A M Z := fun k1 k2 => par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ rA rM rB h k1 k2
  obtain ⟨R1, S1, hRS1, u1, u2, u3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B N G0
  have hT' := par_symm3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hRS1 u1 u2 u3 hT
  have nBG : ∀ {Z}, G.Col G0 T Z → ¬ G.Col B N Z := fun k1 k2 => par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS1 u1 u2 u3 hT k1 k2
  have hGT := (ncne ax hT'.1).1
  obtain ⟨hF, F9, -⟩ := F_plane ax hup hn hBN
  -- b, and the axis gt
  let b : {X : P // G.FSurf B N X} := ⟨B, Or.inl rfl⟩
  have ib : IsAxis G B N b.1 N := Or.inl ⟨rfl, rfl⟩
  -- a line parallel to bn is the axis of the point of F on it
  have line : ∀ {U V : P}, G.BolyaiPar U V B N → ∃ (t : {X : P // G.FSurf B N X}) (Nt : P), IsAxis G B N t.1 Nt ∧
      G.Col t.1 Nt U ∧ G.Col t.1 Nt V := by
    intro U V p
    obtain ⟨t, Nt, i, cU⟩ := axis_hit ax hup hn (A := B) (M := N) U
    have ne := isAxis_ne hBN i
    have htb : t.1 ≠ B := fun e => p.1 (by
      have o := isAxis_out ax hup hn hBN (X := B) (N := N) (N' := Nt) ib (by rw [e] at i; exact i)
      have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
      rw [e] at cU
      exact c3 ax o.2.1.symm (cll ax _ _) (by cp ax o') cU)
    have c := (isAxis_corr ax hup hn i ib htb).1
    obtain ⟨S', p', cS⟩ := par_line_from ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn c cU
    have o := omega_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn p' p
    have o' := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact ⟨t, Nt, i, cU, c3 ax o.1.symm (c3 ax ne cU cS (cll ax _ _)) (c3 ax ne cU cS (crr ax _ _)) (by cp ax o')⟩
  -- g, the point of F on gt
  obtain ⟨g, Ng, ig, g1, g2⟩ := line hT
  have hg := isAxis_ne hBN ig
  have toG : ∀ {Z}, G.Col g.1 Ng Z → G.Col G0 T Z := fun k => c3 ax hg g1 g2 k
  have hG0B : G0 ≠ B := fun e => nBG (cll ax G0 T) (by rw [e]; exact cll ax _ _)
  have hBC : B ≠ C := fun e => hG0B (by have b := mC.1; rw [← e] at b; exact (ax.h6 _ _ b).symm)
  -- c is the mirror image of b in gt, so it is on F
  have mir : ∀ {Z}, G.Col G0 T Z → G.Cong Z B Z C := fun {Z} k => by
    have q : G.Per Z G0 B := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pG) hGT.symm (by cp ax k)
    obtain ⟨C2, m2, e2⟩ := q
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mC] at e2
  have fC : G.FSurf B N C := reflect_axis_F ax hup hn ig ⟨G0, g1, mC, fun W k => mir (toG k)⟩ (Or.inl rfl)
  obtain ⟨c, hcC⟩ : ∃ c : {X : P // G.FSurf B N X}, c.1 = C := ⟨⟨C, fC⟩, rfl⟩
  subst hcC
  have hbc : b ≠ c := fun e => hBC (congrArg Subtype.val e)
  -- cp is the axis of c
  obtain ⟨R2, S2, hRS2, v1, v2, v3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn G0 T c.1
  have hPN : G.BolyaiPar c.1 P' B N := bolyai_7_space ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ax.h11 hup hn hP hT' (fun k =>
    par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS2 v1 v2 v3 hP (Z := G0) (c3 ax hBC.symm (cll ax _ _) (by cp ax k) (by cb ax mC.1)) (cll ax _ _))
  obtain ⟨c', Nc, ic, c1, c2⟩ := line hPN
  have ecc : c = c' := by
    by_contra e
    obtain ⟨K, iK⟩ := isAxis_exists c.2
    exact axes_disj ax hup hn ic iK (fun k => e (Subtype.ext k.symm)) c1 (cll ax _ _)
  subst ecc
  have hc := isAxis_ne hBN ic
  -- a, the point of F on am
  obtain ⟨a, Na, ia, a1, a2⟩ := line h'
  have ha := isAxis_ne hBN ia
  have toA : ∀ {Z}, G.Col a.1 Na Z → G.Col A M Z := fun k => c3 ax ha a1 a2 k
  have hab : b ≠ a := fun e => nBA (cll ax B N) (toA (by rw [← e]; exact cll ax _ _))
  have hab1 : B ≠ a.1 := fun e => hab (Subtype.ext e)
  -- the triangle bca on F
  have axP : G.Axial B N P0 Q0 := Or.inl ⟨rB, rN⟩
  have ra := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toA (cll ax _ _)) hAMne rA rM
  have rG : ¬ G.Cong G0 P0 G0 Q0 := fun k => rT (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 rB rN k hT)
  have rC : ¬ G.Cong c.1 P0 c.1 Q0 := fun k => rG (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cb ax mC.1) hBC rB k)
  have nF : ¬ (geomF G B N).Col b a c := fun k => rC (plane_of_colF ax hup hn hBN hPQ axP hab k rB ra)
  -- the midpoints
  have mg : (geomF G B N).Midpoint g b c := ⟨cross ax hup hn ib ig ic (cll ax _ _) g1 (cll ax _ _) mC.1, by
    have := mir (toG (cll ax g.1 Ng))
    change G.Cong B g.1 g.1 c.1
    cg ax this⟩
  obtain ⟨d, md⟩ := midpoint_exists hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 hF.h8 b a
  obtain ⟨m, mh⟩ := midpoint_exists hF.h1 hF.h2 hF.h3 hF.h4 hF.h5 hF.h6 hF.h7 hF.h8 c a
  obtain ⟨Nd, Ud, id, d1, d2⟩ := hit ax md.1
  obtain ⟨Nm, Um, im, m1, m2⟩ := hit ax mh.1
  have hd := isAxis_ne hBN id
  have hdb : d ≠ b := fun e => hab (by have := md.2; rw [e] at this; exact (hF.h3 _ _ _ (by cg hF this)))
  have hmc : m ≠ c := fun e => (ncne hF nF).2.2 (by have := mh.2; rw [e] at this; exact (hF.h3 _ _ _ (by cg hF this)).symm)
  have hgb : g ≠ b := fun e => hbc (by have := mg.2; rw [e] at this; exact (hF.h3 _ _ _ (by cg hF this)))
  have hgc : g ≠ c := fun e => hbc (by have := mg.2; rw [e] at this; exact (hF.h3 _ _ _ this))
  -- the triangles cgm and gbd on F
  have lin : ∀ {x y z : {X : P // G.FSurf B N X}}, (geomF G B N).Bet x y z → (geomF G B N).Col x z y := fun k => by cb hF k
  have n1 : ¬ (geomF G B N).Col c g m := fun k => nF (by
    have l1 := lin mg.1
    have l2 := lin mh.1
    -- b on cg, a on cm
    have q1 : (geomF G B N).Col c g b := by cp hF (c3 hF hbc (crr hF _ _) l1 (cll hF _ _))
    have q2 : (geomF G B N).Col c m a := c3 hF (ncne hF nF).2.2.symm (cll hF _ _) l2 (crr hF _ _)
    have q3 : (geomF G B N).Col c g a := c3 hF hmc.symm (cll hF _ _) (by cp hF k) q2
    have := c3 hF hgc.symm q1 q3 (cll hF _ _)
    exact this)
  have n2 : ¬ (geomF G B N).Col g b d := fun k => nF (by
    have l1 := lin mg.1
    have l2 := lin md.1
    have q1 : (geomF G B N).Col b g c := c3 hF hbc (cll hF _ _) l1 (crr hF _ _)
    have q2 : (geomF G B N).Col b d a := c3 hF hab (cll hF _ _) l2 (crr hF _ _)
    have q3 : (geomF G B N).Col b g a := c3 hF hdb.symm (cll hF _ _) (by cp hF k) q2
    exact c3 hF hgb.symm (cll hF _ _) q3 q1)
  obtain ⟨e1, e2, e3⟩ := F_mid_cong ax hup hn hBN mg md mh
  obtain ⟨α, hα⟩ := dih_exists ax hup hn pf (F_solid ax hup hn hBN ic n1)
  obtain ⟨β, hβ⟩ := dih_exists ax hup hn pf (F_solid ax hup hn hBN ig n2)
  have eαβ := F_dih ax hup hn hBN pf ic ig n1 n2 e1 e2 e3 hα hβ
  -- θ is the angle at c
  have s1 : G.OS c.1 Nc B g.1 := by
    have k := F_side ax hup hn hBN ic ig g1 hgc.symm
    exact os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k (cll ax _ _) (obet ax (bs ax mC.1) (fun e => by
      obtain ⟨_, -, t⟩ := k
      exact t.1 (by rw [e]; exact cll ax _ _))))
  have s2 : G.OS c.1 Nc A m.1 := by
    have k1 := F_side ax hup hn hBN ic im m1 hmc.symm
    have hU : Um ≠ c.1 := fun e => by
      obtain ⟨_, -, t⟩ := k1
      exact t.1 (by rw [e]; exact cll ax _ _)
    have k2 := os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k1 (cll ax _ _) (obet ax m2 hU)
    have k3 := F_side ax hup hn hBN ic ia a1 (ncne hF nF).2.2.symm
    exact os_symm (os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k2 k3)
  have hθ' : IsDih G c.1 Nc g.1 m.1 θ := dih_side ax s1 s2 (dih_edge ax hP.2.1.symm hc
    (c3 ax hc c1 c2 (cll ax _ _)) (c3 ax hc c1 c2 (crr ax _ _)) hθ)
  have eθ := dih_unique ax hup hn pf (F_solid ax hup hn hBN ic n1) hθ' hα
  -- so d gives the half-plane at the angle θ
  have hdθ : IsDih G G0 T B d.1 θ := by
    rw [eθ, eαβ]
    exact dih_edge ax hg hGT g1 g2 hβ
  -- the plane tgb
  have nGTB : ¬ G.Col G0 T B := fun k => nBG k (cll ax _ _)
  have onP : ∀ {R S : P}, G.Cong G0 R G0 S → G.Cong T R T S → G.Cong g.1 R g.1 S ∧ G.Cong Ng R Ng S := fun k1 k2 =>
    ⟨plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toG (cll ax _ _)) hGT k1 k2, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toG (crr ax _ _)) hGT k1 k2⟩
  obtain ⟨kg, kNg⟩ := onP kG kT
  have ax1 := axial_of kg kNg ig
  have kN := isAxis_in ax hup hn hPQ1 ax1 kB ib
  have ka : ¬ G.Cong a.1 P1 a.1 Q1 := fun k => nF (by
    have q1 := colF_of_plane ax hup hn hBN hPQ1 ax1 b g a kB kg k
    have q2 : (geomF G B N).Col b g c := c3 hF hbc (cll hF _ _) (lin mg.1) (crr hF _ _)
    exact c3 hF hgb.symm (cll hF _ _) q1 q2)
  have kA : ¬ G.Cong A P1 A Q1 := fun k => ka (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (toA (cll ax _ _)) hAMne k (par_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 kB kN k h'))
  have kd : ¬ G.Cong d.1 P1 d.1 Q1 := fun k => ka (plane_of_colF ax hup hn hBN hPQ1 ax1 hdb.symm
    (c3 hF hab (cll hF _ _) (lin md.1) (crr hF _ _)) kB k)
  have oA : G.OSP P1 Q1 a.1 A := os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hBN kB kN ka kA (F_side ax hup hn hBN ib ia a1 hab)
  have od : G.OSP P1 Q1 a.1 d.1 := by
    have k1 := F_side ax hup hn hBN ib id d1 hdb.symm
    have hU : Ud ≠ B := fun e => by
      obtain ⟨_, -, t⟩ := k1
      exact t.1 (by rw [e]; exact cll ax _ _)
    exact os_osp ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hBN kB kN ka kd (os_symm (os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 k1 (cll ax _ _) (obet ax d2 hU)))
  have sy : ∀ {X Y : P}, G.OSP P1 Q1 X Y → G.OSP P1 Q1 Y X := fun ⟨R, a, b⟩ => ⟨R, b, a⟩
  have oAd : G.OSP P1 Q1 A d.1 := osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ1 kG kT kB nGTB (sy oA) od
  refine ⟨⟨d.1, oAd, hdθ⟩, fun {D} oD hD {P2 Q2} hPQ2 lG lT lD => ?_⟩
  -- the plane tgd is the plane of the axes of g and d
  have ld := dih_same ax hup hn pf hPQ1 kG kT kB nGTB (osp_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hn hPQ1 kG kT kB nGTB (sy oAd) oD) hdθ hD lG lT lD
  obtain ⟨lg, lNg⟩ := onP lG lT
  have lNd := isAxis_in ax hup hn hPQ2 (axial_of lg lNg ig) ld id
  have rd := plane_of_colF ax hup hn hBN hPQ axP hab (lin md.1) rB ra
  have rNd := isAxis_in ax hup hn hPQ axP rd id
  have lB : ¬ G.Cong B P2 B Q2 := fun k => by
    obtain ⟨_, -, t⟩ := oD
    exact t.1 (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ2 lG lT k kG kT kB nGTB lD)
  have on : ∀ {Z}, G.Cong Z P0 Z Q0 → G.Cong Z P2 Z Q2 → G.Col d.1 Nd Z := fun k1 k2 =>
    plane_meet_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ ld lNd k2 rd rNd k1 rB lB
  refine ⟨⟨d.1, Nd, hd, fun Z => ⟨fun k => ⟨plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hd rd rNd, plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hd ld lNd⟩, fun k => on k.1 k.2⟩⟩, ?_⟩
  intro X Y A' hXY x0 x2 y0 y2 rf
  -- a is the mirror image of b in the axis of d
  have e0 : G.Cong d.1 B d.1 a.1 := by have := md.2; change G.Cong B d.1 d.1 a.1 at this; cg ax this
  have e1' := axis_equi ax hup hn hBN (u := b) (v := a) id e0 hdb
  have all : ∀ {Z}, G.Col d.1 Nd Z → G.Cong Z B Z a.1 := fun k => l4_17 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 k hd e0 e1'
  have mU : G.Midpoint Ud B a.1 := ⟨d2, by have := all d1; cg ax this⟩
  obtain ⟨K, cK, mK, eK⟩ := rf
  have xy : ∀ {Z}, G.Col X Y Z → G.Col d.1 Nd Z := fun k => by
    have cx := on x0 x2
    have cy := on y0 y2
    have q1 := c3 ax hd cx cy (cll ax _ _)
    have q2 := c3 ax hd cx cy (crr ax _ _)
    exact c3 ax hXY q1 q2 k
  have yx : ∀ {Z}, G.Col d.1 Nd Z → G.Col X Y Z := fun k => c3 ax hd (on x0 x2) (on y0 y2) k
  have eKU : K = Ud := foot_one ax (U := X) (V := Y) (X := B) cK (yx d1) (fun W k => ⟨A', mK, eK W k⟩)
    (fun W k => ⟨a.1, mU, all (xy k)⟩)
  rw [eKU] at mK
  have eA : A' = a.1 := reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 mK mU
  rw [eA]
  exact ⟨toA (cll ax _ _), Na, toA (crr ax _ _), isAxis_corr ax hup hn ia ib hab1.symm⟩

end Fig7

section Fig7Rc

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) {S : Set P}
include ax hup hn

/-- **"Reperitur tale a"**: in the figure of `bolyai_37_fig7`, once d is constructed (the angle θ laid off at gt), the point
a′ is constructed with ruler and compass: the line dq of the planes tgd and nba by §36, then ba′ ⊥ dq. -/
theorem bolyai_37_fig7_rc {A M B N G0 T C P' P0 Q0 P1 Q1 D : P} (h : G.BolyaiPar B N A M) (hPQ : P0 ≠ Q0)
    (rA : G.Cong A P0 A Q0) (rM : G.Cong M P0 M Q0) (rB : G.Cong B P0 B Q0) (rT : ¬ G.Cong T P0 T Q0)
    (hT : G.BolyaiPar G0 T B N) (pG : G.Per B G0 T) (mC : G.Midpoint G0 B C) (hP : G.BolyaiPar C P' G0 T)
    (hPQ1 : P1 ≠ Q1) (kG : G.Cong G0 P1 G0 Q1) (kT : G.Cong T P1 T Q1) (kB : G.Cong B P1 B Q1)
    {θ : ℝ} (hθ : IsDih G C P' B A θ) (oD : G.OSP P1 Q1 A D) (hD : IsDih G G0 T B D θ)
    (cA : RC3 G S A) (cM : RC3 G S M) (cB : RC3 G S B) (cG : RC3 G S G0) (cT : RC3 G S T) (cD : RC3 G S D) :
    ∃ A', RC3 G S A' ∧ G.Col A M A' ∧ ∃ W, G.Col A M W ∧ G.Corr A' W B N := by
  obtain ⟨-, H⟩ := bolyai_37_fig7 ax hup hn h hPQ rA rM rB rT hT pG mC hP hPQ1 kG kT kB hθ
  obtain ⟨P2, Q2, hPQ2, lG, lT, lD⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn G0 T D
  obtain ⟨⟨X, Y, hXY, hl⟩, H2⟩ := H oD hD hPQ2 lG lT lD
  have hGT : G0 ≠ T := hT.2.1.symm
  have kD : ¬ G.Cong D P1 D Q1 := by obtain ⟨_, -, t⟩ := oD; exact t.1
  have nD : ¬ G.Col G0 T D := fun k => kD (plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (by cp ax k) hGT kG kT)
  have nB : ¬ G.Col G0 T B := fun k => by
    obtain ⟨R, S', hRS, u1, u2, u3⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn B N G0
    exact par_line3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hRS u1 u2 u3 hT k (cll ax _ _)
  have lB : ¬ G.Cong B P2 B Q2 := fun k => kD (plane_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 hup hPQ2 lG lT k kG kT kB nB lD)
  obtain ⟨x0, x2⟩ := (hl X).1 (cll ax _ _)
  obtain ⟨U, V, cU, cV, hUV, hl'⟩ := bolyai_36_planes ax hup hn hPQ hPQ2 cA cM cB h.1 rA rM rB cG cT cD nD lG lT lD x0 x2
    ⟨B, rB, lB⟩
  have nU : ¬ G.Col U V B := fun k => lB ((hl' B).1 k).2
  obtain ⟨K, cK, fK⟩ := foot_ex ax B U V
  have rK := rc3_foot ax hup hn cU cV cB nU cK fK
  obtain ⟨A', mA⟩ := reflect_exists ax.h1 ax.h2 ax.h4 K B
  have rf : G.ReflectL U V B A' := ⟨K, cK, mA, fun W k => by
    obtain ⟨A2, m2, e2⟩ := fK W k
    rwa [reflect_unique ax.h1 ax.h2 ax.h3 ax.h5 m2 mA] at e2⟩
  have u := (hl' U).1 (cll ax _ _)
  have v := (hl' V).1 (crr ax _ _)
  exact ⟨A', rc3_reflect ax cB rK mA, H2 hUV u.1 u.2 v.1 v.2 rf⟩

end Fig7Rc

end Tarski
end Bolyai.Absolute
