import Bolyai.Gauss
import Bolyai.Figures

/-!
# tang² z as the ratio of two uniform lines (§43)

"unde (per §37) tang z², radio Lformi ad lubitum pro unitate assumto, geometrice determinari potest,
per duas lineas uniformes ejusdem curvaturae".

* `rcos_sech`, `rlen_of_sech`: a length x is constructed if and only if an angle with the cosine
  1 : cosh x is;
* `rcos_ratio`: the computation, with the arithmetic of angles of `Gauss.lean`;
* `rc_axes`, `rc_corr`: axes at the ends of a chord, by ruler and compass (§34);
* `rc_fourth`: the end of the second line;
* `LFrame.bolyai_43_tan`: the theorem.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

section Ratio

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ}
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
  (h10 : ∀ {A M B N C Q : P}, G.Corr B N A M → G.Corr C Q A M → ¬ G.Col B N C → G.Corr B N C Q)
  {S : Set P}

include ax h9 t hS

/-- 1 : cosh x is the cosine of a constructed angle, if x is a constructed length. -/
theorem rcos_sech {x : ℝ} (h : RLen ax l i S x) : RCos ax Φ S (1 / Real.cosh x) := by
  obtain ⟨a, ra, a1, e⟩ := ang_of_len ax h9 Φ t hS h
  obtain ⟨U, V, u, v, hUV, -⟩ := h
  obtain ⟨a0, -⟩ := rang_range ax h9 Φ ra
  refine ⟨_, rang_sub ax h9 Φ hS (rang_one ax h9 Φ u v hUV) ra a1 a1, ?_⟩
  have pi0 := half_pos Real.pi_pos
  rw [mul_sub, mul_one, Real.cos_pi_div_two_sub]
  have s0 := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 a0) (by linarith [mul_lt_mul_of_pos_left a1 pi0])
  have c0 := Real.cosh_pos x
  refine (sq_eq_sq₀ s0.le (one_div_pos.2 c0).le).1 ?_
  have a := Real.cosh_sq x
  rw [e] at a
  rw [div_pow, one_pow, eq_div_iff (pow_pos c0 2).ne', Real.sin_sq]
  linear_combination a

include h10

/-- The converse: a length x with cosh x = 1 : r. -/
theorem rlen_of_sech {r : ℝ} (h : RCos ax Φ S r) (r0 : 0 < r) :
    ∃ x, RLen ax l i S x ∧ 0 < x ∧ Real.cosh x * r = 1 := by
  obtain ⟨a, ra, a0, a1, e⟩ := rcos_acute ax h9 Φ h r0
  obtain ⟨X, O, _, x, o, -, n, -⟩ := id ra
  have rb := rang_sub ax h9 Φ hS (rang_one ax h9 Φ o x (ncne ax n).1) ra a1 a1
  obtain ⟨y, ry, y0, ey⟩ := len_of_ang ax h9 Φ t hS h10 rb (by linarith)
  refine ⟨y, ry, y0, ?_⟩
  rw [mul_sub, mul_one, Real.cos_pi_div_two_sub] at ey
  have c := Real.cosh_sq y
  have b := Real.sin_sq (Real.pi / 2 * a)
  rw [e] at b
  rw [ey] at c
  refine (sq_eq_sq₀ (mul_pos (Real.cosh_pos y) r0).le zero_le_one).1 ?_
  linear_combination c + Real.cosh y ^ 2 * b

/-- The computation: from p = 1 : cosh s and q = 1 : cosh w the number 1 : (1 + 4 (cosh s − 1)² (cosh w − 1)). -/
theorem rcos_ratio {O E : P} (o : RC G S O) (e : RC G S E) (hOE : O ≠ E) {p q : ℝ} (hp : RCos ax Φ S p)
    (hq : RCos ax Φ S q) (p0 : 0 < p) (q0 : 0 < q) :
    RCos ax Φ S (p ^ 2 * q / (p ^ 2 * q + 4 * ((1 - p) ^ 2 * (1 - q)))) := by
  have z : RCos ax Φ S 0 := ⟨1, rang_one ax h9 Φ o e hOE, by rw [mul_one, Real.cos_pi_div_two]⟩
  have hf := rcos_half ax h9 Φ t hS h10 o e hOE
  have down := fun {x} (h : RCos ax Φ S x) n => rcos_pow ax h9 Φ t hS h10 z h n
  have M := fun {x y} => rcos_mul ax h9 Φ t hS h10 (S := S) (x := x) (y := y) z
  have p1 := (rcos_lt ax h9 Φ hp).2
  have q1 := (rcos_lt ax h9 Φ hq).2
  have co : ∀ {x : ℝ}, RCos ax Φ S x → RCos ax Φ S ((1 - x) / 4) := fun {x} h => by
    have := rcos_avg ax h9 Φ t hS h10 z hf (rcos_neg ax h9 Φ (down h 1))
    convert this using 1; ring
  have hu : RCos ax Φ S (p ^ 2 * q) := by
    have := M (M hp hp) hq
    rwa [← pow_two] at this
  have hv : RCos ax Φ S ((1 - p) ^ 2 * (1 - q) / 64) := by
    have := M (M (co hp) (co hp)) (co hq)
    convert this using 1; ring
  have hs := rcos_avg ax h9 Φ t hS h10 z (down hu 8) hv
  have v0 : 0 < (1 - p) ^ 2 * (1 - q) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  have := rcos_div_pos ax h9 Φ t hS h10 (down hu 9) hs (by positivity) (by
    have : (0 : ℝ) < 2 ^ 9 := by norm_num
    rw [div_lt_iff₀ this]; norm_num; linarith)
  convert this using 1
  field_simp
  ring

omit h10 in
/-- **The axis at the other end of a chord**: if the angle at u between the chord ut and the ray un belongs to half
the chord, there is a ray at t with un ≏ tq. -/
theorem rc_corr {U T N E : P} (u : RC G S U) (v : RC G S T) (n : RC G S N) (nT : ¬ G.Col U T N)
    (mE : G.Midpoint E U T) (lt : ang ax Φ N U T < 1)
    (e : Real.cosh (l U E / i) * Real.sin (Real.pi / 2 * ang ax Φ N U T) = 1) :
    ∃ Q, RC G S Q ∧ G.Corr U N T Q := by
  have hUT := (ncne ax nT).1
  have r := rc_mid ax h9 u v mE
  have hEU : E ≠ U := fun e => hUT (by have := mE.2; rw [e] at this; exact ax.h3 _ _ _ (by cg ax this))
  have hET : E ≠ T := fun e => hUT (by have := mE.2; rw [e] at this; exact ax.h3 _ _ _ this)
  have nE : ¬ G.Col E U N := fun k => nT (c3 ax hEU (crr ax _ _) (by cb ax mE.1) k)
  have nE' : ¬ G.Col E T N := fun k => nT (c3 ax hET (by cb ax mE.1) (crr ax _ _) k)
  obtain ⟨X, pX, oX⟩ := l10_15 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 nE
  have nX : ¬ G.Col E U X := by obtain ⟨_, -, w⟩ := oX; exact w.1
  have nX' : ¬ G.Col E T X := fun k => nX (c3 ax hET (cll ax _ _) (by cb ax mE.1) k)
  have pX' : G.Per T E X := per_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 pX hEU.symm (by cb ax mE.1)
  have o1 : G.Out U T E := ⟨hUT.symm, hEU, Or.inr mE.1⟩
  have o2 : G.Out T U E := ⟨hUT, hET, Or.inr (bs ax mE.1)⟩
  have aU : ang ax Φ N U E = ang ax Φ N U T :=
    (ang_out ax Φ (fun k => nT (by cp ax k)) (orefl ax (ncne ax nT).2.1.symm) (out_symm o1)).symm
  -- the angle at t
  obtain ⟨Q, q, oQ, nQ, aQ⟩ := rang_at ax h9 Φ hS (a := ang ax Φ N U T) ⟨N, U, T, n, u, v, fun k => nT (by cp ax k), rfl⟩
    lt v r (N := N) (fun k => nE' (by cp ax k))
  have aT : ang ax Φ Q T E = ang ax Φ N U T := by rw [← aQ, ang_comm ax Φ (fun k => nQ (by cp ax k))]
  have par1 := par_of_sin ax h9 Φ t hS (D := U) (M := N) (B := E) (N := X) (fun k => nX (by cp ax k)) pX
    (os_sameline ax hEU hEU.symm (crr ax _ _) (cll ax _ _) oX) (by rw [aU]; exact lt) (by rw [aU]; exact e)
  have oX' : G.OS T E N X := os_sameline ax hEU hET.symm (by cb ax mE.1) (cll ax _ _) oX
  have oQX : G.OS T E Q X := os_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 oQ oX'
  have el : l T E / i = l U E / i := t.cong (by have := mE.2; cg ax this)
  have par2 := par_of_sin ax h9 Φ t hS (D := T) (M := Q) (B := E) (N := X) (fun k => nX' (by cp ax k)) pX' oQX
    (by rw [aT]; exact lt) (by rw [aT, el]; exact e)
  have ts : G.TS E X U T := ⟨fun k => nX (by cp ax k), fun k => nX' (by cp ax k), E, cll ax _ _, mE.1⟩
  have par := bolyai_7_mid ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 par1 par2 ts
  have m2 : ¬ G.Col T U Q := fun k => nQ (c3 ax hUT.symm (cll ax _ _) (by cb ax mE.1) k)
  refine ⟨Q, q, par, (Φ.conga_iff_ameas_eq ax h9 nT m2).2 ?_⟩
  have b1 := ang_comm ax Φ (X := N) (Y := U) (Z := T) (fun k => nT (by cp ax k))
  have b2 := ang_out ax Φ (X := Q) (Y := T) (Z := U) (fun k => m2 (by cp ax k)) (orefl ax (ncne ax m2).2.1.symm) (out_symm o2)
  have b3 := ang_comm ax Φ (X := Q) (Y := T) (Z := U) (fun k => m2 (by cp ax k))
  simp only [ang] at *
  rw [← b1, ← b3, b2, aT]

omit h10 in
/-- The acute angle that belongs to half of a constructed chord. -/
theorem half_chord {U T : P} (u : RC G S U) (v : RC G S T) (hUT : U ≠ T) :
    ∃ E a, G.Midpoint E U T ∧ RAng ax Φ S a ∧ a < 1 ∧ Real.cosh (l U E / i) * Real.sin (Real.pi / 2 * a) = 1 := by
  obtain ⟨E, mE⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U T
  have hEU : U ≠ E := fun e => hUT (by have := mE.2; rw [← e] at this; exact ax.h3 _ _ _ (by cg ax this))
  obtain ⟨a, ra, a1, ea⟩ := ang_of_len ax h9 Φ t hS (S := S) ⟨U, E, u, rc_mid ax h9 u v mE, hEU, rfl⟩
  obtain ⟨a0, -⟩ := rang_range ax h9 Φ ra
  refine ⟨E, a, mE, ra, a1, ?_⟩
  have pi0 := half_pos Real.pi_pos
  have s0 := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi0 a0) (by linarith [mul_lt_mul_of_pos_left a1 pi0])
  refine (sq_eq_sq₀ (mul_pos (Real.cosh_pos _) s0).le zero_le_one).1 ?_
  have a := Real.cosh_sq (l U E / i)
  rw [ea] at a
  rw [mul_pow, Real.sin_sq]
  linear_combination a

omit h10 in
/-- **§34 for a chord**: with ruler and compass, axes un ≏ wq at the ends of any chord. -/
theorem rc_axes {U W : P} (u : RC G S U) (w : RC G S W) (hUW : U ≠ W) :
    ∃ N Q, RC G S N ∧ RC G S Q ∧ G.Corr U N W Q := by
  obtain ⟨E, a, mE, ra, a1, e⟩ := half_chord ax h9 Φ t hS u w hUW
  obtain ⟨X, -, nX, -⟩ := rc_perp ax h9 u w hUW
  obtain ⟨N, n, -, nN, aN⟩ := rang_at ax h9 Φ hS ra a1 u w nX
  have b := ang_comm ax Φ (X := N) (Y := U) (Z := W) (fun k => nN (by cp ax k))
  obtain ⟨Q, q, c⟩ := rc_corr ax h9 Φ t hS u w n nN mE (by rw [b, aN]; exact a1) (by rw [b, aN]; exact e)
  exact ⟨N, Q, n, q, c⟩

/-- **The fourth line**: on the L-line through u with the axis un, on the side of w, a point t with
2 sinh ½ut = (2 sinh ½cd)² · 2 sinh ½uw (lengths in units of i). -/
theorem rc_fourth {C D U W N : P} (c : RC G S C) (d : RC G S D) (hCD : C ≠ D) (u : RC G S U) (w : RC G S W)
    (n : RC G S N) (nW : ¬ G.Col U N W) :
    ∃ T Q, RC G S T ∧ RC G S Q ∧ G.Corr U N T Q ∧ G.OS U N W T ∧
      Real.sinh (l U T / i / 2) = (2 * Real.sinh (l C D / i / 2)) ^ 2 * Real.sinh (l U W / i / 2) := by
  have hUW := (ncne ax nW).2.1
  have s0 := t.pos hCD
  have w0 := t.pos hUW
  have cs := one_lt_cosh s0
  have cw := one_lt_cosh w0
  have R := rcos_ratio ax h9 Φ t hS h10 c d hCD (rcos_sech ax h9 Φ t hS ⟨C, D, c, d, hCD, rfl⟩)
    (rcos_sech ax h9 Φ t hS ⟨U, W, u, w, hUW, rfl⟩) (by positivity) (by positivity)
  have hr : (1 / Real.cosh (l C D / i)) ^ 2 * (1 / Real.cosh (l U W / i)) /
      ((1 / Real.cosh (l C D / i)) ^ 2 * (1 / Real.cosh (l U W / i)) + 4 * ((1 - 1 / Real.cosh (l C D / i)) ^ 2 *
        (1 - 1 / Real.cosh (l U W / i)))) =
      1 / (1 + 4 * ((Real.cosh (l C D / i) - 1) ^ 2 * (Real.cosh (l U W / i) - 1))) := by
    field_simp
  rw [hr] at R
  have k0 : 0 < 1 + 4 * ((Real.cosh (l C D / i) - 1) ^ 2 * (Real.cosh (l U W / i) - 1)) := by
    have := mul_pos (pow_pos (sub_pos.2 cs) 2) (sub_pos.2 cw)
    linarith
  obtain ⟨x, ⟨Y, Z, y, z, hYZ, ex⟩, x0, e⟩ := rlen_of_sech ax h9 Φ t hS h10 R (one_div_pos.2 k0)
  rw [mul_one_div, div_eq_one_iff_eq k0.ne'] at e
  -- the direction of the chord
  obtain ⟨E0, a, mE0, ra, a1, ea⟩ := half_chord ax h9 Φ t hS y z hYZ
  obtain ⟨M, m, oM, nM, aM⟩ := rang_at ax h9 Φ hS ra a1 u n nW
  have hUM := (ncne ax nM).2.1
  obtain ⟨T, tt, oT, eT⟩ := rc_ray ax u m y z hUM hYZ
  have cT := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oT
  have nT : ¬ G.Col U T N := fun k => nM (by
    have := c3 ax oT.1.symm (cll ax _ _) cT k
    cp ax this)
  obtain ⟨E, mE⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 U T
  have aT : ang ax Φ N U T = a := by
    rw [← aM]; exact (ang_out ax Φ (fun k => nM (by cp ax k)) (orefl ax (ncne ax nM).1.symm) oT).symm
  have eE : l U E / i = l Y E0 / i := by
    have a1 := t.add mE.1
    have a2 := t.add mE0.1
    have b1 : l E U / i = l E T / i := t.cong (by have := mE.2; cg ax this)
    have b2 : l E0 Y / i = l E0 Z / i := t.cong (by have := mE0.2; cg ax this)
    have b3 : l U T / i = l Y Z / i := t.cong eT
    have b4 : l U E / i = l E U / i := t.cong (ax.h1 _ _)
    have b5 : l Y E0 / i = l E0 Y / i := t.cong (ax.h1 _ _)
    linarith
  obtain ⟨Q, q, cQ⟩ := rc_corr ax h9 Φ t hS u tt n nT mE (by rw [aT]; exact a1) (by rw [aT, eE]; exact ea)
  refine ⟨T, Q, tt, q, cQ, os_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (os_symm oM) (cll ax _ _) (out_symm oT), ?_⟩
  have eTx : l U T / i = x := by rw [← ex]; exact t.cong eT
  rw [eTx]
  have p1 := LFrame.sinh_pos_of_pos (half_pos x0)
  have p2 := LFrame.sinh_pos_of_pos (half_pos w0)
  have half : ∀ v : ℝ, Real.cosh v - 1 = 2 * Real.sinh (v / 2) ^ 2 := fun v => by
    have a := Real.cosh_two_mul (v / 2)
    have b := Real.cosh_sq (v / 2)
    rw [show 2 * (v / 2) = v by ring] at a
    linarith
  refine (sq_eq_sq₀ p1.le (by positivity)).1 ?_
  have h1 := half x
  have h2 := half (l C D / i)
  have h3 := half (l U W / i)
  rw [h2, h3] at e
  linear_combination -(1 / 2) * h1 + (1 / 2) * e

omit h10 in
/-- The circle of radius cd, measured by tang² z. -/
theorem disc_tan (hi : 0 < i) {σ : P → P → ℝ} (al : ArcLaw G l σ i) {μ : P → P → P → ℝ}
    (hμ : ∀ A B C, μ A B C = i ^ 2 * (Real.pi / 2 * defect ax Φ A B C)) {C N D B A : P} (c : G.Corr C N D B)
    (f : IsFoot G D B A C) (hCD : C ≠ D) (s : ℝ) : DiscArea G (ang ax Φ) μ l (l C D) s ↔
      s = Real.tan (Real.pi / 2 * (1 - ang ax Φ A C N)) ^ 2 * (Real.pi * i ^ 2) := by
  obtain ⟨-, -, -, e⟩ := arc_tan ax h9 Φ t hS hi al c f rfl
  have r0 : 0 < l C D := by have := mul_pos (t.pos hCD) hi; rwa [div_mul_cancel₀ _ hi.ne'] at this
  rw [disc_area ax h9 Φ hi t hμ hS r0 s, ← e]
  have a := Real.cosh_two_mul (l C D / i / 2)
  rw [Real.cosh_sq, show 2 * (l C D / i / 2) = l C D / i by ring, Real.cosh_eq] at a
  rw [show Real.pi * i ^ 2 * (Real.exp (l C D / i) - 2 + Real.exp (-(l C D / i))) =
    (2 * Real.sinh (l C D / i / 2)) ^ 2 * (Real.pi * i ^ 2) by linear_combination 2 * (Real.pi * i ^ 2) * a]

omit h9 hS h10 t in
theorem corr_sym (h9 : G.A9) {B N A M : P} (h : G.Corr B N A M) : G.Corr A M B N :=
  ⟨bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 h.1, conga_symm ax.h1 ax.h2 h.2⟩

end Ratio

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3) (L : G.LFrame)
include ax hup hn

/-- **Bolyai, Appendix §43: tang² z as the ratio of two uniform lines, for every circle.**  "Si jam radio dato s …
construatur (per §34) db ≏ cn; demissa ⊥ri ca ad db … habebitur z; unde (per §37) tang z², radio Lformi ad lubitum
pro unitate assumto, geometrice determinari potest, per duas lineas uniformes ejusdem curvaturae."
In a plane of S let cd = s be the radius of any circle, and u ≠ w any two points, the ends of the unit.  From
c, d, u, w ruler and compass give
* cn ≏ db and the foot a of c on db, hence z = R − acn, and 0 < z < R;
* the axes un₁ ≏ wn₂ of an L-line through u and w, and on the same L-line, on the side of w, a point t with its
  axis tn₃, such that arc ut : arc uw = tang² z.
So the circle of radius s is to □ = πi² as the arc ut is to the arc uw. -/
theorem bolyai_43_tan (hS : G.SPar) : ∃ i : ℝ, 0 < i ∧
    (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
      Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (Φ : (G.planeG P0 Q0).AFrame)
      {l σ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
      (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1) (_ : σ = fun X Y => L.arcLen ax hup hn X.1 Y.1)
      {c d u w : {X : P // G.Cong X P0 X Q0}}, c ≠ d → u ≠ w →
      ∃ n b a n₁ n₂ t n₃,
        (RC (G.planeG P0 Q0) {c, d, u, w} n ∧ RC (G.planeG P0 Q0) {c, d, u, w} b ∧
          RC (G.planeG P0 Q0) {c, d, u, w} a) ∧
        (RC (G.planeG P0 Q0) {c, d, u, w} n₁ ∧ RC (G.planeG P0 Q0) {c, d, u, w} n₂ ∧
          RC (G.planeG P0 Q0) {c, d, u, w} t ∧ RC (G.planeG P0 Q0) {c, d, u, w} n₃) ∧
        ((G.planeG P0 Q0).Corr c n d b ∧ IsFoot (G.planeG P0 Q0) d b a c) ∧
        ((G.planeG P0 Q0).Corr u n₁ w n₂ ∧ (G.planeG P0 Q0).Corr u n₁ t n₃ ∧ (G.planeG P0 Q0).OS u n₁ w t) ∧
        ∃ z, z = Real.pi / 2 * (1 - ang axT Φ a c n) ∧ 0 < z ∧ z < Real.pi / 2 ∧ 0 < σ u w ∧
          σ u t = Real.tan z ^ 2 * σ u w ∧
          ∀ {μ : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ},
            IsArea (G.planeG P0 Q0) μ → FlatSmall (G.planeG P0 Q0) μ l →
            ∀ s, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ l (l c d) s ↔ s / (Real.pi * i ^ 2) = σ u t / σ u w := by
  obtain ⟨i, hi, hX, H⟩ := L.s_plane ax hup hn hS
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT Φ {l σ} hl hσ {c d u w} hcd huw => ?_⟩
  obtain ⟨-, h9⟩ := plane_abs ax hup hPQ Φ.nE
  obtain ⟨t, hT, al⟩ := H hPQ axT h9 Φ
  subst hl hσ
  have h10 : ∀ {A M B N C Q : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
      (G.planeG P0 Q0).Corr C Q A M → ¬ (G.planeG P0 Q0).Col B N C →
      (G.planeG P0 Q0).Corr B N C Q := fun h h' k => plane_corr ax hup hn hPQ h h' k
  have rc : RC (G.planeG P0 Q0) {c, d, u, w} c := .given (by simp)
  have rd : RC (G.planeG P0 Q0) {c, d, u, w} d := .given (by simp)
  have ru : RC (G.planeG P0 Q0) {c, d, u, w} u := .given (by simp)
  have rw' : RC (G.planeG P0 Q0) {c, d, u, w} w := .given (by simp)
  obtain ⟨n, b, rn, rb, k⟩ := rc_axes axT h9 Φ t hT rc rd hcd
  have nd : ¬ (G.planeG P0 Q0).Col d b c := k.1.1
  obtain ⟨a, ca, pa⟩ := perp_foot axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 nd
  obtain ⟨n₁, n₂, r1, r2, k1⟩ := rc_axes axT h9 Φ t hT ru rw' huw
  have nw := (bolyai_par_os axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 axT.h8 k1.1).1
  obtain ⟨T, n₃, rT, r3, k2, os, e⟩ := rc_fourth axT h9 Φ t hT h10 rc rd hcd ru rw' r1 (fun q => nw (by cp axT q))
  obtain ⟨z0, z1, -, ez⟩ := arc_tan axT h9 Φ t hT hi al k ⟨ca, pa⟩ rfl
  have sy : ∀ {X Y N Q}, (G.planeG P0 Q0).Corr X N Y Q →
      L.arcLen ax hup hn X.1 Y.1 = 2 * i * Real.sinh ((L.amFrame ax).len ax X.1 Y.1 / i / 2) := fun h =>
    arc_chord axT h9 Φ t hT al (corr_sym axT h9 h)
  have w0 : 0 < L.arcLen ax hup hn u.1 w.1 := by
    rw [sy k1]; exact mul_pos (by linarith) (sinh_pos_of_pos (half_pos (t.pos huw)))
  have eT : L.arcLen ax hup hn u.1 T.1 = Real.tan (Real.pi / 2 * (1 - ang axT Φ a c n)) ^ 2 * L.arcLen ax hup hn u.1 w.1 := by
    rw [sy k1, sy k2, e, ez]; ring
  refine ⟨n, b, a, n₁, n₂, T, n₃, ⟨rn, rb, rc_foot axT h9 rd rb (ncne axT nd).1 rc ca pa⟩, ⟨r1, r2, rT, r3⟩,
    ⟨k, ca, pa⟩, ⟨k1, k2, os⟩, _, rfl, z0, z1, w0, eT, fun {μ} m hf s => ?_⟩
  have hμ := area_unit axT h9 Φ hi t hT m hf
  have k0 : 0 < Real.pi * i ^ 2 := by have := Real.pi_pos; positivity
  beta_reduce
  rw [disc_tan axT h9 Φ t hT hi al hμ k ⟨ca, pa⟩ hcd s, eT, mul_div_cancel_right₀ _ w0.ne', div_eq_iff k0.ne']

end LFrame

end Tarski
end Bolyai.Absolute
