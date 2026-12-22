import Bolyai.Round

/-!
# The law of sines, absolutely; circles in Σ and on F; the equation of L

This belongs to §21, §25, §31 and §32.

* `LFrame.bolyai_25_abs`: §25 as Bolyai states it, whether Σ or S holds.  In every triangle the
  circumferences with the sides as radii are as the sines of the opposite angles.  In S this is
  §31, I with ○r = πi(e^{r/i} − e^{−r/i}); the case of Σ, which Bolyai's proof leaves out, is new.
* `LFrame.bolyai_21_circle`: on F, ○r = 2πr and ⊙r = πr² for a radius r measured along an L-line.
* `LFrame.bolyai_32_sigma`: the equations of Σ: ○r = 2πr, sin α = a : c, α + β = R, c² = a² + b²,
  ⊙r = πr².
* `LFrame.bolyai_32_line`: the equation of the L-line, Y = X + √(X² − 1), its arc
  z = i√(X² − 1) = i cot cbn, and the converse; the second equation for a, b, c, and
  cot α · cot β = ½(e^{c/i} + e^{−c/i}).

For Σ:
* `sigma_sine`: in right triangles with an equal angle, leg and hypotenuse are proportional;
* `sigma_sin`: this ratio is the sine of the measured angle, by the half-angle step (`sine_unique`);
* `circ_of_chord`: from the sides 2r sin(π : 4·2ⁿ) of the inscribed polygons to 2πr;
* `disc_sigma`: πr² is the only number between the inscribed and the circumscribed polygons.
-/

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.whitespace false

namespace Bolyai.Absolute
namespace Tarski

variable {P : Type*} {G : Tarski P}

/-! ### The equation of the L-line -/

section LineL

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} {i : ℝ} (hi : 0 < i)
  (t : Trig G (ang ax Φ) (fun X Y => l X Y / i)) (hS : G.SPar)
include ax h9 hi t hS

omit ax h9 hi t hS in
/-- cosh y = e^x gives sinh y = √(e^{2x} − 1) and e^y = e^x + √(e^{2x} − 1). -/
theorem line_real {x y : ℝ} (hy : 0 ≤ y) (e : Real.exp x = Real.cosh y) :
    Real.sinh y = √(Real.exp (2 * x) - 1) ∧ Real.exp y = Real.exp x + √(Real.exp (2 * x) - 1) := by
  have h : √(Real.exp (2 * x) - 1) = Real.sinh y := by
    have : Real.exp (2 * x) - 1 = Real.sinh y ^ 2 := by
      rw [show 2 * x = x + x by ring, Real.exp_add, e, ← pow_two, Real.cosh_sq]; ring
    rw [this]; exact Real.sqrt_sq (sinh_nn hy)
  rw [h]
  exact ⟨rfl, by rw [e, Real.cosh_add_sinh]⟩

omit ax h9 hi t hS in
/-- The converse: e^y = e^x + √(e^{2x} − 1) gives e^x = cosh y. -/
theorem line_real_conv {x y : ℝ} (hx : 0 ≤ x) (e : Real.exp y = Real.exp x + √(Real.exp (2 * x) - 1)) :
    Real.exp x = Real.cosh y := by
  have p : 0 ≤ Real.exp (2 * x) - 1 := by
    have := Real.add_one_le_exp (2 * x); linarith
  have q := Real.sq_sqrt p
  have e2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have m : Real.exp y * (Real.exp x - √(Real.exp (2 * x) - 1)) = 1 := by
    rw [e]; linarith [pow_two (√(Real.exp (2 * x) - 1))]
  have n : Real.exp (-y) = Real.exp x - √(Real.exp (2 * x) - 1) := by
    refine mul_left_cancel₀ (Real.exp_pos y).ne' ?_
    rw [m, ← Real.exp_add]; simp
  rw [Real.cosh_eq, n, e]; ring

omit hi t hS in
/-- The parallel seen from the foot of the perpendicular. -/
theorem par_from_foot {A M B N C : P} (h : G.BolyaiPar B N A M) (o : G.Out A C M) :
    ∃ M', G.BolyaiPar B N C M' ∧ G.Bet A C M' ∧ M' ≠ C := by
  obtain ⟨M2, b, hM⟩ := extend_distinct ax.h1 ax.h2 ax.h3 ax.h4 ax.h6 ax.h7 ax.h8 A C
  have hA : M2 ≠ A := fun e => o.1 (by rw [e] at b; exact (ax.h6 _ _ b).symm)
  have oM : G.Out A M2 M := out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 ⟨hA, o.1, Or.inr b⟩ o
  exact ⟨M2, bolyai_par_fwd ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 h oM b hM.symm, b, hM.symm⟩

/-- **The equation of L** (§32.II): am the axis, b on L, c the foot of b on am, x = ac, y = cb, all in
units of i.  Then e^y = e^x + √(e^{2x} − 1), the arc ab is √(e^{2x} − 1), and with u = cbn:
X = 1 : sin u, Y = cot ½u, arc ab = cot u. -/
theorem line_eq {σ : P → P → ℝ} (al : ArcLaw G l σ i) {A M B N C : P} (c : G.Corr B N A M)
    (f : IsFoot G A M C B) :
    G.Out A C M ∧ Real.exp (l C B / i) = Real.exp (l A C / i) + √(Real.exp (2 * (l A C / i)) - 1) ∧
      σ A B = i * √(Real.exp (2 * (l A C / i)) - 1) ∧
      Real.exp (l A C / i) * Real.sin (Real.pi / 2 * ang ax Φ N B C) = 1 ∧
      Real.exp (l C B / i) * Real.sin (Real.pi / 2 * ang ax Φ N B C / 2) =
        Real.cos (Real.pi / 2 * ang ax Φ N B C / 2) ∧
      σ A B * Real.sin (Real.pi / 2 * ang ax Φ N B C) =
        i * Real.cos (Real.pi / 2 * ang ax Φ N B C) := by
  obtain ⟨o, e⟩ := corr_exp ax h9 Φ t hS c f.1 f.2
  have y0 : 0 ≤ l C B / i := div_nonneg (tnn ax hi t C B) hi.le
  obtain ⟨r1, r2⟩ := line_real y0 e
  have s := al.half c f.1 f.2
  obtain ⟨M', p, bM, hM'⟩ := par_from_foot ax h9 c.1 o
  have cM' : G.Col A M M' := by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o
    exact c3 ax o.1.symm (cll ax _ _) (by cp ax this) (Or.inl bM)
  have pB : G.Per B C M' := per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (f.2 M' cM')
  obtain ⟨g, g0, g1, eg, sg, tg⟩ := par_compl ax h9 Φ t hS p pB
  have eBC : l B C / i = l C B / i := t.cong (ax.h1 _ _)
  simp only [eBC] at sg tg
  rw [eg, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have cg : Real.cosh (l C B / i) * Real.cos g = 1 := by
    have k := Real.sin_sq_add_cos_sq g
    have k0 := Real.cos_pos_of_mem_Ioo (x := g) ⟨by linarith, g1⟩
    have sq := Real.cosh_sq (l C B / i)
    have h1 : (Real.cosh (l C B / i) * Real.cos g) ^ 2 = 1 := by
      rw [mul_pow, sq]
      rw [tg, mul_pow] at k
      linarith
    exact (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).1 (by rw [h1, one_pow])
  refine ⟨o, r2, by rw [s, r1], by rw [e]; exact cg, ?_, by rw [s, tg]; ring⟩
  -- the half angle
  obtain ⟨h, hh⟩ : ∃ h, h = (Real.pi / 2 - g) / 2 := ⟨_, rfl⟩
  rw [← hh]
  have ch := Real.cos_pos_of_mem_Ioo (x := h) ⟨by linarith, by linarith⟩
  have a1 := Real.sin_two_mul h
  have a2 := Real.cos_two_mul h
  rw [show 2 * h = Real.pi / 2 - g by rw [hh]; ring] at a1 a2
  rw [Real.sin_pi_div_two_sub] at a1
  rw [Real.cos_pi_div_two_sub] at a2
  refine mul_left_cancel₀ (show 2 * Real.cos h ≠ 0 by positivity) ?_
  have b1 : Real.exp (l C B / i) = Real.cosh (l C B / i) + Real.sinh (l C B / i) :=
    (Real.cosh_add_sinh _).symm
  have b2 : 2 * Real.cos h * (Real.exp (l C B / i) * Real.sin h) = Real.exp (l C B / i) * Real.cos g := by
    rw [a1]; ring
  rw [b2, b1, add_mul, cg, ← tg]
  linarith

/-- **The equation determines L**: a point b with the foot c on the ray am, whose x = ac and y = cb
satisfy e^y = e^x + √(e^{2x} − 1), is on the L-line of am. -/
theorem line_eq_conv {A M B C : P} (n : ¬ G.Col A M B) (f : IsFoot G A M C B) (r : G.OnRay A M C)
    (e : Real.exp (l C B / i) = Real.exp (l A C / i) + √(Real.exp (2 * (l A C / i)) - 1)) :
    ∃ N, G.Corr B N A M := by
  have hAM := (ncne ax n).1
  have k := line_real_conv (div_nonneg (tnn ax hi t A C) hi.le) e
  have hCB : C ≠ B := fun h => n (by rw [← h]; exact f.1)
  have y0 := t.pos hCB
  -- c is not a
  have hCA : C ≠ A := fun h => by
    rw [h, tself ax hi t A, zero_div, Real.exp_zero] at k
    have h1 := Real.cosh_sq (l A B / i)
    rw [← k] at h1
    rw [h] at y0
    have h2 := LFrame.sinh_pos_of_pos y0
    have : 0 < Real.sinh (l A B / i) ^ 2 := by positivity
    linarith
  have o := r.resolve_left hCA
  obtain ⟨N, p⟩ := bolyai_par_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 n
  obtain ⟨A0, F, W, bA0, bF, hWF, oW, pF, g⟩ := bolyai_5_detail ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 (angle_cont ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11) p
  have cc : G.Corr B N F W := ⟨pF, conga_symm ax.h1 ax.h2 g⟩
  have oM : G.Col A M C := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 o |> fun h => by cp ax h
  -- both parallels seen from c
  obtain ⟨M1, p1, b1, h1⟩ := par_from_foot ax h9 p o
  have hFW : F ≠ W := (ncne ax pF.1).1
  have h0M := oW.2.1.symm
  have cW : G.Col A0 M W := by
    have := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oW
    cp ax this
  have cF' : G.Col A0 M F := c3 ax oW.1.symm (cll ax _ _) (by cp ax cW) (by cb ax bF)
  have cA' : G.Col A0 M A := by cb ax bA0
  have cC' : G.Col A0 M C := c3 ax hAM (by cb ax bA0) (crr ax _ _) oM
  have fF : IsFoot G F W C B := by
    refine ⟨c3 ax h0M cF' cW cC', fun U hU => f.2 U ?_⟩
    exact c3 ax h0M cA' (crr ax _ _)
      (c3 ax hFW (c3 ax h0M cF' cW (cll ax _ _)) (c3 ax h0M cF' cW (crr ax _ _)) hU)
  obtain ⟨oF, eF⟩ := corr_exp ax h9 Φ t hS cc fF.1 fF.2
  obtain ⟨M2, p2, b2, h2⟩ := par_from_foot ax h9 pF oF
  have o12 : G.Out C M1 M2 := bolyai_par_unique ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 p1)
    (bolyai_par_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 ax.h11 p2)
  have b1' : G.Bet A C M2 := bs ax (bet_of_out_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 o12 (bs ax b1))
  have oAF : G.Out C A F := out_of_bet_bet ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 hCA.symm oF.1.symm h2 b1' b2
  have e1 : l A C = l F C := by
    have := Real.exp_injective (k.trans eF.symm)
    exact (div_left_inj₀ hi.ne').1 this
  have e2 : G.Cong C A C F := t.eq (by
    have a := t.cong (ax.h1 C A)
    have b := t.cong (ax.h1 C F)
    change l C A / i = l C F / i
    rw [a, b, e1])
  have hAF : A = F := out_cong_eq ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 oAF e2
  subst hAF
  exact ⟨N, corr_out ax cc (out_trans ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (out_symm oF) o)⟩

end LineL

/-! ### Σ: the trigonometry of the plane -/

section SigmaTrig

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) (F : G.Frame) (hS : ¬ G.SPar)
include ax h9 hS

/-- The acute angles of a right triangle, in Σ. -/
theorem sigma_range {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    0 < ang ax Φ B A C ∧ 0 < ang ax Φ A B C ∧ ang ax Φ B A C + ang ax Φ A B C = 1 := by
  have q := right_sum ax h9 Φ hS n p
  have e := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
  have q1 := Φ.ameas_pos ax h9 (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
  have q2 := Φ.ameas_pos ax h9 (A := A) (B := B) (C := C) (fun k => n (by cp ax k))
  exact ⟨q1, q2, by linarith⟩

/-- **Similar right triangles**, in Σ: leg : hypotenuse depends on the angle only. -/
theorem sigma_sine {A B C A' B' C' : P} (n : ¬ G.Col A C B) (p : G.Per A C B)
    (n' : ¬ G.Col A' C' B') (p' : G.Per A' C' B') (e : ang ax Φ B' A' C' = ang ax Φ B A C) :
    F.len ax B' C' / F.len ax A' B' = F.len ax B C / F.len ax A B := by
  obtain ⟨hAC, hAB, hCB⟩ := ncne ax n
  obtain ⟨hAC', hAB', hCB'⟩ := ncne ax n'
  obtain ⟨Y, oY, lY⟩ := ray_len ax F hAB (F.len_pos ax hAB')
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nY : ¬ G.Col A C Y := fun k => n (c3 ax oY.1.symm (cll ax _ _) (by cp ax k) (by cp ax cY))
  have r := sigma_range ax h9 Φ hS n p
  have lin := hgt_lin ax h9 Φ F hS n (by linarith) oY
  obtain ⟨H, cH, pH⟩ := foot_ex ax Y A C
  rw [hgt_eq ax F cH pH, hgt_eq ax F (crr ax A C) (foot_all ax hAC (crr ax _ _) (cll ax _ _) hAC p), lY] at lin
  -- the foot of y is on the ray ac, since the angle at a is acute
  have eq : F.len ax H Y = F.len ax C' B' := by
    obtain ⟨Z, oZ, eZ⟩ := LFrame.ray_pt ax hAC.symm hAC'
    have cZ := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oZ
    have nZ : ¬ G.Col A Z Y := fun k => nY (c3 ax oZ.1.symm (cll ax _ _) cZ k)
    have a1 := ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := Y) (Z' := Z) (fun k => n (by cp ax k)) oY oZ
    have g := sas ax h9 Φ (X := B') (Y := A') (Z := C') (X' := Y) (Y' := A) (Z' := Z)
      (fun k => n' (by cp ax k)) (fun k => nZ (by cp ax k)) (by rw [e, a1])
      ((F.cong_iff_len_eq ax).2 lY.symm) (cong_symm ax.h1 ax.h2 eZ)
    have pZ : G.Per A Z Y := per_cong3 ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 p'
      ⟨cong_symm ax.h1 ax.h2 eZ, (F.cong_iff_len_eq ax).2 lY.symm, by cg ax g⟩
    have : H = Z := foot_one ax cH (by cp ax cZ) pH
      (foot_all ax hAC (by cp ax cZ) (cll ax _ _) oZ.1.symm pZ)
    rw [this]
    exact F.len_cong ax (cong_symm ax.h1 ax.h2 (by cg ax g))
  rw [eq, F.len_comm ax C' B', F.len_comm ax C B] at lin
  rw [div_eq_div_iff (F.len_pos ax hAB').ne' (F.len_pos ax hAB).ne']
  linarith

/-- **The sine in Σ**: in a triangle right at c, a = sin α · c, with α = bac measured in right
angles.  So α + β = R and c² = a² + b², "aequationes notae fundamentales". -/
theorem sigma_sin {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    F.len ax B C = Real.sin (Real.pi / 2 * ang ax Φ B A C) * F.len ax A B := by
  classical
  let S : ℝ → ℝ := fun w => if h : 0 < w ∧ w < 1 then
    F.len ax (right_exists ax h9 Φ h.1 h.2).choose_spec.choose
      (right_exists ax h9 Φ h.1 h.2).choose_spec.choose_spec.choose /
    F.len ax (right_exists ax h9 Φ h.1 h.2).choose
      (right_exists ax h9 Φ h.1 h.2).choose_spec.choose else 0
  have val : ∀ {A B C : P}, ¬ G.Col A C B → G.Per A C B →
      S (ang ax Φ B A C) = F.len ax B C / F.len ax A B := by
    intro A B C n p
    have r := sigma_range ax h9 Φ hS n p
    have h : 0 < ang ax Φ B A C ∧ ang ax Φ B A C < 1 := ⟨r.1, by linarith [r.2.1, r.2.2]⟩
    change (if h : 0 < ang ax Φ B A C ∧ ang ax Φ B A C < 1 then _ else _) = _
    split
    · rename_i h'
      have s := (right_exists ax h9 Φ h'.1 h'.2).choose_spec.choose_spec.choose_spec
      exact sigma_sine ax h9 Φ F hS n p s.1 s.2.1 s.2.2
    · rename_i h'
      exact absurd h h'
  -- the value at the complement: the other leg
  have co : ∀ {A B C : P}, ¬ G.Col A C B → G.Per A C B →
      S (1 - ang ax Φ B A C) = F.len ax A C / F.len ax A B := by
    intro A B C n p
    have r := sigma_range ax h9 Φ hS n p
    have v := val (A := B) (B := A) (C := C) (fun k => n (by cp ax k)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
    rw [← show ang ax Φ A B C = 1 - ang ax Φ B A C by linarith, v, F.len_comm ax B A]
  have r := sigma_range ax h9 Φ hS n p
  have key := sine_unique (S := S)
    (fun w a b => by
      obtain ⟨A, B, C, n, p, e⟩ := right_exists ax h9 Φ a b
      rw [← e, val n p]
      exact div_pos (F.len_pos ax (ncne ax n).2.2.symm) (F.len_pos ax (ncne ax n).2.1))
    (fun w a b => by
      obtain ⟨A, B, C, n, p, e⟩ := right_exists ax h9 Φ a b
      have r := sigma_range ax h9 Φ hS n p
      obtain ⟨N, bN, hNA, hNB, p1, p2⟩ := altitude ax h9 Φ (A := C) (B := A) (C := B)
        (fun k => n (by cp ax k)) (by
          have := ang_comm ax Φ (X := C) (Y := A) (Z := B) n
          linarith [r.1, r.2.1, r.2.2]) (by
          have := ang_comm ax Φ (X := C) (Y := B) (Z := A) (fun k => n (by cp ax k))
          linarith [r.1, r.2.1, r.2.2])
      have nA : ¬ G.Col A N C := fun k => n (c3 ax hNA.symm (cll ax _ _) k (by cb ax bN))
      have nB : ¬ G.Col B N C := fun k => n (by
        have := c3 ax hNB.symm (cll ax _ _) k (by cb ax bN); cp ax this)
      have o1 := ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := N) (Z' := C) (fun k => n (by cp ax k))
        (obet ax bN hNA) (orefl ax (ncne ax n).1.symm)
      have o2 := ang_out ax Φ (X := A) (Y := B) (Z := C) (X' := N) (Z' := C) (fun k => n (by cp ax k))
        (obet ax (bs ax bN) hNB) (orefl ax (ncne ax n).2.2)
      have c1 := ang_comm ax Φ (X := C) (Y := A) (Z := N) (fun k => nA (by cp ax k))
      have c2 := ang_comm ax Φ (X := C) (Y := B) (Z := N) (fun k => nB (by cp ax k))
      have v1 := co nA p1
      have v2 := co nB p2
      rw [c1, ← o1] at v1
      rw [c2, ← o2] at v2
      have w1 := co n p
      have w2 := co (A := B) (B := A) (C := C) (fun k => n (by cp ax k)) (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
      rw [w1] at v1
      rw [w2] at v2
      have w3 := val n p
      have l := F.len_add ax bN
      rw [F.len_comm ax N B] at l
      have c0 := F.len_pos ax (ncne ax n).2.1
      have a0 := F.len_pos ax (ncne ax n).2.2.symm
      have b0 := F.len_pos ax (ncne ax n).1
      rw [← e, w1, w3]
      rw [F.len_comm ax B A] at v2
      rw [div_eq_div_iff c0.ne' b0.ne'] at v1
      rw [div_eq_div_iff c0.ne' a0.ne'] at v2
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      rw [pow_two, pow_two, pow_two, v1, v2, ← add_mul, add_comm, ← l])
    (fun w a b => by
      obtain ⟨A, B, C, n, p, e⟩ := right_exists ax h9 Φ a (show w < 1 by linarith)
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
      have r := sigma_range ax h9 Φ hS n p
      have a1 := ang_out ax Φ (X := A) (Y := B) (Z := C) (X' := A) (Z' := Q) (fun k => n (by cp ax k))
        (orefl ax hAB) (out_symm (obet ax mQ.1 hCB))
      have a2 := ang_cong ax Φ (X := A) (Y := Q) (Z := B) (X' := A) (Y' := B) (Z' := Q)
        (fun k => nT (by cp ax k)) (by cg ax eQ) (ax.h1 _ _) (by cg ax eQ)
      have a3 := ang_comm ax Φ (X := B) (Y := Q) (Z := A) (fun k => nT (by cp ax k))
      obtain ⟨N, bN, hNA, hNQ, p1, p2⟩ := altitude ax h9 Φ (A := B) (B := A) (C := Q)
        (fun k => nT (by cp ax k)) (by linarith [s1, s2, s3, b]) (by linarith [r.1, r.2.2])
      have nN : ¬ G.Col A N B := fun k => nT (c3 ax hNA.symm (cll ax _ _) k (by cb ax bN))
      have nN' : ¬ G.Col Q N B := fun k => nT (c3 ax hNQ (by cb ax bN) (by cp ax k) (crr ax _ _))
      have o := ang_out ax Φ (X := B) (Y := A) (Z := Q) (X' := B) (Z' := N) nT (orefl ax hAB.symm)
        (obet ax bN hNA)
      have o' := ang_out ax Φ (X := B) (Y := Q) (Z := A) (X' := B) (Z' := N) (fun k => nT (by cp ax k))
        (orefl ax hBQ) (obet ax (bs ax bN) hNQ)
      have k1 := co nN p1
      have k2 := co nN' p2
      have v := val n p
      rw [show 1 - ang ax Φ B Q N = w by linarith] at k2
      rw [show ang ax Φ B A N = 2 * w by linarith] at k1
      rw [e] at v
      have l1 := F.len_add ax bN
      have l2 := F.len_add ax mQ.1
      have l3 : F.len ax A Q = F.len ax A B := F.len_cong ax (by cg ax eQ)
      have l4 : F.len ax B C = F.len ax C Q := F.len_cong ax mQ.2
      have c0 := F.len_pos ax hAB
      have q0 := F.len_pos ax hBQ
      rw [F.len_comm ax Q B] at k2
      rw [F.len_comm ax N Q] at l1
      rw [eq_div_iff c0.ne'] at k1 v
      rw [eq_div_iff q0.ne'] at k2
      refine mul_right_cancel₀ c0.ne' ?_
      rw [k1]
      have : F.len ax B Q = 2 * (S w * F.len ax A B) := by rw [v]; linarith
      rw [this] at k2
      linarith [k2, l1, l3]) r.1 (show ang ax Φ B A C < 1 by linarith [r.2.1, r.2.2])
  rw [← key, val n p]
  have := (F.len_pos ax (ncne ax n).2.1).ne'
  field_simp

/-- The other leg: b = cos α · c. -/
theorem sigma_cos {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    F.len ax A C = Real.cos (Real.pi / 2 * ang ax Φ B A C) * F.len ax A B := by
  have r := sigma_range ax h9 Φ hS n p
  have s := sigma_sin ax h9 Φ F hS (A := B) (B := A) (C := C) (fun k => n (by cp ax k))
    (per_symm ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 p)
  rw [show ang ax Φ A B C = 1 - ang ax Φ B A C by linarith, mul_sub, mul_one,
    Real.sin_pi_div_two_sub, F.len_comm ax B A] at s
  exact s

/-- The chord of an isosceles triangle in Σ: 2r sin of half the apex angle. -/
theorem sigma_chord {A X Y : P} {r : ℝ} (n : ¬ G.Col X A Y) (eX : F.len ax A X = r)
    (eY : F.len ax A Y = r) :
    F.len ax X Y = 2 * r * Real.sin (Real.pi / 2 * ang ax Φ X A Y / 2) := by
  have c : G.Cong A X A Y := (F.cong_iff_len_eq ax).2 (by rw [eX, eY])
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 X Y
  have hXY := (ncne ax n).2.1
  have hMX : M ≠ X := fun e => hXY (by rw [e] at mM; exact ax.h3 _ _ _ (by have := mM.2; cg ax this))
  have hMY : M ≠ Y := fun e => hXY (by rw [e] at mM; exact ax.h3 _ _ _ (by have := mM.2; cg ax this))
  have nM : ¬ G.Col A M X := fun k => n (c3 ax hMX.symm (cll ax _ _) (by cp ax k) (by cb ax mM.1))
  have pM : G.Per A M X := ⟨Y, mM, c⟩
  have nT : ¬ G.Col A X Y := fun k => n (by cp ax k)
  have s1 := ang_split ax h9 Φ nT mM.1 hMX hMY
  have s2 := ang_cong ax Φ (X := M) (Y := A) (Z := Y) (X' := M) (Y' := A) (Z' := X)
    (fun k => nT (c3 ax hMY (by cp ax k) (by cb ax mM.1) (crr ax _ _)))
    (cong_refl ax.h1 ax.h2 _ _) (by cg ax c) (by have := mM.2; cg ax this)
  have s3 := ang_comm ax Φ (X := M) (Y := A) (Z := X) nM
  have s := sigma_sin ax h9 Φ F hS nM pM
  have l := F.len_add ax mM.1
  have l2 : F.len ax X M = F.len ax M Y := F.len_cong ax mM.2
  rw [show Real.pi / 2 * ang ax Φ X A Y / 2 = Real.pi / 2 * ang ax Φ X A M by linarith [mul_comm (Real.pi / 2) (ang ax Φ X A Y), congrArg (fun z => Real.pi / 2 * z) (show ang ax Φ X A Y = 2 * ang ax Φ X A M by linarith)], ← eX]
  linarith

end SigmaTrig

/-! ### Σ: the circle -/

section SigmaCircle

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame) {l : P → P → ℝ} (m : IsLen G l) (hS : ¬ G.SPar)
include ax h9 m hS

omit h9 hS in
/-- Any length is the length of a frame, up to a factor. -/
theorem len_frame : ∃ (F : G.Frame) (k : ℝ), 0 < k ∧ ∀ X Y : P, l X Y = k * F.len ax X Y := by
  obtain ⟨Φ⟩ := aframe_exists ax
  let F : G.Frame := ⟨Φ.Ap, Φ.O, Φ.A0, bs ax Φ.bA, Φ.hAp, (ncne ax Φ.nE).1⟩
  exact ⟨F, len_prop ax F m⟩

/-- a = sin α · c in any length. -/
theorem sin_len {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    l B C = Real.sin (Real.pi / 2 * ang ax Φ B A C) * l A B := by
  obtain ⟨F, k, -, e⟩ := len_frame ax m
  rw [e, e, sigma_sin ax h9 Φ F hS n p]; ring

/-- b = cos α · c in any length. -/
theorem cos_len {A B C : P} (n : ¬ G.Col A C B) (p : G.Per A C B) :
    l A C = Real.cos (Real.pi / 2 * ang ax Φ B A C) * l A B := by
  obtain ⟨F, k, -, e⟩ := len_frame ax m
  rw [e, e, sigma_cos ax h9 Φ F hS n p]; ring

/-- The chord 2r sin of half the angle, in any length. -/
theorem chord_len {A X Y : P} {r : ℝ} (n : ¬ G.Col X A Y) (eX : l A X = r) (eY : l A Y = r) :
    l X Y = 2 * r * Real.sin (Real.pi / 2 * ang ax Φ X A Y / 2) := by
  obtain ⟨F, k, hk, e⟩ := len_frame ax m
  have h : F.len ax A Y = F.len ax A X := by
    rw [e] at eX eY; exact mul_left_cancel₀ hk.ne' (eY.trans eX.symm)
  rw [e, sigma_chord ax h9 Φ F hS n rfl h, ← eX, e]; ring

omit hS in
/-- A right triangle with a given hypotenuse and angle, in Σ. -/
theorem hyp_exists {w x : ℝ} (h0 : 0 < w) (h1 : w < 1) (hx : 0 < x) :
    ∃ A B C : P, ¬ G.Col A C B ∧ G.Per A C B ∧ ang ax Φ B A C = w ∧ l A B = x := by
  obtain ⟨F, k, hk, e⟩ := len_frame ax m
  obtain ⟨A, B0, C0, n, p, ew⟩ := right_exists ax h9 Φ h0 h1
  obtain ⟨B, oB, eB⟩ := ray_len ax F (ncne ax n).2.1 (div_pos hx hk)
  have ac := acute_of_ang ax Φ h9 (A := B0) (B := A) (C := C0) (fun k => n (by cp ax k))
    (by rw [ew]; exact h1)
  obtain ⟨C, oC, cC, pC, nC⟩ := ray_foot ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 h9 (X := B0) (Y := A) (Z := C0) (Pp := B) n ac oB
  have n' : ¬ G.Col A C B := fun k => nC (c3 ax oC.1.symm (cll ax _ _) (by cp ax cC) k)
  exact ⟨A, B, C, n', pC A (cll ax _ _),
    by rw [← ang_out ax Φ (fun k => n (by cp ax k)) oB oC]; exact ew,
    by rw [e, eB]; field_simp⟩

/-! #### The area -/

variable {μ : P → P → P → ℝ} (hμ : IsArea G μ)
  (hr2 : ∀ {A C B : P}, ¬ G.Col A C B → G.Per A C B → μ A C B = l B C * l A C / 2)
include hμ hr2

/-- An isosceles triangle with legs r has the area r² sin ½ω cos ½ω. -/
theorem iso_area {O A B : P} {r : ℝ} (n : ¬ G.Col A O B) (e : l O A = r) (c : G.Cong O A O B) :
    ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ Real.pi / 2 * ang ax Φ A O B = 2 * w ∧
      μ O A B = r ^ 2 * (Real.sin w * Real.cos w) := by
  obtain ⟨M, mM⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 A B
  have hAB := (ncne ax n).2.1
  have hMA : M ≠ A := fun e => hAB (by rw [e] at mM; exact ax.h3 _ _ _ (by cg ax (mM.2)))
  have nM : ¬ G.Col O M A := fun k => n (c3 ax hMA.symm (cll ax _ _) (by cp ax k) (by cb ax mM.1))
  have pM : G.Per O M A := ⟨B, mM, c⟩
  obtain ⟨-, a1, a2⟩ := iso_of_right ax h9 Φ hμ nM mM c
  have r1 := sigma_range ax h9 Φ hS nM pM
  have pi0 := Real.pi_pos
  refine ⟨Real.pi / 2 * ang ax Φ A O M, mul_pos (half_pos pi0) r1.1, ?_, by rw [a1]; ring, ?_⟩
  · have := mul_lt_mul_of_pos_left (show ang ax Φ A O M < 1 by linarith [r1.2.1, r1.2.2]) (half_pos pi0)
    linarith
  · rw [a2, hr2 nM pM, sin_len ax h9 Φ m hS nM pM, cos_len ax h9 Φ m hS nM pM, e]; ring

omit hμ in
/-- A right triangle with the leg r at its angle ω has the area ½r² sin ω : cos ω. -/
theorem leg_area {O A B : P} {r : ℝ} (n : ¬ G.Col O A B) (p : G.Per O A B) (e : l O A = r) :
    ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ Real.pi / 2 * ang ax Φ A O B = w ∧
      μ O A B * Real.cos w = r ^ 2 / 2 * Real.sin w := by
  have r1 := sigma_range ax h9 Φ hS n p
  have pi0 := Real.pi_pos
  have c := ang_comm ax Φ (X := A) (Y := O) (Z := B) n
  refine ⟨Real.pi / 2 * ang ax Φ A O B, by rw [c]; exact mul_pos (half_pos pi0) r1.1, ?_, rfl, ?_⟩
  · have := mul_lt_mul_of_pos_left (show ang ax Φ B O A < 1 by linarith [r1.2.1, r1.2.2]) (half_pos pi0)
    rw [c]; linarith
  · have s := sin_len ax h9 Φ m hS n p
    have k := cos_len ax h9 Φ m hS n p
    rw [e] at k
    rw [c, hr2 n p, e, s]
    linear_combination -(Real.sin (Real.pi / 2 * ang ax Φ B O A) * r / 2) * k

omit ax h9 m hS hμ hr2 in
theorem sin_cos_le {w : ℝ} (h0 : 0 < w) (h1 : w < Real.pi / 2) : Real.sin w * Real.cos w ≤ w := by
  have a := sin_le_self h0.le
  have b := Real.cos_le_one w
  have c := (Real.cos_pos_of_mem_Ioo (x := w) ⟨by linarith, h1⟩).le
  have d := mul_le_mul a b c h0.le
  linarith

omit ax h9 m hS hμ hr2 in
theorem le_tan {w : ℝ} (h0 : 0 < w) (h1 : w < Real.pi / 2) : w * Real.cos w ≤ Real.sin w :=
  mul_cos_le_sin h0.le (by linarith [Real.pi_le_four])

/-- **⊙r = πr² in Σ**: πr² is the one number not less than any polygon inscribed in the circle of
radius r and not greater than any circumscribed one. -/
theorem disc_sigma {r : ℝ} (hr : 0 < r) (c : ℝ) :
    DiscArea G (ang ax Φ) μ l r c ↔ c = Real.pi * r ^ 2 := by
  have r2 : 0 < r ^ 2 := by positivity
  -- every ε is reached by regular polygons
  have reg : ∀ ε : ℝ, 0 < ε → (∃ a, InPoly G (ang ax Φ) μ l r a ∧ Real.pi * r ^ 2 - ε ≤ a) ∧
      ∃ a, OutPoly G (ang ax Φ) μ l r a ∧ a ≤ Real.pi * r ^ 2 + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi * (Real.pi * r ^ 2) / ε + 4)
    have q0 : 0 < Real.pi * (Real.pi * r ^ 2) / ε := by positivity
    have N4 : (4:ℝ) < N := by linarith
    have N0 : (0:ℝ) < N := by linarith
    obtain ⟨w, hw⟩ : ∃ w, w = Real.pi / N := ⟨_, rfl⟩
    have w0 : 0 < w := by rw [hw]; positivity
    have w1 : w ≤ 1 := by
      rw [hw, div_le_one N0]; linarith [Real.pi_le_four]
    have wN : N * w = Real.pi := by rw [hw]; field_simp
    have wε : w * (Real.pi * r ^ 2) ≤ ε := by
      have : Real.pi * (Real.pi * r ^ 2) / ε < N := by linarith
      rw [div_lt_iff₀ hε] at this
      rw [hw, div_mul_eq_mul_div, div_le_iff₀ N0]; linarith
    have w2 : w ^ 2 ≤ w := by rw [pow_two]; exact mul_le_of_le_one_right w0.le w1
    have cw := cos_ge w0.le
    have c0 : 0 < Real.cos w := by linarith
    have a0 : 0 < 2 / (N : ℝ) := by positivity
    have a1 : 2 / (N : ℝ) < 1 := by rw [div_lt_one N0]; linarith
    have aw : Real.pi / 2 * (2 / (N : ℝ)) = w := by rw [hw]; field_simp
    constructor
    · obtain ⟨A, B, C, n, p, eA, eB⟩ := hyp_exists ax h9 Φ m a0 a1 hr
      obtain ⟨Q, mQ, eQ⟩ := id p
      obtain ⟨nT, b1, b2⟩ := iso_of_right ax h9 Φ hμ n mQ eQ
      refine ⟨_, ⟨N, fun _ => A, fun _ => B, fun _ => Q, fun _ _ => ⟨nT, eB, eQ⟩, ?_, rfl⟩, ?_⟩
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, b1, eA]; field_simp; norm_num
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, b2, hr2 n p,
          sin_len ax h9 Φ m hS n p, cos_len ax h9 Φ m hS n p, eA, eB, aw]
        have k := le_tan w0 (by linarith [mul_lt_mul_of_pos_right N4 w0])
        have k2 : w * (1 - w) ≤ Real.sin w * Real.cos w := by
          have h1 := mul_le_mul_of_nonneg_right k c0.le
          have h2 : 1 - w ≤ Real.cos w * Real.cos w := by
            have := mul_le_mul_of_nonneg_left cw (show (0:ℝ) ≤ Real.cos w by linarith)
            have := Real.cos_le_one w
            have h3 := mul_le_mul_of_nonneg_right this (show 0 ≤ w ^ 2 / 2 by positivity)
            linarith
          have := mul_le_mul_of_nonneg_left h2 w0.le
          linarith
        have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ N * r ^ 2 by positivity)
        have : N * r ^ 2 * (w * (1 - w)) = Real.pi * r ^ 2 - w * (Real.pi * r ^ 2) := by
          rw [← wN]; ring
        linarith
    · obtain ⟨A, B, C, n, p, eA, eB⟩ := hyp_exists ax h9 Φ m a0 a1 (div_pos hr c0)
      have eC := cos_len ax h9 Φ m hS n p
      rw [eA, eB, aw, mul_div_cancel₀ _ c0.ne'] at eC
      have eS := sin_len ax h9 Φ m hS n p
      rw [eA, eB, aw] at eS
      refine ⟨_, ⟨2 * N, fun _ => A, fun _ => C, fun _ => B, fun _ _ => ⟨n, p, eC⟩, ?_, rfl⟩, ?_⟩
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ang_comm ax Φ (X := C) (Y := A) (Z := B) n, eA]; push_cast; field_simp; norm_num
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hr2 n p, eC, eS]
        push_cast
        have k : Real.sin w * (r / Real.cos w) ≤ r * (w * (1 + w)) := by
          rw [mul_div_assoc', div_le_iff₀ c0]
          have s := sin_le_self w0.le
          have h : 1 ≤ (1 + w) * Real.cos w := by
            have := mul_le_mul_of_nonneg_left cw (show 0 ≤ 1 + w by linarith)
            have := mul_le_mul_of_nonneg_left w1 (show 0 ≤ w ^ 2 / 2 by positivity)
            linarith
          have := mul_le_mul_of_nonneg_left h (show 0 ≤ r * w by positivity)
          have := mul_le_mul_of_nonneg_left s hr.le
          linarith
        have k3 := mul_le_mul_of_nonneg_left k (show 0 ≤ N * r by positivity)
        have : N * r * (r * (w * (1 + w))) = Real.pi * r ^ 2 + w * (Real.pi * r ^ 2) := by
          rw [← wN]; ring
        linarith
  constructor
  · rintro ⟨h1, h2⟩
    refine _root_.le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
    · obtain ⟨a, ha, ka⟩ := (reg ε hε).2
      exact (h2 a ha).trans ka
    · obtain ⟨a, ha, ka⟩ := (reg ε hε).1
      linarith [h1 a ha]
  · rintro rfl
    constructor
    · rintro a ⟨n, O, A, B, h, s, rfl⟩
      have : ∀ k ∈ Finset.range n, μ (O k) (A k) (B k) ≤
          r ^ 2 * (Real.pi / 4) * ang ax Φ (A k) (O k) (B k) := fun k hk => by
        obtain ⟨h1, h2, h3⟩ := h k hk
        obtain ⟨w, w0, w1, e1, e2⟩ := iso_area ax h9 Φ m hS hμ hr2 h1 h2 h3
        rw [e2]
        have := mul_le_mul_of_nonneg_left (sin_cos_le w0 w1) r2.le
        have e3 : w = Real.pi / 4 * ang ax Φ (A k) (O k) (B k) := by linarith
        calc _ ≤ r ^ 2 * w := this
          _ = _ := by rw [e3]; ring
      refine (Finset.sum_le_sum this).trans (_root_.le_of_eq ?_)
      rw [← Finset.mul_sum, s]; ring
    · rintro a ⟨n, O, A, B, h, s, rfl⟩
      have : ∀ k ∈ Finset.range n, r ^ 2 * (Real.pi / 4) * ang ax Φ (A k) (O k) (B k) ≤
          μ (O k) (A k) (B k) := fun k hk => by
        obtain ⟨h1, h2, h3⟩ := h k hk
        obtain ⟨w, w0, w1, e1, e2⟩ := leg_area ax h9 Φ m hS hr2 h1 h2 h3
        have c0 := Real.cos_pos_of_mem_Ioo (x := w) ⟨by linarith, w1⟩
        have := mul_le_mul_of_nonneg_left (le_tan w0 w1) (show 0 ≤ r ^ 2 / 2 by positivity)
        refine le_of_mul_le_mul_right ?_ c0
        rw [e2]
        calc _ = r ^ 2 / 2 * (w * Real.cos w) := by rw [← e1]; ring
          _ ≤ _ := this
      refine (_root_.le_of_eq ?_).trans (Finset.sum_le_sum this)
      rw [← Finset.mul_sum, s]; ring

end SigmaCircle

/-! ### The circumference -/

section Halving

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include h9

/-- **Halving a right angle n times**: if w₀ ⊥ oe and every w_{n+1} is on the ray from o to the middle
of e wₙ, then e o wₙ is 1 : 2ⁿ of a right angle. -/
theorem halving {O E : P} {W : ℕ → P} (hOE : O ≠ E) (p : G.Per E O (W 0)) (nW : ∀ n, ¬ G.Col O E (W n))
    (e : ∀ n, G.Cong O (W n) O E)
    (h : ∀ n, ∃ M, G.Midpoint M E (W n) ∧ G.Out O (W (n + 1)) M) (n : ℕ) :
    ang ax Φ E O (W n) = 1 / 2 ^ n := by
  induction n with
  | zero => rw [ang_right ax h9 Φ p hOE.symm (ncne ax (nW 0)).2.1.symm]; norm_num
  | succ n ih =>
    obtain ⟨M, mM, oM⟩ := h n
    obtain ⟨-, hOW, hEW⟩ := ncne ax (nW n)
    have hME : M ≠ E := fun k => hEW (by
      rw [k] at mM; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mM.2))
    have hMW : M ≠ W n := fun k => hEW (by rw [k] at mM; exact ax.h3 _ _ _ mM.2)
    have s := ang_split ax h9 Φ (nW n) mM.1 hME hMW
    have n1 : ¬ G.Col O E M := fun k =>
      nW n (c3 ax hME (by cp ax k) (crr ax _ _) (by cb ax mM.1))
    have n2 : ¬ G.Col O M (W n) := fun k =>
      nW n (c3 ax hMW (by cp ax k) (by cb ax mM.1) (crr ax _ _))
    have e1 := ang_out ax Φ n1 (orefl ax hOE.symm) oM
    have e2 := ang_cong ax Φ (X := E) (Y := O) (Z := M) (X' := W n) (Y' := O) (Z' := M)
      (fun k => n1 (by cp ax k)) (cong_symm ax.h1 ax.h2 (e n)) (cong_refl ax.h1 ax.h2 _ _)
      (by have := mM.2; cg ax this)
    have e3 := ang_comm ax Φ (X := M) (Y := O) (Z := W n) n2
    have h : ang ax Φ E O M * 2 = 1 / 2 ^ n := by rw [← ih]; linarith
    rw [← e1, pow_succ, ← div_div, ← h]; ring

end Halving

section CircSigma

variable (ax : G.Abs) (F : G.Frame)
include ax

/-- From the side of the 4·2ⁿ-gon to the circumference: the inscribed perimeters 4·2ⁿ · 2r sin (π : 4·2ⁿ)
grow to 2πr. -/
theorem circ_of_chord {U V : P} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, LFrame.circChord ax F U V n = 2 * r * Real.sin (Real.pi / (4 * 2 ^ n))) :
    LFrame.circ ax F U V = ENNReal.ofReal (2 * Real.pi * r) := by
  have pi0 := Real.pi_pos
  have per : ∀ n, LFrame.circPer ax F U V n =
      2 * r * (4 * 2 ^ n * Real.sin (Real.pi / (4 * 2 ^ n))) := fun n => by
    unfold LFrame.circPer; rw [h]; ring
  have low : ∀ n : ℕ, Real.pi * (1 - 4 / 2 ^ n) ≤ 4 * 2 ^ n * Real.sin (Real.pi / (4 * 2 ^ n)) ∧
      4 * 2 ^ n * Real.sin (Real.pi / (4 * 2 ^ n)) ≤ Real.pi := fun n => by
    have p1 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    obtain ⟨w, hw⟩ : ∃ w, w = Real.pi / (4 * 2 ^ n) := ⟨_, rfl⟩
    have w0 : 0 < w := by rw [hw]; positivity
    have e : 4 * 2 ^ n * w = Real.pi := by rw [hw]; field_simp
    have w2 : w * 2 ^ n ≤ 1 := by linarith [Real.pi_le_four]
    have w1 : w ≤ 1 := by
      have := mul_le_mul_of_nonneg_left p1 w0.le; linarith
    have w3 : w ≤ 4 / 2 ^ n := by rw [le_div_iff₀ (by positivity)]; linarith
    have q : (0:ℝ) ≤ 4 * 2 ^ n := by positivity
    rw [← hw]
    constructor
    · have a := mul_cos_le_sin w0.le (by linarith)
      have b := cos_ge w0.le
      have c : 1 - 4 / 2 ^ n ≤ Real.cos w := by
        have : w * w ≤ 1 * w := mul_le_mul_of_nonneg_right w1 w0.le
        linarith [pow_two w]
      have d := mul_le_mul_of_nonneg_left a q
      have f := mul_le_mul_of_nonneg_left c pi0.le
      calc _ ≤ _ := f
        _ = 4 * 2 ^ n * (w * Real.cos w) := by rw [← e]; ring
        _ ≤ _ := d
    · have := mul_le_mul_of_nonneg_left (sin_le_self w0.le) q
      linarith
  unfold LFrame.circ
  refine _root_.le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [per]
    have := mul_le_mul_of_nonneg_left (low n).2 (show 0 ≤ 2 * r by linarith)
    linarith
  · have lim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 * r * (Real.pi * (1 - 4 / 2 ^ n)))) Filter.atTop
        (nhds (ENNReal.ofReal (2 * r * (Real.pi * (1 - 4 * 0))))) := by
      refine ENNReal.tendsto_ofReal ?_
      have t : Filter.Tendsto (fun n : ℕ => (4:ℝ) / 2 ^ n) Filter.atTop (nhds (4 * 0)) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 4
        refine this.congr fun n => ?_
        rw [one_div, inv_pow]; rfl
      exact ((t.const_sub 1).const_mul _).const_mul _
    rw [show 2 * Real.pi * r = 2 * r * (Real.pi * (1 - 4 * 0)) by ring]
    refine le_of_tendsto' lim fun n => ?_
    refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup (fun n => ENNReal.ofReal (LFrame.circPer ax F U V n)) n)
    rw [per]
    exact mul_le_mul_of_nonneg_left (low n).1 (by linarith)

/-- An isosceles triangle in the circle: its base is the side of the 4·2ⁿ-gon. -/
theorem circ_iso {U V : P} (hUV : U ≠ V) (n : ℕ) : ∃ X Y, G.Out F.O X F.E ∧
    G.Out F.O Y (LFrame.angW ax F n) ∧ G.Cong F.O X U V ∧ G.Cong F.O Y U V ∧
    F.len ax X Y = LFrame.circChord ax F U V n := by
  obtain ⟨X, oX, eX⟩ := LFrame.ray_pt ax F.hOE.symm hUV
  obtain ⟨Y, oY, eY⟩ := LFrame.ray_pt ax (LFrame.angW_ne ax F n) hUV
  have g : G.CongA X F.O Y F.E F.O (LFrame.angW ax F n) :=
    conga_out ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 (conga_refl ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 F.hOE.symm (LFrame.angW_ne ax F n)) oX oY
      (orefl ax F.hOE.symm) (orefl ax (LFrame.angW_ne ax F n))
  exact ⟨X, Y, oX, oY, eX, eY, LFrame.isoBase_spec ax F g eX eY⟩

theorem angW_off (n : ℕ) : ¬ G.Col F.O F.E (LFrame.angW ax F n) := by
  obtain ⟨_, -, k⟩ := (LFrame.angW_inv ax F n).2; exact k.1

theorem angW_zero : G.Per F.E F.O (LFrame.angW ax F 0) := by
  have := (LFrame.eqPt_spec ax F F.hOE 0).1 F.E (crr ax _ _)
  rwa [LFrame.eqFoot_zero ax F] at this

/-- **○r = 2πr in a Euclidean plane** (§21, for the surface F; §32, the end, for Σ). -/
theorem circ_flat (h9 : G.A9) (hS : ¬ G.SPar) (U V : P) :
    LFrame.circ ax F U V = ENNReal.ofReal (2 * Real.pi * F.len ax U V) := by
  by_cases hUV : U = V
  · refine circ_of_chord ax F (F.len_nonneg ax U V) fun n => ?_
    unfold LFrame.circChord LFrame.isoBase
    split
    · rename_i h
      exfalso
      obtain ⟨A, B, C, g, e, -, -⟩ := Classical.choose_spec h
      rw [hUV] at e
      exact g.1 (ax.h3 _ _ _ e).symm
    · rw [hUV, F.len_self ax]; ring
  obtain ⟨Φ⟩ := aframe_exists ax
  refine circ_of_chord ax F (F.len_nonneg ax U V) fun n => ?_
  obtain ⟨X, Y, oX, oY, eX, eY, e⟩ := circ_iso ax F hUV n
  have a := halving ax h9 Φ F.hOE (angW_zero ax F) (angW_off ax F) (fun n => (LFrame.angW_inv ax F n).1)
    (fun n => by obtain ⟨M, a, -, b⟩ := LFrame.angW_mid ax F n; exact ⟨M, a, b⟩) n
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have nW := angW_off ax F n
  have nXY : ¬ G.Col X F.O Y := fun k => by
    have h := c3 ax oX.1.symm (cll ax _ _) (by cp ax k) (by cp ax cX)
    exact nW (c3 ax oY.1.symm (cll ax _ _) (by cp ax h) (by cp ax cY))
  have a1 := ang_out ax Φ (X := F.E) (Y := F.O) (Z := LFrame.angW ax F n) nW oX oY
  rw [← e, sigma_chord ax h9 Φ F hS nXY (F.len_cong ax eX) (F.len_cong ax eY), ← a1, a]
  congr 2
  field_simp
  norm_num

/-- **○r = 2πr in Σ**, for circles in space (§32, the end). -/
theorem circ_sigma (hup : G.Upper3) (hn : G.Normal3) (hS : ¬ G.SPar) (U V : P) :
    LFrame.circ ax F U V = ENNReal.ofReal (2 * Real.pi * F.len ax U V) := by
  by_cases hUV : U = V
  · refine circ_of_chord ax F (F.len_nonneg ax U V) fun n => ?_
    unfold LFrame.circChord LFrame.isoBase
    split
    · rename_i h
      exfalso
      obtain ⟨A, B, C, g, e, -, -⟩ := Classical.choose_spec h
      rw [hUV] at e
      exact g.1 (ax.h3 _ _ _ e).symm
    · rw [hUV, F.len_self ax]; ring
  obtain ⟨P0, Q0, hPQ, hO, hE, hZ⟩ := plane_through ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 hn F.O F.E (LFrame.eqZ ax F)
  have nZ := LFrame.eqZ_spec ax F
  obtain ⟨axT, h9⟩ := LFrame.plane_abs ax hup hPQ
    (show ¬ (G.planeG P0 Q0).Col ⟨F.O, hO⟩ ⟨F.E, hE⟩ ⟨LFrame.eqZ ax F, hZ⟩ from nZ)
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (LFrame.S_of_plane ax hup hPQ h)
  obtain ⟨Φ⟩ := aframe_exists axT
  have hW : ∀ n, G.Cong (LFrame.angW ax F n) P0 (LFrame.angW ax F n) Q0 := fun n =>
    os_in_plane ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 F.hOE hO hE hZ (os_symm (LFrame.angW_inv ax F n).2)
  have off := angW_off ax F
  have a := halving axT h9 Φ (O := ⟨F.O, hO⟩) (E := ⟨F.E, hE⟩) (W := fun n => ⟨LFrame.angW ax F n, hW n⟩)
    (fun e => F.hOE (congrArg Subtype.val e)) (per_to_T ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (angW_zero ax F)) (fun n => off n)
    (fun n => (LFrame.angW_inv ax F n).1) (fun n => by
      obtain ⟨M, a, -, b⟩ := LFrame.angW_mid ax F n
      have hM := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.E (LFrame.angW ax F n) M by have := a.1; cb ax this)
        (ncne ax (off n)).2.2 hE (hW n)
      exact ⟨⟨M, hM⟩, a, out_T.2 b⟩)
  refine circ_of_chord ax F (F.len_nonneg ax U V) fun n => ?_
  obtain ⟨X, Y, oX, oY, eX, eY, e⟩ := circ_iso ax F hUV n
  have cX := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oX
  have cY := col_of_out ax.h3 ax.h4 ax.h6 ax.h7 oY
  have hX := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.O F.E X by cp ax cX) F.hOE hO hE
  have hY := plane_col ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 (show G.Col F.O (LFrame.angW ax F n) Y by cp ax cY)
    (LFrame.angW_ne ax F n).symm hO (hW n)
  have nXY : ¬ (G.planeG P0 Q0).Col ⟨X, hX⟩ ⟨F.O, hO⟩ ⟨Y, hY⟩ := fun k => by
    have k' : G.Col X F.O Y := k
    have h := c3 ax oX.1.symm (cll ax _ _) (by cp ax k') (by cp ax cX)
    exact off n (c3 ax oY.1.symm (cll ax _ _) (by cp ax h) (by cp ax cY))
  have a1 := ang_out axT Φ (X := ⟨F.E, hE⟩) (Y := ⟨F.O, hO⟩) (Z := ⟨LFrame.angW ax F n, hW n⟩)
    (X' := ⟨X, hX⟩) (Z' := ⟨Y, hY⟩) (off n) (out_T.2 oX) (out_T.2 oY)
  have c := chord_len axT h9 Φ (LFrame.plane_isLen ax F) hT nXY (F.len_cong ax eX) (F.len_cong ax eY)
  rw [← a1] at c
  have an := a n
  change ang axT Φ ⟨F.E, hE⟩ ⟨F.O, hO⟩ ⟨LFrame.angW ax F n, hW n⟩ = _ at an
  rw [an] at c
  rw [← e]
  refine c.trans ?_
  congr 2
  field_simp
  norm_num

end CircSigma

/-! ### The law of sines, absolutely -/

section SineLaw

variable (ax : G.Abs) (h9 : G.A9) (Φ : G.AFrame)
include ax h9

/-- From right triangles to all: if f(bc) = sin bac · f(ab) for every triangle right at c, then the
f of the sides are as the sines of the opposite angles. -/
theorem sine_law {f : P → P → ℝ} (sy : ∀ X Y, f X Y = f Y X)
    (rt : ∀ {A B C : P}, ¬ G.Col A C B → G.Per A C B →
      f B C = Real.sin (Real.pi / 2 * ang ax Φ B A C) * f A B) {A B C : P} (n : ¬ G.Col A B C) :
    f B C * Real.sin (Real.pi / 2 * ang ax Φ A B C) =
      f C A * Real.sin (Real.pi / 2 * ang ax Φ B A C) := by
  -- the height from c, seen from either end
  have key : ∀ {A B H : P}, ¬ G.Col A B C → G.Col A B H → (∀ W, G.Col A B W → G.Per W H C) →
      f C H = Real.sin (Real.pi / 2 * ang ax Φ B A C) * f C A := by
    intro A B H n cH p
    have hAB := (ncne ax n).1
    have hCH : C ≠ H := fun e => n (by rw [e]; exact cH)
    by_cases hHA : H = A
    · subst hHA
      have a : ang ax Φ B H C = 1 := ang_right ax h9 Φ (p B (crr ax _ _)) hAB.symm hCH
      rw [a, mul_one, Real.sin_pi_div_two, one_mul]
    have nH : ¬ G.Col A H C := fun k => n (c3 ax (Ne.symm hHA) (cll ax _ _) (by cp ax cH) k)
    have r := rt nH (p A (cll ax _ _))
    have cm := ang_comm ax Φ (X := C) (Y := A) (Z := H) (fun k => nH (by cp ax k))
    rw [r, cm, sy A C]
    refine congrArg (· * f C A) ?_
    by_cases b : G.Bet H A B
    · -- the foot is behind a: supplementary angles
      have s := Φ.ameas_supp ax h9 (A := H) (B := A) (C := C) (D := B) nH b hAB.symm
      have c := ang_comm ax Φ (X := C) (Y := A) (Z := B) (fun k => n (by cp ax k))
      have e : ang ax Φ B A C = 2 - ang ax Φ H A C := by
        simp only [ang] at c ⊢; linarith
      rw [e, show Real.pi / 2 * (2 - ang ax Φ H A C) = Real.pi - Real.pi / 2 * ang ax Φ H A C by ring,
        Real.sin_pi_sub]
    · have o : G.Out A H B := by
        rcases cH with k | k | k
        · exact ⟨hHA, hAB.symm, Or.inr k⟩
        · exact ⟨hHA, hAB.symm, Or.inl (bs ax k)⟩
        · exact absurd k b
      rw [ang_out ax Φ (X := B) (Y := A) (Z := C) (X' := H) (Z' := C) (fun k => n (by cp ax k)) o
        (orefl ax (ncne ax n).2.1.symm)]
  obtain ⟨H, cH, p⟩ := foot_ex ax C A B
  have k1 := key n cH p
  have k2 := key (A := B) (B := A) (H := H) (fun k => n (by cp ax k)) (by cp ax cH)
    (fun W hW => p W (by cp ax hW))
  rw [k1, sy C B] at k2
  linarith

end SineLaw

namespace LFrame

variable (ax : G.Abs) (hup : G.Upper3) (hn : G.Normal3)
include ax hup hn

/-- In S, and for a frame of any unit, there is an i > 0 with the trigonometry of §31 in every plane. -/
theorem trig_any (F : G.Frame) (L : G.LFrame) (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧ ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) {u v w : {X : P // G.Cong X P0 X Q0}}
      (_ : ¬ (G.planeG P0 Q0).Col u v w) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      Trig (G.planeG P0 Q0) (ang axT Φ) (fun X Y => F.len ax X.1 Y.1 / i) ∧ (G.planeG P0 Q0).SPar := by
  obtain ⟨j, hj, -, h31⟩ := L.bolyai_31_S ax hup hn hS
  obtain ⟨k, hk, e⟩ := len_prop ax (L.amFrame ax) (d := F.len ax)
    ⟨fun b => F.len_add ax b, fun e => F.len_cong ax e, fun h => F.len_pos ax h, F.len_self ax⟩
  refine ⟨k * j, mul_pos hk hj, fun {P0 Q0} hPQ {_ _ _} n axT h9 Φ =>
    ⟨?_, plane_S ax hup hn hS hPQ n⟩⟩
  have t := L.plane_trig ax hup hn axT h9 Φ hj h31
  have E : (fun X Y : {X : P // G.Cong X P0 X Q0} => F.len ax X.1 Y.1 / (k * j)) =
      fun X Y => (L.amFrame ax).len ax X.1 Y.1 / j := by
    funext X Y; rw [e]; field_simp
  rw [E]; exact t

/-- **Bolyai, Appendix §25, in absolute space**: "In quovis rectilineo Δlo sunt peripheriae radiorum
lateribus aequalium, uti sinus ∠lorum oppositorum."  In every triangle abc of every plane, whether Σ
or S holds, ○bc : ○ca = sin a : sin b.  Here ○ is the circumference, the limit of the inscribed
regular polygons, sin the sine, and the angles are measured (a right angle being ½π).  The three
circumferences and the three sines are positive. -/
theorem bolyai_25_abs (F : G.Frame) {P0 Q0 : P} (hPQ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs)
    (h9 : (G.planeG P0 Q0).A9) (Φ : (G.planeG P0 Q0).AFrame) {A B C : {X : P // G.Cong X P0 X Q0}}
    (n : ¬ (G.planeG P0 Q0).Col A B C) :
    0 < girth ax F B.1 C.1 ∧ 0 < girth ax F C.1 A.1 ∧
      0 < Real.sin (Real.pi / 2 * ang axT Φ B A C) ∧ 0 < Real.sin (Real.pi / 2 * ang axT Φ A B C) ∧
      girth ax F B.1 C.1 / girth ax F C.1 A.1 =
        Real.sin (Real.pi / 2 * ang axT Φ B A C) / Real.sin (Real.pi / 2 * ang axT Φ A B C) := by
  have pi0 := Real.pi_pos
  -- the circumference is a multiple of an f with the rule for right triangles
  obtain ⟨g, g0, f, f0, sy, rt, e⟩ : ∃ g : ℝ, 0 < g ∧
      ∃ f : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ,
      (∀ {X Y}, X ≠ Y → 0 < f X Y) ∧ (∀ X Y, f X Y = f Y X) ∧
      (∀ {A B C}, ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B →
        f B C = Real.sin (Real.pi / 2 * ang axT Φ B A C) * f A B) ∧
      ∀ X Y, girth ax F X.1 Y.1 = g * f X Y := by
    by_cases hS : G.SPar
    · obtain ⟨L⟩ := lframe_exists ax hup hn hPQ n
      obtain ⟨i, hi, T⟩ := trig_any ax hup hn F L hS
      obtain ⟨t, hT⟩ := T hPQ n axT h9 Φ
      refine ⟨2 * Real.pi * i, by positivity, fun X Y => Real.sinh (F.len ax X.1 Y.1 / i),
        fun h => sinh_pos_of_pos (t.pos h), fun X Y => by simp only [F.len_comm ax X.1 Y.1],
        fun n p => trig_sin axT h9 Φ t hT n p, fun X Y => ?_⟩
      unfold girth
      rw [circ_value ax hup hn F hi (fun {_ _} hPQ {_ _ _} n => by
        obtain ⟨axT, h9⟩ := plane_abs ax hup hPQ n
        obtain ⟨Φ⟩ := aframe_exists axT
        exact ⟨axT, h9, Φ, T hPQ n axT h9 Φ⟩)]
      refine ENNReal.toReal_ofReal ?_
      have := sinh_nn (div_nonneg (F.len_nonneg ax X.1 Y.1) hi.le)
      positivity
    · have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (S_of_plane ax hup hPQ h)
      refine ⟨2 * Real.pi, by positivity, fun X Y => F.len ax X.1 Y.1,
        fun h => (plane_isLen ax F).pos h, fun X Y => F.len_comm ax _ _,
        fun n p => sin_len axT h9 Φ (plane_isLen ax F) hT n p, fun X Y => ?_⟩
      unfold girth
      rw [circ_sigma ax F hup hn hS]
      exact ENNReal.toReal_ofReal (by have := F.len_nonneg ax X.1 Y.1; positivity)
  obtain ⟨hAB, hAC, hBC⟩ := ncne axT n
  have sp : ∀ {X Y Z : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col Y X Z →
      0 < Real.sin (Real.pi / 2 * ang axT Φ X Y Z) := fun {X Y Z} k => by
    have a := Φ.ameas_pos axT h9 k
    have b := Φ.ameas_lt_two axT h9 k
    refine Real.sin_pos_of_mem_Ioo ⟨mul_pos (half_pos pi0) a, ?_⟩
    have := mul_lt_mul_of_pos_left b (half_pos pi0)
    linarith
  have s1 := sp (X := B) (Y := A) (Z := C) n
  have s2 := sp (X := A) (Y := B) (Z := C) (fun k => n (by cp axT k))
  have k := sine_law axT h9 Φ sy rt n
  have a0 := f0 hBC
  have b0 := f0 hAC.symm
  rw [e, e]
  refine ⟨mul_pos g0 a0, mul_pos g0 b0, s1, s2, ?_⟩
  rw [mul_div_mul_left _ _ g0.ne', div_eq_div_iff b0.ne' s2.ne']
  linarith

/-- **The equations of Σ** (§32, the end): "valor notus pro Σ prodit ○x = 2πx; … 1 : sin α = c : a; …
α + β = R; … c² = a² + b². Aequationes notae fundamentales trigonometriae planae in Σ. … ⊙x = πx²."
They hold in every plane of a space that is not an S, for every unit of length. -/
theorem bolyai_32_sigma (hS : ¬ G.SPar) (F : G.Frame) :
    (∀ X Y : P, girth ax F X Y = 2 * Real.pi * F.len ax X Y) ∧
    ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
      (Φ : (G.planeG P0 Q0).AFrame),
      (∀ {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B →
        (G.planeG P0 Q0).Per A C B →
        Real.sin (Real.pi / 2 * ang axT Φ B A C) = F.len ax B.1 C.1 / F.len ax A.1 B.1 ∧
        ang axT Φ B A C + ang axT Φ A B C = 1 ∧
        F.len ax A.1 B.1 ^ 2 = F.len ax B.1 C.1 ^ 2 + F.len ax A.1 C.1 ^ 2) ∧
      ∃ μ, IsArea (G.planeG P0 Q0) μ ∧ (∀ {A C B : {X : P // G.Cong X P0 X Q0}},
        ¬ (G.planeG P0 Q0).Col A C B → (G.planeG P0 Q0).Per A C B →
        μ A C B = F.len ax B.1 C.1 * F.len ax A.1 C.1 / 2) ∧
        ∀ {r : ℝ}, 0 < r → ∀ c : ℝ, DiscArea (G.planeG P0 Q0) (ang axT Φ) μ
          (fun X Y => F.len ax X.1 Y.1) r c ↔ c = Real.pi * r ^ 2 := by
  refine ⟨fun X Y => ?_, fun {P0 Q0} hPQ axT h9 Φ => ?_⟩
  · unfold girth
    rw [circ_sigma ax F hup hn hS]
    exact ENNReal.toReal_ofReal (by have := F.len_nonneg ax X Y; have := Real.pi_pos; positivity)
  have hT : ¬ (G.planeG P0 Q0).SPar := fun h => hS (S_of_plane ax hup hPQ h)
  have m := plane_isLen ax F (P0 := P0) (Q0 := Q0)
  refine ⟨fun {A B C} n p => ?_, ?_⟩
  · have s : F.len ax B.1 C.1 = _ := sin_len axT h9 Φ m hT n p
    have k : F.len ax A.1 C.1 = _ := cos_len axT h9 Φ m hT n p
    have c0 : 0 < F.len ax A.1 B.1 := m.pos (ncne axT n).2.1
    refine ⟨by rw [s]; field_simp, (sigma_range axT h9 Φ hT n p).2.2, ?_⟩
    rw [s, k]
    linear_combination -(F.len ax A.1 B.1) ^ 2 *
      Real.sin_sq_add_cos_sq (Real.pi / 2 * ang axT Φ B A C)
  · obtain ⟨μ, hμ, h⟩ := sigma_area axT h9 hT m
    exact ⟨μ, hμ, h, fun hr c => disc_sigma axT h9 Φ m hT hμ h hr c⟩

/-- **Bolyai, Appendix §21, the end: circles on F**, in absolute space: "et peripheria circuli, cujus
radius Lformis = r in F, est = 2πr, et pariter ⊙r (in F) = πr²".  Lengths are taken along the L-lines
of F (`Frame.len` of the geometry of F, with any unit); the circumference is the limit of the
inscribed regular polygons and the area is the number between inscribed and circumscribed ones. -/
theorem bolyai_21_circle {A M : P} (hAM : A ≠ M) :
    ∃ (hF : (geomF G A M).Abs) (_ : (geomF G A M).A9) (_ : ¬ (geomF G A M).SPar),
      ∀ (f : (geomF G A M).Frame),
        (∀ x y, girth hF f x y = 2 * Real.pi * f.len hF x y) ∧
        ∀ Φ : (geomF G A M).AFrame, ∃ μ, IsArea (geomF G A M) μ ∧
          (∀ {a c b}, ¬ (geomF G A M).Col a c b → (geomF G A M).Per a c b →
            μ a c b = f.len hF b c * f.len hF a c / 2) ∧
          ∀ {r : ℝ}, 0 < r → ∀ c : ℝ,
            DiscArea (geomF G A M) (ang hF Φ) μ (f.len hF) r c ↔ c = Real.pi * r ^ 2 := by
  obtain ⟨g, -⟩ := bolyai_21_F ax hup hn hAM
  have hF : (geomF G A M).Abs := ⟨g.a1, g.a2, g.a3, g.a4, g.a5, g.a6, g.a7, g.a8, g.a11⟩
  have Fσ : ¬ (geomF G A M).SPar := fun h => by
    obtain ⟨x, y, z, n, no⟩ := no_circle_S hF g.a9 h
    exact no (F_circle ax hup hn hAM n)
  refine ⟨hF, g.a9, Fσ, fun f => ⟨fun x y => ?_, fun Φ => ?_⟩⟩
  · unfold girth
    rw [circ_flat hF f g.a9 Fσ]
    exact ENNReal.toReal_ofReal (by have := f.len_nonneg hF x y; have := Real.pi_pos; positivity)
  · have m : IsLen (geomF G A M) (f.len hF) := ⟨fun b => f.len_add hF b, fun e => f.len_cong hF e,
      fun h => f.len_pos hF h, f.len_self hF⟩
    obtain ⟨μ, hμ, h⟩ := sigma_area hF g.a9 Fσ m
    exact ⟨μ, hμ, h, fun hr c => disc_sigma hF g.a9 Φ m Fσ hμ h hr c⟩

/-- **Bolyai, Appendix §32, II: the equation of L**, and what follows from §31 for the sides.  In S let
i be the length of §30.
1. Let am be the axis of an L-line through a, b a point of L with the axis bn, c the foot of b on am,
   x = ac, y = cb, X = e^{x/i}, Y = e^{y/i} and u = cbn.  Then X = 1 : sin u, Y = cot ½u (written as
   products), so Y = X + √(X² − 1), "seu e^(y/i) = e^(x/i) + √(e^(2x/i) − 1) aequatio quaesita";
   and the arc is ab = z = i(X² − 1)^½ = i cot u.
2. The equation determines L: a point b off am, with the foot c on the ray am, for which it holds is
   on the L-line of am through a.
3. For a triangle right at c, (e^{c/i} − e^{−c/i})² =
   ¼(e^{a/i} + e^{−a/i})²(e^{b/i} − e^{−b/i})² + (e^{a/i} − e^{−a/i})², and
   cot α · cot β = ½(e^{c/i} + e^{−c/i}) (§31, "aequatio pro α, β, c"; written as a product). -/
theorem bolyai_32_line (L : G.LFrame) (hS : G.SPar) :
    ∃ i : ℝ, 0 < i ∧
      (∀ (Lg : G.LFrame) {C : P} (bC : G.Bet Lg.A C Lg.M) (_ : C ≠ Lg.A) (hCM : C ≠ Lg.M),
        Lg.bigX ax hup hn C bC hCM = Real.exp ((L.amFrame ax).len ax Lg.A C / i)) ∧
      ∀ {P0 Q0 : P} (_ : P0 ≠ Q0) (axT : (G.planeG P0 Q0).Abs) (_ : (G.planeG P0 Q0).A9)
        (Φ : (G.planeG P0 Q0).AFrame) {l : {X : P // G.Cong X P0 X Q0} → {X : P // G.Cong X P0 X Q0} → ℝ}
        (_ : l = fun X Y => (L.amFrame ax).len ax X.1 Y.1),
        (∀ {A M B N C : {X : P // G.Cong X P0 X Q0}}, (G.planeG P0 Q0).Corr B N A M →
          IsFoot (G.planeG P0 Q0) A M C B → ∀ {X Y u : ℝ}, X = Real.exp (l A C / i) →
          Y = Real.exp (l C B / i) → u = Real.pi / 2 * ang axT Φ N B C →
          X * Real.sin u = 1 ∧ Y * Real.sin (u / 2) = Real.cos (u / 2) ∧ Y = X + √(X ^ 2 - 1) ∧
          L.arcLen ax hup hn A.1 B.1 = i * √(X ^ 2 - 1) ∧
          L.arcLen ax hup hn A.1 B.1 * Real.sin u = i * Real.cos u) ∧
        (∀ {A M B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A M B →
          IsFoot (G.planeG P0 Q0) A M C B → (G.planeG P0 Q0).OnRay A M C →
          Real.exp (l C B / i) = Real.exp (l A C / i) + √(Real.exp (l A C / i) ^ 2 - 1) →
          ∃ N, (G.planeG P0 Q0).Corr B N A M) ∧
        ∀ {A B C : {X : P // G.Cong X P0 X Q0}}, ¬ (G.planeG P0 Q0).Col A C B →
          (G.planeG P0 Q0).Per A C B → ∀ {a b c α β : ℝ}, a = l B C → b = l A C → c = l A B →
          α = Real.pi / 2 * ang axT Φ B A C → β = Real.pi / 2 * ang axT Φ A B C →
          (Real.exp (c / i) - Real.exp (-(c / i))) ^ 2 =
            1 / 4 * (Real.exp (a / i) + Real.exp (-(a / i))) ^ 2 *
              (Real.exp (b / i) - Real.exp (-(b / i))) ^ 2 +
            (Real.exp (a / i) - Real.exp (-(a / i))) ^ 2 ∧
          Real.cos α * Real.cos β =
            1 / 2 * (Real.exp (c / i) + Real.exp (-(c / i))) * (Real.sin α * Real.sin β) := by
  obtain ⟨i, hi, hX, hR, -⟩ := L.bolyai_30_S ax hup hn hS
  obtain ⟨j, hj, hY, h31⟩ := L.bolyai_31_S ax hup hn hS
  -- both theorems speak of the same i
  have hij : i = j := by
    obtain ⟨C, mC⟩ := midpoint_exists ax.h1 ax.h2 ax.h3 ax.h4 ax.h5 ax.h6 ax.h7 ax.h8 L.A L.M
    have h1 : C ≠ L.A := fun e => L.hAM (by
      rw [e] at mC; exact ax.h3 _ _ _ (cong_symm ax.h1 ax.h2 mC.2))
    have h2 : C ≠ L.M := fun e => L.hAM (by rw [e] at mC; exact ax.h3 _ _ _ mC.2)
    have e := Real.exp_injective ((hX L mC.1 h1 h2).symm.trans (hY L mC.1 h1 h2))
    have p := (L.amFrame ax).len_pos ax (Ne.symm h1)
    rw [div_eq_div_iff hi.ne' hj.ne'] at e
    exact (mul_left_cancel₀ p.ne' e).symm
  rw [← hij] at h31
  refine ⟨i, hi, hX, fun {P0 Q0} hPQ axT h9 Φ {l} hl => ?_⟩
  subst hl
  have hT := plane_S ax hup hn hS hPQ Φ.nE
  have t := L.plane_trig ax hup hn axT h9 Φ hi h31
  have al := L.arcLaw ax hup hn hS hX hR hPQ axT h9 Φ t
  have sq : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 := fun x => by
    rw [pow_two, ← Real.exp_add]; ring_nf
  refine ⟨fun {A M B N C} c f {X Y u} hx hy hu => ?_, fun n f r e => ?_,
    fun {A B C} n p {a b c α β} ha hb hc hα hβ => ?_⟩
  · obtain ⟨-, e1, e2, e3, e4, e5⟩ := line_eq axT h9 Φ hi t hT al c f
    rw [sq] at e1 e2
    rw [hx, hy, hu]
    exact ⟨e3, e4, e1, e2, e5⟩
  · exact line_eq_conv axT h9 Φ hi t hT n f r (by rw [sq]; exact e)
  · replace ha : a = (L.amFrame ax).len ax B.1 C.1 := ha
    replace hb : b = (L.amFrame ax).len ax A.1 C.1 := hb
    replace hc : c = (L.amFrame ax).len ax A.1 B.1 := hc
    have py := t.pyth n p
    have s1 := trig_sin axT h9 Φ t hT n p
    have c1 := trig_cos axT h9 Φ t hT n p
    have n' : ¬ (G.planeG P0 Q0).Col B C A := fun k => n (by cp axT k)
    have p' := per_symm axT.h1 axT.h2 axT.h3 axT.h4 axT.h5 axT.h6 axT.h7 p
    have s2 := trig_sin axT h9 Φ t hT n' p'
    have c2 := trig_cos axT h9 Φ t hT n' p'
    have c0 := trig_sinh_pos axT Φ t (ncne axT n).2.1
    rw [(L.amFrame ax).len_comm ax B.1 A.1] at s2 c2
    rw [← ha, ← hb, ← hc] at py
    rw [← ha, ← hc, ← hα] at s1
    rw [← ha, ← hb, ← hc, ← hα] at c1
    rw [← hb, ← hc, ← hβ] at s2
    rw [← ha, ← hb, ← hc, ← hβ] at c2
    rw [← hc] at c0
    have S : ∀ x : ℝ, Real.exp x - Real.exp (-x) = 2 * Real.sinh x := fun x => by
      rw [Real.sinh_eq]; ring
    have K : ∀ x : ℝ, Real.exp x + Real.exp (-x) = 2 * Real.cosh x := fun x => by
      rw [Real.cosh_eq]; ring
    simp only [S, K]
    constructor
    · have q1 := Real.cosh_sq (c / i)
      have q2 := Real.cosh_sq (a / i)
      have q3 := Real.cosh_sq (b / i)
      rw [py] at q1
      linear_combination -4 * q1 + 4 * q2 + 4 * Real.cosh (a / i) ^ 2 * q3
    · refine mul_right_cancel₀ (mul_pos c0 c0).ne' ?_
      calc _ = (Real.cos α * Real.sinh (c / i)) * (Real.cos β * Real.sinh (c / i)) := by ring
        _ = Real.cosh (c / i) * (Real.sinh (a / i) * Real.sinh (b / i)) := by rw [c1, c2, py]; ring
        _ = _ := by rw [s1, s2]; ring

end LFrame

end Tarski
end Bolyai.Absolute
