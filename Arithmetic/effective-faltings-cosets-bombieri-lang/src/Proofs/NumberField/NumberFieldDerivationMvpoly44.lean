import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs2

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial Matrix

theorem deriv_of_complex_lem_4 {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem eval_eq_lem_43 {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem complex_deriv_lem_53 (h : AuxNs628 Ω) (a : auxDef_5114 ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, complexExpDef_7 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexDef_592 a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * matrixComplexOptionDef_12 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := sum_le_of_matrix_lem_5 h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a + 2 * a.1 i * s))
    (complex_deriv_lem_52.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => complexExpDef_7 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexDef_592 a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    deriv_of_complex_lem_30 (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (exp_sum_lem_4 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖matrixComplexDef_131 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖matrixComplexDef_131 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a + 2 * a.1 i * s) *
        complexExpDef_7 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (matrixComplexDef_131 Ω a + Pi.single i s))) := by
      rw [hf, ← eq_of_complex_lem_1045]
      simp only [aux_lem_9443 h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (norm_le_lem_200 (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, matrixComplexOptionDef_12,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem aux_lem_32638 (h : AuxNs628 Ω) (N : ℕ) (a : auxDef_5114 ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → auxDef_5114 ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * aux_sym_296 N Ω (γ s) b) (κ * aux_sym_288 N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => complexExpDef_7 (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [aux_eq_lem_15405], by simp, fun b => ?_⟩
  have d := complex_deriv_lem_53 h (a + auxDef_9866 b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (complexExpDef_7 (auxDef_850 (auxDef_9866 b) a)) using 1
  · funext s
    have e : complexDef_592 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexDef_592, Pi.single_apply]
      split_ifs <;> simp
    simp only [aux_sym_296, aux_sym_288, of_apply, matrixComplexOptionDef_12, Option.elim, one_mul, ← tsum_mul_left,
      ← eq_of_complex_lem_1045]
    refine tsum_congr fun l => congrArg complexExpDef_7 ?_
    simp only [auxDef_850, Prod.fst_add, Prod.snd_add, add_zero, aux_eq_lem_15005, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [aux_sym_288, of_apply]
    ring

theorem aux_lem_20555 : mvpolyMatrixComplexDef_36 := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, aux_sym_6518, c₀, γ₀, d⟩ := aux_lem_32638 h N a j
  have e := deriv_of_complex_lem_4 (x := fun s => c s • aux_sym_296 N Ω (γ s)) d Q
  simp only [eval_eq_lem_43 hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ aux_sym_6518 ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Height

theorem eq_of_number_field_lem_40 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem eq_of_complex_lem_295 (n : ℤ) (t : ℂ) : complexExpDef_7 (n * t) = complexExpDef_7 t ^ n := by
  rw [complexExpDef_7, complexExpDef_7, ← Complex.exp_int_mul, mul_left_comm]

theorem eq_of_matrix_complex_lem_154 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : AuxNs628 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : auxDef_246 ν N) :
    ∃ (n : ℤ) (r : auxDef_246 ν M),
      aux_sym_296 N Ω (aux_decl_185 M l) b = complexExpDef_7 (1 / M ^ 2) ^ n * aux_sym_1156 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, auxDef_9866 b = (M : ℝ)⁻¹ • aux_sym_1429 u :=
    ⟨(j : ℤ) • auxDef_12637 b, by
    rw [aux_eq_lem_14743, aux_eq_lem_14980, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := aux_eq_lem_2996 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show auxDef_12637 (0 : auxDef_246 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : aux_decl_185 M l + auxDef_9866 b = auxDef_9866 r + aux_sym_1429 q := by
    rw [aux_decl_185, hu, ← smul_add, ← aux_eq_lem_5877, hq, aux_eq_lem_5877, aux_eq_lem_14980,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← aux_eq_lem_14743]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (auxDef_12637 r).2 - q.2 ⬝ᵥ
    (auxDef_12637 r).1), r, ?_⟩
  rw [aux_eq_lem_15779 h, aux_decl_655, e, complex_eq_lem_394 h,
    ← aux_eq_lem_11303, ← eq_of_complex_lem_1045, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_295, aux_sym_1156]
  congr 2
  rw [hu, aux_eq_lem_14743 r, aux_decl_185, aux_eq_lem_8181,
    aux_eq_lem_14144, aux_eq_lem_14144, aux_eq_lem_11825,
    aux_eq_lem_11825]
  push_cast
  field_simp
  ring

theorem aux_lem_23505 : numberFieldDef_16 := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  choose n r hr using eq_of_matrix_complex_lem_154 z.aux_sym_5808 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← eq_of_complex_lem_295, eq_of_complex_lem_233 (t := 0) 1 (by
      push_cast; field_simp; ring),
      aux_eq_lem_15405])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, aux_sym_6518, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (eq_of_number_field_lem_40 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end AuxNs4304

end
