import Proofs.CoreArithmetic.PositivityInjNeZero

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem coeff_norm_le_of_nat_deg_lem_2 {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem nat_deg_exists_of_inj_lem_2 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (h_ne_zero_hyp_1696 : ∀ i, β i ≠ 0) (h_ne_zero_hyp_604 : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬IsStableClass β Q) (hL : ¬IsOscillatingClass β Q) :
    1 ≤ dominantDegree β Q ∧ ∃ j ∈ dominantIndices β,
      β j ≠ (dominantModulus β : ℂ) ∧ (Q j).natDegree = dominantDegree β Q := by
  have hL' : ∀ m, 0 ≤ dominantLead β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ dominantIndices β, ‖β i‖ = dominantModulus β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have h_mem_hyp_184 : i0 ∈ dominantIndices β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold dominantModulus
    rw [matrix_linear_eq_zero_lem_1390]
    exact (coe_nnnorm _).symm
  have hρ : 0 < dominantModulus β := by
    rw [← hnorm i0 h_mem_hyp_184]
    exact norm_pos_iff.mpr (h_ne_zero_hyp_1696 i0)
  obtain ⟨ideal_zmod_eventually_lem, h_step_hyp_39744, hj0⟩ := Finset.exists_mem_eq_sup (dominantIndices β) ⟨i0, h_mem_hyp_184⟩
    fun i => (Q i).natDegree
  change dominantDegree β Q = (Q ideal_zmod_eventually_lem).natDegree at hj0
  have hle : ∀ i ∈ dominantIndices β, (Q i).natDegree ≤ dominantDegree β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ dominantDegree β Q := by
    by_contra he
    have he0 : dominantDegree β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have h_exp_le_hyp_62 : dominantPart β Q x m = dominantLead β Q m := by
      unfold dominantPart dominantLead
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [h_exp_le_hyp_62]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ dominantIndices β, (Q i).natDegree = dominantDegree β Q →
      β i = (dominantModulus β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have h_step_hyp_57034 : β ideal_zmod_eventually_lem = (dominantModulus β : ℂ) := htop ideal_zmod_eventually_lem h_step_hyp_39744 hj0.symm
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, (Q i).natDegree < dominantDegree β Q := by
    intro i hi
    obtain ⟨coeff_ne_zero_of_val_lem, zmodZmodDef_138⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i zmodZmodDef_138) fun hd => coeff_ne_zero_of_val_lem (hinj ((htop i zmodZmodDef_138 hd).trans h_step_hyp_57034.symm))
  obtain ⟨j, hj, h_step_hyp_55480⟩ := hconj ideal_zmod_eventually_lem
  have h_step_hyp_49168 : j = ideal_zmod_eventually_lem := hinj (by rw [hj, h_step_hyp_57034, Complex.conj_ofReal])
  rw [h_step_hyp_49168] at h_step_hyp_55480
  obtain ⟨c, hc⟩ : ∃ c, (Q ideal_zmod_eventually_lem).coeff (dominantDegree β Q) = c := ⟨_, rfl⟩
  have h_eq_hyp_7954 : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (dominantDegree β Q)) h_step_hyp_55480
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (h_ne_zero_hyp_604 ideal_zmod_eventually_lem)
  have hlead : ∀ m, dominantLead β Q m = c.re * dominantModulus β ^ m := by
    intro m
    unfold dominantLead
    rw [← Finset.add_sum_erase _ _ h_step_hyp_39744,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (polynomial_rings_le_of_mvpoly_poly_lem_152 i hi), zero_mul],
      add_zero, h_step_hyp_57034, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have h_step_hyp_11546 : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← h_eq_hyp_7954, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q ideal_zmod_eventually_lem).eraseLead = R := ⟨_, rfl⟩
  have h_deg_hyp_20 : R.natDegree < dominantDegree β Q := by
    have := eraseLead_natDegree_le (Q ideal_zmod_eventually_lem)
    rw [hR] at this
    omega
  have h_le_hyp_13556 : Q ideal_zmod_eventually_lem = R + C c * X ^ dominantDegree β Q := by
    have := eraseLead_add_C_mul_X_pow (Q ideal_zmod_eventually_lem)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (dominantDegree β Q), ‖R.coeff k‖) +
      ∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem,
        ∑ k ∈ Finset.range (dominantDegree β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h_step_hyp_48178 : M ≤ x * c.re := (div_le_iff₀ h_step_hyp_11546).mp ((le_max_right _ _).trans hx)
  have h_le_hyp_9262 : ∀ i ∈ dominantIndices β, ‖β i ^ m‖ = dominantModulus β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ dominantDegree β Q * dominantModulus β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β ideal_zmod_eventually_lem ^ m +
          ∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ h_step_hyp_39744, h_le_hyp_13556, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      h_step_hyp_57034]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β ideal_zmod_eventually_lem ^ m +
      ∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β ideal_zmod_eventually_lem ^ m‖ ≤ (∑ k ∈ Finset.range (dominantDegree β Q),
        ‖R.coeff k‖) * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
      rw [norm_mul, h_le_hyp_9262 ideal_zmod_eventually_lem h_step_hyp_39744]
      exact mul_le_mul_of_nonneg_right (coeff_norm_le_of_nat_deg_lem_2 h_deg_hyp_20 hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, ∑ k ∈ Finset.range (dominantDegree β Q),
          ‖(Q i).coeff k‖) * x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, h_le_hyp_9262 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (coeff_norm_le_of_nat_deg_lem_2 (polynomial_rings_le_of_mvpoly_poly_lem_152 i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold dominantPart
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have core_arithmetic_eq_of_has_deriv_lem_2 := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β ideal_zmod_eventually_lem ^ m +
    ∑ i ∈ (dominantIndices β).erase ideal_zmod_eventually_lem, (Q i).eval (x : ℂ) * β i ^ m))).1
  have deriv_coeff_nat_deg_le_lem_6 : x ^ dominantDegree β Q = x ^ (dominantDegree β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ x ^ (dominantDegree β Q - 1) * dominantModulus β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr h_step_hyp_48178)
  rw [deriv_coeff_nat_deg_le_lem_6]
  nlinarith [core_arithmetic_eq_of_has_deriv_lem_2, hw, mvpoly_poly_tot_deg_le_lem_206]

theorem core_arithmetic_eq_lem_10852 (hcan : IsNatDegSumExistsPred2) : IsNatDegExistsPred4 := by
  intro k H a u hu r hr s β Q sumDef_264 hs hS hL
  exact nat_deg_exists_of_inj_lem_2 sumDef_264.1 sumDef_264.2.1 sumDef_264.2.2.1 hs
    (hcan k H a u hu r hr s β Q sumDef_264).2.2 hS hL

end Arithmetic2.Roth.Positivity
