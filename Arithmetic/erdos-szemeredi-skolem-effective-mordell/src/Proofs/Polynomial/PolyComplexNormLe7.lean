import Proofs.NumberField.NumberFieldPolyFinrank11

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem complex_norm_le_of_poly_lem_5 {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem poly_complex_le_lem_8 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (h_step_45916 : ∀ i, β i ≠ 0) (h_step_17208 : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬IsStableClass2 β Q) (hL : ¬IsOscillatingClass2 β Q) :
    1 ≤ dominantDegree_2 β Q ∧ ∃ j ∈ dominantIndices_2 β,
      β j ≠ (aux_sym_10675 β : ℂ) ∧ (Q j).natDegree = dominantDegree_2 β Q := by
  have hL' : ∀ m, 0 ≤ dominantLeadInternal β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ dominantIndices_2 β, ‖β i‖ = aux_sym_10675 β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have h_step_2086 : i0 ∈ dominantIndices_2 β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold aux_sym_10675
    rw [aux_sym_8999]
    exact (coe_nnnorm _).symm
  have hρ : 0 < aux_sym_10675 β := by
    rw [← hnorm i0 h_step_2086]
    exact norm_pos_iff.mpr (h_step_45916 i0)
  obtain ⟨aux_sym_3336, h_step_35094, hj0⟩ := Finset.exists_mem_eq_sup (dominantIndices_2 β) ⟨i0, h_step_2086⟩
    fun i => (Q i).natDegree
  change dominantDegree_2 β Q = (Q aux_sym_3336).natDegree at hj0
  have hle : ∀ i ∈ dominantIndices_2 β, (Q i).natDegree ≤ dominantDegree_2 β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ dominantDegree_2 β Q := by
    by_contra he
    have he0 : dominantDegree_2 β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have h_step_29830 : dominantPartInternal β Q x m = dominantLeadInternal β Q m := by
      unfold dominantPartInternal dominantLeadInternal
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [h_step_29830]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ dominantIndices_2 β, (Q i).natDegree = dominantDegree_2 β Q →
      β i = (aux_sym_10675 β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have h_step_50484 : β aux_sym_3336 = (aux_sym_10675 β : ℂ) := htop aux_sym_3336 h_step_35094 hj0.symm
  have aux_sym_8976 : ∀ i ∈ (dominantIndices_2 β).erase aux_sym_3336, (Q i).natDegree < dominantDegree_2 β Q := by
    intro i hi
    obtain ⟨aux_sym_8036, aux_sym_5456⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i aux_sym_5456) fun hd => aux_sym_8036 (hinj ((htop i aux_sym_5456 hd).trans h_step_50484.symm))
  obtain ⟨j, hj, h_step_49126⟩ := hconj aux_sym_3336
  have h_step_43493 : j = aux_sym_3336 := hinj (by rw [hj, h_step_50484, Complex.conj_ofReal])
  rw [h_step_43493] at h_step_49126
  obtain ⟨c, hc⟩ : ∃ c, (Q aux_sym_3336).coeff (dominantDegree_2 β Q) = c := ⟨_, rfl⟩
  have h_step_45735 : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (dominantDegree_2 β Q)) h_step_49126
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (h_step_17208 aux_sym_3336)
  have hlead : ∀ m, dominantLeadInternal β Q m = c.re * aux_sym_10675 β ^ m := by
    intro m
    unfold dominantLeadInternal
    rw [← Finset.add_sum_erase _ _ h_step_35094,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (aux_sym_8976 i hi), zero_mul],
      add_zero, h_step_50484, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have h_step_10142 : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← h_step_45735, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q aux_sym_3336).eraseLead = R := ⟨_, rfl⟩
  have h_step_51560 : R.natDegree < dominantDegree_2 β Q := by
    have := eraseLead_natDegree_le (Q aux_sym_3336)
    rw [hR] at this
    omega
  have h_step_48992 : Q aux_sym_3336 = R + C c * X ^ dominantDegree_2 β Q := by
    have := eraseLead_add_C_mul_X_pow (Q aux_sym_3336)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (dominantDegree_2 β Q), ‖R.coeff k‖) +
      ∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336,
        ∑ k ∈ Finset.range (dominantDegree_2 β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h_step_42628 : M ≤ x * c.re := (div_le_iff₀ h_step_10142).mp ((le_max_right _ _).trans hx)
  have h_step_33031 : ∀ i ∈ dominantIndices_2 β, ‖β i ^ m‖ = aux_sym_10675 β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ dominantIndices_2 β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ dominantDegree_2 β Q * aux_sym_10675 β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β aux_sym_3336 ^ m +
          ∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ h_step_35094, h_step_48992, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      h_step_50484]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β aux_sym_3336 ^ m +
      ∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (dominantDegree_2 β Q - 1) * aux_sym_10675 β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β aux_sym_3336 ^ m‖ ≤ (∑ k ∈ Finset.range (dominantDegree_2 β Q),
        ‖R.coeff k‖) * x ^ (dominantDegree_2 β Q - 1) * aux_sym_10675 β ^ m := by
      rw [norm_mul, h_step_33031 aux_sym_3336 h_step_35094]
      exact mul_le_mul_of_nonneg_right (complex_norm_le_of_poly_lem_5 h_step_51560 hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336, ∑ k ∈ Finset.range (dominantDegree_2 β Q),
          ‖(Q i).coeff k‖) * x ^ (dominantDegree_2 β Q - 1) * aux_sym_10675 β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, h_step_33031 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (complex_norm_le_of_poly_lem_5 (aux_sym_8976 i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold dominantPartInternal
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have aux_sym_8919 := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β aux_sym_3336 ^ m +
    ∑ i ∈ (dominantIndices_2 β).erase aux_sym_3336, (Q i).eval (x : ℂ) * β i ^ m))).1
  have aux_sym_5406 : x ^ dominantDegree_2 β Q = x ^ (dominantDegree_2 β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have aux_sym_8200 : 0 ≤ x ^ (dominantDegree_2 β Q - 1) * aux_sym_10675 β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr h_step_42628)
  rw [aux_sym_5406]
  nlinarith [aux_sym_8919, hw, aux_sym_8200]

theorem aux_lem_14054 (hcan : polyComplexSumDef_7) : polyComplexDef_6 := by
  intro k H a u hu r hr s β Q aux_sym_4336 hs hS hL
  exact poly_complex_le_lem_8 aux_sym_4336.1 aux_sym_4336.2.1 aux_sym_4336.2.2.1 hs
    (hcan k H a u hu r hr s β Q aux_sym_4336).2.2 hS hL

end aux_sym_5167.AuxNs191.AuxNs80
