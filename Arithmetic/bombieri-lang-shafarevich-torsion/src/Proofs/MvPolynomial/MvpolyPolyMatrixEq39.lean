module
public import Proofs.Integration.IntegralMvpolyMatrix

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private lemma eval_eq_of_mvpoly_complex_lem_28 {σ : Type*} [Fintype σ] (w : σ → ℕ) {φ : MvPolynomial σ ℂ}
    {m : ℕ} (hφ : IsWeightedHomogeneous w φ m) (κ : ℂ) (x : σ → ℂ) :
    eval (fun i => κ ^ w i * x i) φ = κ ^ m * eval x φ := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : ∑ i, w i * d i = m := by
    rw [← hφ (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [mul_comm]
    · simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

private lemma det_eq_of_matrix_complex_lem_11 {g : ℕ} (i : Fin g) (c : ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : (single i i c * τ + 1).det = 1 + c * τ i i := by
  have h : single i i c * τ = replicateCol Unit (Pi.single i c) * replicateRow Unit (τ i) := by
    ext j k
    by_cases hj : j = i
    · subst hj
      simp [Matrix.mul_apply, Matrix.single_apply, replicateCol, replicateRow]
    · simp [Matrix.mul_apply, replicateCol, replicateRow, hj, Ne.symm hj]
  rw [h, add_comm, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_comm]

private lemma of_complex_lem_277 (a : ℂ) (ha : 0 < a.im) (L : ℕ) (hL : 0 < L) (κ : ℕ → ℂ)
    (hκ : ∀ t : ℕ, κ t ^ 2 = 1 + ((L : ℂ) * t) * a) : (Set.range κ).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image norm).bddAbove
  have hb : ∀ t : ℕ, ((L : ℝ) * t) * a.im ≤ B ^ 2 := by
    intro t
    have h1 : ‖κ t‖ ≤ B := hB ⟨κ t, ⟨t, rfl⟩, rfl⟩
    have h2 : ‖κ t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ((L : ℝ) * t) * a.im ≤ ‖κ t ^ 2‖ := by
      rw [hκ t]
      calc ((L : ℝ) * t) * a.im = (1 + ((L : ℂ) * t) * a).im := by simp
        _ ≤ |(1 + ((L : ℂ) * t) * a).im| := le_abs_self _
        _ ≤ ‖1 + ((L : ℂ) * t) * a‖ := Complex.abs_im_le_norm _
    rw [norm_pow] at h3
    linarith
  have h_step_20551 : 0 < (L : ℝ) * a.im := mul_pos (by exact_mod_cast hL) ha
  obtain ⟨t, ht⟩ := exists_nat_gt (B ^ 2 / ((L : ℝ) * a.im))
  rw [div_lt_iff₀ h_step_20551] at ht
  have := hb t
  nlinarith

private lemma eq_zero_of_complex_finset_lem_6 (S : Finset ℕ) (v : ℕ → ℂ) (K : Set ℂ) (hK : K.Infinite)
    (h : ∀ κ ∈ K, ∑ n ∈ S, κ ^ n * v n = 0) {m : ℕ} (hm : m ∈ S) : v m = 0 := by
  classical
  set P : Polynomial ℂ := ∑ n ∈ S, Polynomial.C (v n) * Polynomial.X ^ n with h_step_45036
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hK.mono fun κ hκ => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, h_step_45036, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h κ hκ]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have := congrArg (fun p => Polynomial.coeff p m) hP
  simpa [h_step_45036, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm] using this

theorem aux_lem_5632 : auxDef_2694 := by
  intro hJC g M hg hM2 aux_sym_7333 G hG m τ hτ
  classical
  obtain ⟨L, hL, hC⟩ := hJC g M hM2 aux_sym_7333
  set i0 : Fin g := ⟨0, hg⟩
  set w := auxDef_1708 g M with h_step_21501
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  set S := hfin.toFinset with h_step_38171
  have hsum : G = ∑ n ∈ S, weightedHomogeneousComponent w n G := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w G]
    exact finsum_eq_sum _ hfin
  set v : ℕ → ℂ := fun n => aeval (aux_sym_2204 M τ) (weightedHomogeneousComponent w n G)
    with h_step_46596
  have key : ∀ t : ℕ, ∃ κ : ℂ, κ ^ 2 = 1 + ((L : ℂ) * t) * τ i0 i0 ∧
      ∑ n ∈ S, κ ^ n * v n = 0 := by
    intro t
    set aux_sym_9729 : Matrix (Fin g) (Fin g) ℤ := single i0 i0 ((L : ℤ) * t) with h_step_2179
    have hsymm : aux_sym_9729.IsSymm := by simp [h_step_2179, Matrix.IsSymm, Matrix.transpose_single]
    have hdvd : ∀ i j, (L : ℤ) ∣ aux_sym_9729 i j := by
      intro i j
      simp only [h_step_2179, Matrix.single_apply]
      split_ifs <;> simp
    obtain ⟨-, h_step_16678, κ, hκ, hθ, hW⟩ := hC aux_sym_9729 hsymm hdvd τ hτ
    have aux_sym_5060 : aux_sym_9729.map (Int.cast : ℤ → ℂ) = single i0 i0 ((L : ℂ) * t) := by
      ext i j
      simp only [h_step_2179, Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    refine ⟨κ, ?_, ?_⟩
    · rw [hκ, aux_sym_5060, det_eq_of_matrix_complex_lem_11]
    · have aux_sym_1515 : aux_sym_2204 M (τ * (aux_sym_9729.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) =
          fun s => κ ^ w s * aux_sym_2204 M τ s := by
        funext s
        rcases s with c | f
        · simp [aux_sym_2204, h_step_21501, auxDef_1708, hθ]
        · simp [aux_sym_2204, h_step_21501, auxDef_1708, hW]
      have h0 := hG _ h_step_16678
      rw [aux_sym_1515, hsum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [h_step_46596, aeval_eq_eval]
      rw [eval_eq_of_mvpoly_complex_lem_28 w (weightedHomogeneousComponent_isWeightedHomogeneous n G)]
  choose κ hκ aux_sym_6647 using key
  have aux_sym_6739 : 0 < (τ i0 i0).im := by
    have := hτ.2.diag_pos (i := i0)
    simpa using this
  have hinf := of_complex_lem_277 (τ i0 i0) aux_sym_6739 L hL κ hκ
  by_cases hm : m ∈ S
  · exact eq_zero_of_complex_finset_lem_6 S v _ hinf (by rintro _ ⟨t, rfl⟩; exact aux_sym_6647 t) hm
  · have hcomp : weightedHomogeneousComponent w m G = 0 := by
      by_contra aux_sym_8036
      exact hm ((Set.Finite.mem_toFinset hfin).2 aux_sym_8036)
    simp [hcomp]

end aux_sym_5167.aux_sym_6953
