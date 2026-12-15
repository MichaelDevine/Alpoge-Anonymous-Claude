module
public import Proofs.AbelianHeights.CorollariesLogNormAbs

namespace Corollaries

open WeierstrassCurve

private lemma witt_subspace_not_of_prime_lem (h_le_hyp_4022 : IsPrimeNeZeroPred18) {A B : ℤ}
    (hd : wittSubspaceDef_222 A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : WittSubspaceStruct44 A B}
    (hQ : ¬ IsAbsPropPred18 p Q) (m : ℕ) : ¬ IsAbsPropPred18 p (m • Q) := by
  have h0 : ¬ IsAbsPropPred18 p (0 : WittSubspaceStruct44 A B) := fun h => h
  have hneg : ¬ IsAbsPropPred18 p (-Q) := by
    simpa using h_le_hyp_4022 A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact h_le_hyp_4022 A B hd p hp h5 _ _ ih hneg

private lemma witt_subspace_not_lem_10 (h_le_hyp_4022 : IsPrimeNeZeroPred18)
    (val_fld_5668 : IsPadicValPrimeNeZeroPred2) (hL2 : IsPrimeNeZeroPred) {A B : ℤ} (hd : wittSubspaceDef_222 A B ≠ 0)
    (hr : IsPrimeDvdPred4 A B) {p : ℕ} (hp : p ∈ IsPadicValLePred A B) (P : WittSubspaceStruct44 A B)
    (m : ℕ) : ¬ IsAbsPropPred18 p (m • (58).factorial • P) := by
  simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, h_le_hyp_344⟩ := hp
  have h_prod_dvd_hyp_2 : (p : ℤ) ∣ wittSubspaceDef_222 A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 h_prod_dvd_hyp_2 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact witt_subspace_not_of_prime_lem h_le_hyp_4022 hd hpp h5 h12 _
  · have hmul := val_fld_5668 A B hd p hpp h5 h_prod_dvd_hyp_2 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (wittSubspaceDef_222 A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (wittSubspaceDef_222 A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact witt_subspace_not_of_prime_lem h_le_hyp_4022 hd hpp h5 hmul _

private lemma witt_subspace_le_lem_1160 (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma witt_subspace_le_lem_1250 (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma abs_le_lem_370 {N c j J LinearRecurrenceNs138 MatrixLinearNs730 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (matrix_eq_zero_lem_168 : 0 ≤ J) (hCf : MatrixLinearNs730 ≤ c) (h_sum_hyp_258 : J / 20 - LinearRecurrenceNs138 ≤ S)
    (h_le_hyp_4502 : N * (N - 1) / 2 * S ≤ MatrixLinearNs730 * (4 * N) * j * J) : J ≤ 20 * N * |LinearRecurrenceNs138| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have h_le_hyp_1950 : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left h_sum_hyp_258 ha
      _ ≤ MatrixLinearNs730 * (4 * N) * j * J := h_le_hyp_4502
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - LinearRecurrenceNs138) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - LinearRecurrenceNs138)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this h_le_hyp_1950
  have hCs : (N - 1) / 2 * LinearRecurrenceNs138 ≤ (N - 1) / 2 * |LinearRecurrenceNs138| :=
    mul_le_mul_of_nonneg_left (le_abs_self LinearRecurrenceNs138) (by linarith)
  have h_le_hyp_5826 : 0 ≤ c * j * J := mul_nonneg hcj matrix_eq_zero_lem_168
  have h3 : J / 40 ≤ (N - 1) / 2 * |LinearRecurrenceNs138| := by nlinarith
  nlinarith [abs_nonneg LinearRecurrenceNs138]

private lemma witt_subspace_eq_lem_514 : abelianHeightsDef_612 = 160 * abelianHeightsDef_668 + 2 := rfl

private lemma witt_subspace_eq_lem_1972 (K : ℕ) :
    (abelianHeightsDef_614 K : ℝ) =
      20 * ((4 ^ (abelianHeightsDef_612 - 1) : ℕ) : ℝ) * (abelianHeightsDef_782 K : ℝ) := by
  rw [abelianHeightsDef_614]
  generalize abelianHeightsDef_612 - 1 = m
  push_cast
  ring

private lemma witt_subspace_le_lem_806 {K : ℕ} (IsConvexMeasureExistsPred82 : IsWittSubspaceIffPred10)
    (h_step_hyp_23028 : IsLogPrimeInjNeZeroPred abelianHeightsDef_668) (h_le_hyp_4022 : IsPrimeNeZeroPred18) (val_fld_5668 : IsPadicValPrimeNeZeroPred2)
    (hL2 : IsPrimeNeZeroPred) (h_step_hyp_50372 : IsLogSumNeZeroPred4 (abelianHeightsDef_782 K)) {A B : ℤ}
    (hd : wittSubspaceDef_222 A B ≠ 0) (hr : IsPrimeDvdPred4 A B)
    (matrix_eq_zero_lem_168 : (abelianHeightsDef_614 K : ℝ) < logAbsDef A B) {P : WittSubspaceStruct44 A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ (58).factorial * (2 * 4 ^ abelianHeightsDef_612) := by
  have hJ' := witt_subspace_eq_lem_1972 K
  set c : ℕ := abelianHeightsDef_668 with h_step_hyp_13634
  set j : ℕ := abelianHeightsDef_612 with h_step_hyp_11068
  have hjc : j = 160 * c + 2 := witt_subspace_eq_lem_514
  set n : ℕ := 4 ^ (j - 1) with h_step_hyp_57984
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [h_step_hyp_57984, hj1, hjc]; exact witt_subspace_le_lem_1160 c
  set Q : WittSubspaceStruct44 A B := (58).factorial • P with h_step_hyp_17932
  have hQ : IsOfFinAddOrder Q := hP.nsmul
  have h_lt_hyp_842 : 0 < addOrderOf Q := hQ.addOrderOf_pos
  have h_le_hyp_6468 : addOrderOf Q ≤ 2 * 4 ^ j := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    let e := Fintype.equivFin (Fin j → Fin 4)
    have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
    have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
      have := (e b).isLt
      omega
    let matrix_linear_nonempty_lem_12 : (Fin j → Fin 4) → WittSubspaceStruct44 A B := fun b => ((e b : ℕ) + 1) • Q
    have coeff_ne_zero_of_val_lem : ∀ b, matrix_linear_nonempty_lem_12 b ≠ 0 := fun b =>
      nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
    have hinj : Function.Injective (fun b => (matrix_linear_nonempty_lem_12 b).xRep) := by
      intro b b' hxy
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
      · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
          nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
            (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
        exact e.injective (Fin.ext (by omega))
      · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
          rw [add_nsmul]
          exact eq_neg_iff_add_eq_zero.mp h
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        have := hidx b
        have := hidx b'
        omega
    have hT : ∀ p ∈ IsPadicValLePred A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B ∧
        ∀ b (i : ℕ), ¬ IsAbsPropPred18 p ((2 ^ i) • matrix_linear_nonempty_lem_12 b) := by
      intro p hp
      have hp' := hp
      simp only [IsPadicValLePred, Finset.mem_filter, Nat.mem_primeFactors] at hp'
      refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
      have he : (2 ^ i) • matrix_linear_nonempty_lem_12 b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
        simp only [matrix_linear_nonempty_lem_12, h_step_hyp_17932, smul_smul]
        rw [mul_assoc]
      rw [he]
      exact witt_subspace_not_lem_10 h_le_hyp_4022 val_fld_5668 hL2 hd hr hp P _
    have h_le_hyp_4502 := h_step_hyp_23028 A B hd j (by omega) matrix_linear_nonempty_lem_12 coeff_ne_zero_of_val_lem hinj (IsPadicValLePred A B) hT
    have witt_subspace_eq_zero_lem_174 : ∑ b, logHeightDef_4 (matrix_linear_nonempty_lem_12 b) = 0 :=
      Finset.sum_eq_zero fun b _ => (IsConvexMeasureExistsPred82 A B hd (matrix_linear_nonempty_lem_12 b)).2 hQ.nsmul
    rw [witt_subspace_eq_zero_lem_174, mul_zero, zero_add] at h_le_hyp_4502
    have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
      rw [h_step_hyp_57984]
      push_cast
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have h_eq_hyp_1048 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [h_step_hyp_57984]; push_cast; rfl
    rw [h4, h_eq_hyp_1048] at h_le_hyp_4502
    have h_le_hyp_12796 : 160 * c * j + 2 ≤ n := by
      have := witt_subspace_le_lem_1250 c
      rw [← hjc] at this
      exact le_trans this hnj
    have log_le_fld_16 : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h_le_hyp_12796
    have h_lt_hyp_1466 : 0 ≤ logAbsDef A B :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have log_height_finrank_log_le_lem_8 := abs_le_lem_370 log_le_fld_16 (Nat.cast_nonneg c) (Nat.cast_nonneg j) h_lt_hyp_1466 le_rfl
      (h_step_hyp_50372 A B hd hr) h_le_hyp_4502
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at log_height_finrank_log_le_lem_8
    linarith
  have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm, ← smul_smul, ← h_step_hyp_17932, addOrderOf_nsmul_eq_zero]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) h_lt_hyp_842) hdvd).trans
    (Nat.mul_le_mul_left _ h_le_hyp_6468)

private lemma witt_subspace_le_lem_398 (IsConvexMeasureExistsPred82 : IsWittSubspaceIffPred10)
    (h_step_hyp_44120 : IsAbsNeZeroPred38 abelianHeightsDef_22) (h_eq_hyp_3940 : IsCardNeZeroPred10) {A B : ℤ}
    (hd : wittSubspaceDef_222 A B ≠ 0) {H : ℕ} (matrix_eq_zero_lem_168 : logAbsDef A B ≤ H) {P : WittSubspaceStruct44 A B}
    (hP : IsOfFinAddOrder P) : addOrderOf P ≤ abelianHeightsDef_88 (abelianHeightsDef_22 * H) := by
  set s : Finset (WittSubspaceStruct44 A B) := (Finset.range (addOrderOf P)).image (fun k => k • P)
    with h_step_hyp_21154
  have hcard : s.card = addOrderOf P := by
    rw [h_step_hyp_21154, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' h_le_hyp_916
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hk) (by simpa using hk') h_le_hyp_916
  have h_le_hyp_3772 : ∀ Q ∈ s, Q.naiveHeight ≤ ((abelianHeightsDef_22 * H : ℕ) : ℝ) := by
    intro Q hQ
    rw [h_step_hyp_21154, Finset.mem_image] at hQ
    obtain ⟨k, -, rfl⟩ := hQ
    have h0 : logHeightDef_4 (k • P) = 0 := (IsConvexMeasureExistsPred82 A B hd (k • P)).2 hP.nsmul
    have hc := h_step_hyp_44120 A B hd (k • P)
    rw [h0, zero_sub, abs_neg] at hc
    have h_dvd_hyp_98 : (abelianHeightsDef_22 : ℝ) = 8 := by norm_num [abelianHeightsDef_22]
    rw [h_dvd_hyp_98] at hc
    rw [Nat.cast_mul, h_dvd_hyp_98]
    have := le_abs_self (k • P).naiveHeight
    nlinarith
  rw [← hcard]
  exact h_eq_hyp_3940 A B hd _ s h_le_hyp_3772

public theorem witt_subspace_le_lem_888 : IsAbelianHeightsEqPred968 := by
  intro K IsConvexMeasureExistsPred82 h_step_hyp_44120 h_step_hyp_23028 h_le_hyp_4022 val_fld_5668 hL2 h_step_hyp_50372 h_eq_hyp_3940 A B hd hr P hP
  rw [abelianHeightsDef_462]
  by_cases matrix_eq_zero_lem_168 : logAbsDef A B ≤ (abelianHeightsDef_614 K : ℝ)
  · exact (witt_subspace_le_lem_398 IsConvexMeasureExistsPred82 h_step_hyp_44120 h_eq_hyp_3940 hd matrix_eq_zero_lem_168 hP).trans (le_max_right _ _)
  · exact (witt_subspace_le_lem_806 IsConvexMeasureExistsPred82 h_step_hyp_23028 h_le_hyp_4022 val_fld_5668 hL2 h_step_hyp_50372 hd hr (not_le.mp matrix_eq_zero_lem_168) hP).trans
      (le_max_left _ _)

end Corollaries
