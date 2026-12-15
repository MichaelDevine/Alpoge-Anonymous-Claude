import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.WittSubspace.WittSubspaceComplexNsFinitePlaceWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceComplexNsPolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceComplexNsInfPlaceExp
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open _root_.NumberField Module

private theorem prime_spectrum_fin_place_ideal_norm_ne_zero_lem {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem ideal_finrank_ne_zero_of_inf_place_exp_lem {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 c ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 a ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (c - a) ≤ AbcStatement.ht X +
          Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B + 1 ∧
      finrank ℚ F * (AbcStatement.ht X - B) ≤ logNorm c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_le_hyp_15032 : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
    linarith
  obtain ⟨a', c', hc', h_eq_hyp_2124⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, matrix_eq_zero_lem_168⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have h_sum_hyp_236 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← matrix_eq_zero_lem_168]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ h_sum_hyp_236 (by rw [h, Ideal.bot_mul])
  have h_lt_hyp_1466 : J ≠ ⊥ := fun h ↦ h_sum_hyp_236 (by rw [h, Ideal.mul_bot])
  have h_le_hyp_5224 : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h_lt_hyp_1466)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_le_hyp_4022 : 0 ≤ L := hL ▸ prime_spectrum_fin_place_ideal_norm_ne_zero_lem h_lt_hyp_1466
  have h_step_hyp_1110 : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + L / finrank ℚ F := add_nonneg h_le_hyp_15032 (div_nonneg h_le_hyp_4022 hd.le)
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [ideal_norm_ideal_log_eq_lem, matrix_eq_zero_lem_168, map_mul, Nat.cast_mul, Real.log_mul _ h_le_hyp_5224.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_eq_hyp_7622 := inf_place_log_prop_of_ideal_norm_ideal_lem F a' c' hc0
  rw [h_eq_hyp_2124, hnorm, hS] at h_eq_hyp_7622
  obtain ⟨c, h_step_hyp_17692, hc, h_step_hyp_22396⟩ := inf_place_exp_le_of_ideal_norm_lem_2 J h_lt_hyp_1466
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_step_hyp_1110,
        ← hL, Real.exp_log h_le_hyp_5224]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| matrix_eq_zero_lem_168 ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) h_step_hyp_17692
    refine ⟨a, ?_⟩
    rw [← h_eq_hyp_2124, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have h_step_hyp_4094 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 c ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + L / finrank ℚ F :=
    witt_subspace_le_of_inf_place_exp_lem_4 c hs fun w ↦ by
      rw [Real.exp_add]; exact h_step_hyp_22396 w
  have h_le_hyp_1254 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 a ≤ B + (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + L / finrank ℚ F) :=
    witt_subspace_le_of_inf_place_exp_lem_4 a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (h_step_hyp_22396 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have h_eq_hyp_8634 := inf_place_log_prop_of_ideal_norm_ideal_lem F a c hc
  rw [hac, hS] at h_eq_hyp_8634
  have h_ideal_eq_hyp_54 := prime_spectrum_fin_place_ideal_norm_ne_zero_lem (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have h_le_hyp_4490 := (finrank_le_lem_138 c hc).2
  have hdc := mul_le_mul_of_nonneg_left h_step_hyp_4094 hd.le
  rw [mul_add, h_step_hyp_1110] at hdc
  have hsub := witt_subspace_le_lem_850 c (-a)
  rw [combinatorics_graph_eq_lem_1380, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have h_eq_hyp_5348 : ℓ ≤ AbcStatement.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 c) (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 a) ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ExplicitBounds.WittSubspaceComplexNs
