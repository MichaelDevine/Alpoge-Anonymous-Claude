module
public import Proofs.MatrixLinear.IntegralMvpolyPoly1088
public import Proofs.WittSubspace.IntegralWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

theorem witt_subspace_prop_of_fin_place_lem_24 (hloc : WittSubspaceStruct40) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h_mem_hyp_2010 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (h_step_hyp_47216 : IsPrimeSpectrumPropPred6 (matrixLinearDef_672 a b c) (matrixLinearDef_1274 a x y) (matrixLinearDef_708 a x y) E) :
    logHeightFinrankDef_6 a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have core_arithmetic_eq_lem_23628 : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (matrixLinearDef_672 a b c)).filter (· ≠ 0) with h_step_hyp_43226
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have h_mem_hyp_3954 : ∀ j, matrixLinearDef_672 a b c j ≠ 0 → matrixLinearDef_672 a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (matrixLinearDef_672 a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : matrixLinearDef_672 a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (h_mem_hyp_3954 j hj)).le
  have h_step_hyp_58940 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have core_arithmetic_eq_lem_18972 : w 6 = 1 := by simpa [matrixLinearDef_672] using hw _ (h_mem_hyp_3954 3 (by simp [matrixLinearDef_672]))
    have mvpoly_poly_eq_lem_1066 : w c = 1 := by simpa [matrixLinearDef_672] using hw _ (h_mem_hyp_3954 2 (by simpa [matrixLinearDef_672] using hc))
    have h_eq_hyp_5196 : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [matrixLinearDef_672] using hw _ (h_mem_hyp_3954 4 (by simpa [matrixLinearDef_672] using hΔ))
    have matrix_linear_eq_lem_13958 : w a ≤ 1 := by simpa [matrixLinearDef_672] using hunit w hw 0
    have artin_galois_le_lem_2990 : w b ≤ 1 := by simpa [matrixLinearDef_672] using hunit w hw 1
    exact ⟨core_arithmetic_eq_lem_18972, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, hint w core_arithmetic_eq_lem_18972 mvpoly_poly_eq_lem_1066 matrix_linear_eq_lem_13958 artin_galois_le_lem_2990 h_eq_hyp_5196, h_eq_hyp_5196⟩
  obtain ⟨p, q, hq, hle⟩ := inf_place_fin_place_exists_lem_2 hloc S hS h_mem_hyp_2010 hx hy hdy h_step_hyp_58940
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have coeff_ne_zero_of_val_lem : ∀ i, IsWittSubspaceExistsPred226 a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [IsWittSubspaceExistsPred226, hx, hy, hdy, hx1, hy1, h2, core_arithmetic_eq_lem_23628]
  have matrix_eq_zero_lem_168 := h_step_hyp_47216 (fun v _ => matrixLinearDef_1498 (p v)) (fun w _ => matrixLinearDef_1498 (q w))
    (fun v => by rw [matrix_linear_eq_lem_5650]; exact coeff_ne_zero_of_val_lem _)
    (fun w => by rw [matrix_linear_eq_lem_5650]; exact coeff_ne_zero_of_val_lem _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, matrixLinearDef_672 a b c j ≠ 0 → w (matrixLinearDef_672 a b c j) = 1) ∧
      ∃ _ : Unit, w (matrixLinearDef_1274 a x y (matrixLinearDef_1498 (q w))) ≠ 1) := by
    rintro w ⟨core_arithmetic_eq_lem_7230, -, hs⟩
    apply hs
    rw [matrix_linear_eq_lem_324]
    refine hq w fun t ht => ?_
    obtain ⟨core_arithmetic_eq_lem_1284, matrix_linear_exists_lem_1318⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_1284
    exact core_arithmetic_eq_lem_7230 j matrix_linear_exists_lem_1318
  simp only [hfin, matrix_linear_eq_lem_5650, ite_false, sub_zero] at matrix_eq_zero_lem_168
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc logHeightFinrankDef_6 a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [Curves.infPlaceFinPlaceFinrankDef]; gcongr

end Corollaries.Integral
