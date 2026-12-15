import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_146 : IsMatrixLinearEqPred852 := by
  intro T hV matrix_eq_zero_lem_168 L _ S γ n hB hn
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨hd, -, hgen, h_norm_le_hyp_172, h_step_hyp_22738, h_step_hyp_7254, -⟩ := T.matrix_linear_eq_lem_7804.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => h_step_hyp_7254 n 0 y (fun _ _ => rfl)
  have h_exists_hyp_128 : ∀ β ∈ S.coreArithmeticDef_324, ∃ y ∈ S.CoreArithmeticStepNs2 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have h_le_hyp_8284 : β ∈ S.convexMeasureDef_14 := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (h_step_hyp_22738 hB β h_le_hyp_8284).2 hβ
    obtain ⟨-, coeff_ne_zero_of_val_lem, -⟩ := h_norm_le_hyp_172 β h_le_hyp_8284 h2
    obtain ⟨y, hy, core_arithmetic_eq_lem_15176⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using coeff_ne_zero_of_val_lem) (by omega)
    exact ⟨y, hy, by rw [core_arithmetic_eq_lem_15176 β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have h_exists_hyp_86 : ∀ β ∈ S.convexMeasureDef_14, ∃ y ∈ S.CoreArithmeticStepNs2 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact h_exists_hyp_128 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have complex_analytic_eq_lem_858 : S.matrix_linear_eq_lem_3368 β ∈ S.coreArithmeticDef_324 :=
        Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, core_arithmetic_eq_lem_15176⟩ := h_exists_hyp_128 _ complex_analytic_eq_lem_858
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) core_arithmetic_eq_lem_15176
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14
  · exact h_exists_hyp_86 _ hγ
  by_cases hpos : 0 < S.d j
  · exact (matrix_eq_zero_lem_168 L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : genus L (S.K j) = 0 := (hB.1 j).2 h0
  have zmodDef_48 : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp zmodDef_48
  obtain ⟨h_mem_hyp_3346, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, core_arithmetic_eq_lem_15176⟩ := h_exists_hyp_86 _ h_mem_hyp_3346
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply core_arithmetic_eq_lem_15176
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.matrix_linear_iff_lem_4 hC (P.matrix_linear_le_lem_2294 0)).mpr (P.matrix_linear_le_lem_2294 1)
  have hR := (hC.val_fld_2362 L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : SchemesCurvesNs8 L (S.K i) := core_arithmetic_eq_lem_300 L (y i) + (n • (S.X i).K + n • S.matrixLinearDef_696 i) with hD
  have h_eq_hyp_7458 : ∀ R : Place L (S.K i), D R = R.nat_deg_exists_lem (y i) + (n * (S.X i).K R + n * S.matrixLinearDef_696 i R) := by
    intro R
    simp [hD, supp_eq_lem hC.val_fld_6160 hy0]
  have h_log_abs_le_hyp_18 : ∀ R : Place L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.matrix_linear_iff_lem_570 hy0).mp (hR R)
    simp at this
    rw [h_eq_hyp_7458]
    linarith
  have h_tot_deg_le_hyp_78 : D.deg_ne_lem = 0 := by
    rw [hD, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708,
      hC.val_fld_6542 L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.matrixLinearDef_696 i).deg_ne_lem := rfl
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044] at this
    rw [← mul_add, ← this, h0]
    ring
  have h_submodule_eq_hyp_14 : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum at h_tot_deg_le_hyp_78
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => h_log_abs_le_hyp_18 R).mp h_tot_deg_le_hyp_78 Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, h_eq_hyp_8004⟩ := hgen ⟨i, Q⟩
  have h_prod_ne_zero_hyp : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have h_step_hyp_30152 : Q.nat_deg_exists_lem (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.val_eq_lem_308 L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hg0]
    change Q.nat_deg_exists_lem (y i) + n * Q.nat_deg_exists_lem (S.gen ⟨i, Q⟩) = 0
    rw [h_eq_hyp_8004]
    rw [h_eq_hyp_7458] at h_submodule_eq_hyp_14
    change Q.nat_deg_exists_lem (y i) + n * ((S.X i).K Q + S.matrixLinearDef_696 i Q) = 0
    linarith
  exact (Q.core_arithmetic_iff_lem_16 hC h_prod_ne_zero_hyp ((Q.matrix_linear_iff_lem_570 h_prod_ne_zero_hyp).mpr h_step_hyp_30152.ge)).mpr h_step_hyp_30152

end Arithmetic2.Parshin.Loc
