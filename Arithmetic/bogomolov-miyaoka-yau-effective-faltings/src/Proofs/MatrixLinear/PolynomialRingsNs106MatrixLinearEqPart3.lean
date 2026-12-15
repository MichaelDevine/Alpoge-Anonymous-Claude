import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_10928 : IsMatrixLinearEqPred330 := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : SchemesCurvesNs8 k F := .single o m + .single y m' with h_step_hyp_46612
  set E' : SchemesCurvesNs8 k F := .single o (m + 1) + .single y (m' + 2) with h_step_hyp_41954
  have h_step_hyp_336 : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [h_step_hyp_46612, h_step_hyp_41954, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have h_step_hyp_154 : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : matrixDef_200 k E ≤ matrixDef_200 k E' := artin_galois_le_lem_3462 hC.val_fld_2362 (Finsupp.le_def.2 fun P => by
    have := h_step_hyp_336 P; have := hif P; have := h_step_hyp_154 P; omega)
  have diff_deriv_eq_lem_12 : ∀ u ∈ matrixDef_200 k E, a u ∈ matrixDef_200 k E' := by
    intro u hu
    rw [hC.val_fld_2362] at hu ⊢
    intro P
    have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.polynomial_rings_exists_lem_18 hz).1 d a hS.1
    have h_step_hyp_12922 := h_step_hyp_336 P
    by_cases h_step_hyp_38010 : P = y
    · have hay : P.suppSumProdDef (-1) (a P.polynomial_rings_exists_lem_18) := by
        rw [h_step_hyp_38010]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos h_step_hyp_38010.symm] at h_step_hyp_12922
      have := hif P
      exact P.sum_mem_lem_1812 (by omega) hg1
    · have h_step_hyp_56252 : y ≠ P := fun h => h_step_hyp_38010 h.symm
      have ha0 : P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18) := hS.2.2 P h_step_hyp_38010
      rw [if_neg h_step_hyp_56252] at h_step_hyp_12922
      by_cases h_step_hyp_27410 : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos h_step_hyp_27410] at h_step_hyp_12922
        exact P.sum_mem_lem_1812 (by omega) this
      · have h_step_hyp_4904 : E P = 0 := by simp [h_step_hyp_46612, h_step_hyp_27410, h_step_hyp_56252]
        rw [if_neg h_step_hyp_27410, h_step_hyp_4904] at h_step_hyp_12922
        have hu0 := hu P
        rw [h_step_hyp_4904, neg_zero] at hu0
        rw [h_step_hyp_12922, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine matrix_linear_prop_of_submodule_lem_96 (p := fun s => ∃ s' ∈ box (matrixDef_200 k E') (matrixDef_200 k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (matrix_linear_mem_of_submodule_lem_96 (diff_deriv_eq_lem_12 u hu) (hmono hq)) (matrix_linear_mem_of_submodule_lem_96 (hmono hu) (diff_deriv_eq_lem_12 q hq)), ?_⟩
    rw [map_add, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
