import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

private theorem core_arithmetic_prop_lem_2142 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2) (matrixDef_726 : WittSubspacePointNs2 G)
    {G' : ℕ → ℕ} (hG : ∀ b, jump G b ≤ G' b) : IsCoreArithmeticEqPred762 G' := by
  have k := CoreArithmeticNs1714.core_arithmetic_eq_lem_13762
  have t := CoreArithmeticNs1714.core_arithmetic_prop_lem_962
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.core_arithmetic_le_lem_926 hi b).trans (hG b)
  have core_arithmetic_prop_lem_1676 : CoreArithmeticNs3494 G^[99 ^ 0] WittSubspaceNs958 := fun _ h' => (loc _ h').1
  have fr := h.core_arithmetic_eq_lem_22326 0 fun _ h' => t.frames k.le _ _ h' (core_arithmetic_prop_lem_1676.at h 0).2.2.1 (core_arithmetic_prop_lem_1676.at h 0).2.2.2.1 matrixDef_726
  have matrixMatrixDef_250 := h.core_arithmetic_eq_lem_22326 1 fun _ h' => t.quot _ _ h' (core_arithmetic_prop_lem_1676.at h 1).2.2.1 (fr.at h 1)
  have tm := h.core_arithmetic_eq_lem_22326 2 fun _ h' => t.sum_eq_lem_2612 _ _ h' (matrixMatrixDef_250.at h 2)
  have artin_galois_prop_of_ideal_lem_22 := h.core_arithmetic_eq_lem_22326 1 fun _ h' => t.field _ _ h' (core_arithmetic_prop_lem_1676.at h 1).1 (core_arithmetic_prop_lem_1676.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have matrix_det_le_of_prod_lem_2 := h.core_arithmetic_eq_lem_22326 2 fun _ h' => t.val_fld_930 k.sum k.count _ _ h' (core_arithmetic_prop_lem_1676.at h 2).1 (core_arithmetic_prop_lem_1676.at h 2).2.2.2.2.2.2.2.1
    (core_arithmetic_prop_lem_1676.at h 2).2.2.2.2.2.2.2.2.2 (artin_galois_prop_of_ideal_lem_22.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.core_arithmetic_eq_of_log_lem_2 k.dual k.ext _ (matrix_det_le_of_prod_lem_2 _ (up (by norm_num)))⟩

theorem core_arithmetic_eq_lem_14862 (h_step_hyp_3836 : CoreArithmeticNs1544) : IsCoreArithmeticEqPred1920 := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have matrixDef_726 : WittSubspacePointNs2 (jump^[8] A) := h_step_hyp_3836 A base _ fun _ => le_rfl
  have hG : ∀ b, jump (jump^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact core_arithmetic_prop_lem_2142 (hA.abs_le_lem_2052 8) (core_arithmetic_eq_lem_15268 hA loc 8) matrixDef_726 hG

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
