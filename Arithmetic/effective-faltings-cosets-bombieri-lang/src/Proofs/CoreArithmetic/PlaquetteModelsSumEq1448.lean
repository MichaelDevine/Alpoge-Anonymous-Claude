module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
import Proofs.CoreArithmetic.PlaquetteModelsSumEq1612

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem sum_eq_lem_1448 {𝓛 : CoreArithmeticNs1872} {x : ℕ} (P : CoreArithmeticNs204 𝓛 x) (hψ : 𝓛.IsInjAbsLePred4) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494)
    (w : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → ArtinGaloisJoinNs (𝓛.l + 1)) :
    ∑ κ, propIndicator (P.good κ) * (P.sum_exists_of_abs_lem κ).val E w =
      P.sum_eq_lem_32 (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.abelianHeightsDef_4 (prodDef_24 E) z * propIndicator (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [CoreArithmeticNs204.sum_eq_lem_32, poly_eq_lem_2, @tensor_liouville_eq_of_sum_lem Val.witt_subspace_exists_lem_2]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← WittSubspaceNs422.core_arithmetic_prop_of_sum_prod_lem_6 (P.ok κ h) (WittSubspaceNs422.core_arithmetic_eq_lem_18000 (P.ok κ h) hψ hb) E κ, core_arithmetic_eq_zero_lem_194 h, one_mul]
    simp only [Sum.elim_inl, core_arithmetic_eq_zero_lem_194 h, one_mul]
  · simp only [Sum.elim_inl, core_arithmetic_eq_zero_lem_742 h, zero_mul, sum_const_zero]

end
end PlacedTensorLiouville.PlaquetteModels
