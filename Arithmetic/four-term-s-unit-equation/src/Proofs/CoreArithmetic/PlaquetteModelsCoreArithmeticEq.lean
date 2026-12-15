module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart3
import Proofs.CoreArithmetic.PlaquetteModelsArtinGaloisLt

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

theorem core_arithmetic_eq_lem_15678 {𝓛 : CoreArithmeticNs1872} {x c : ℕ} (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T) : @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : CoreArithmeticNs204 𝓛 x)
      (y : BitHypercube 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.CoreArithmeticNs966 ⊕ 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ Fin 𝓛.ArtinGaloisNs2632 → F) =>
      propIndicator (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).matrix_linear_prop_of_val_lem_8 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.sum_exists_of_abs_lem fun g k => y g (.inl k)).sum_eq_lem_20 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          propIndicator ((P.sum_exists_of_abs_lem fun g k => y g (.inl k)).IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none)) :=
  core_arithmetic_eq_lem_15670 hψ hn hb h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98

theorem core_arithmetic_prop_lem_3258 [V : Val] {𝓛 : CoreArithmeticNs1872} {x c s α : ℕ} (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x) (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T)
    (MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494) (hB : ∀ c, IsTensorLiouvilleEqPred28 s α (MatrixLinearNs2108 c)) :
    CoreArithmeticNs1730 (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.coreArithmeticDef_1170 + (𝓛.l + 2) * card 𝓛.coreArithmeticDef_2472))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) =>
      P.sum_eq_lem_32 (fun a => 𝓛.coreArithmeticDef_1086 y (a.1, .inr a.2)) (fun c z a b => MatrixLinearNs2108 c (core_arithmetic_eq_lem_224 z a b)) (𝓛.det_eq_lem_278 0 y) (𝓛.det_eq_lem_278 1 y) := by
  have matrix_linear_prop_of_val_lem_8 : CoreArithmeticNs1194.IsCoreArithmeticIffPred78 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @CoreArithmeticNs1730.mono Val.witt_subspace_exists_lem_2 _ _ _ _ _ _ _ _ _ (core_arithmetic_eq_lem_15678 hψ hn hb h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98) le_rfl le_rfl fun P y =>
      core_arithmetic_eq_lem_7614 (and_congr_right' (CoreArithmeticNs1194.core_arithmetic_iff_lem_530 (y := fun g k => y g (.inr k))).symm)
  exact (CoreArithmeticNs1194.core_arithmetic_eq_lem_23490 matrix_linear_prop_of_val_lem_8 hn hb hB).mono (CoreArithmeticNs1194.matrix_linear_le_lem_2 h5 core_arithmetic_eq_lem_23628 h7) (CoreArithmeticNs1194.core_arithmetic_le_lem_4812 h5 h7) fun _ _ => rfl

end
end PlacedTensorLiouville.PlaquetteModels
