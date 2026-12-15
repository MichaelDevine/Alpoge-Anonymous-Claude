module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.TensorLiouville.PlaquetteModelsMatrixLinearNs1124
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2112

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

def coreArithmeticDef_2904 : Fin 4 → CoreArithmeticNs2748 := ![(0, false), (1, false), (0, true), (1, true)]

def coreArithmeticDef_1762 (i : Fin 4) (b : Bool) : CoreArithmeticNs2748 := coreArithmeticDef_2904 (PlaquetteModels.fourCycleEndpoints i b)

open CoreArithmeticNs2652 in
private theorem core_arithmetic_prop_lem_1782 {g : ℕ} (s : ConvexMeasureIncNs g) (i : Fin 4) :
    CoreArithmeticNs24 (coreArithmeticDef_2112 (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false))) (coreArithmeticDef_2112 (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true))) ∨
      CoreArithmeticNs24 (coreArithmeticDef_2112 (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true))) (coreArithmeticDef_2112 (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false))) := by
  fin_cases i <;> simp [CoreArithmeticNs24, coreArithmeticDef_2112, coreArithmeticDef_1676, coreArithmeticDef_1762, coreArithmeticDef_2904, PlaquetteModels.fourCycleEndpoints] <;> omega

theorem sum_le_of_inj_lem_6 (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2)
    (hm : TensorLiouvilleTellNs κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : ConvexMeasureIncNs (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : ConvexMeasureIndexNs2 (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i false)))) (pos (π (coreArithmeticDef_1676 s (coreArithmeticDef_1762 i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (coreArithmeticDef_58 e))) (pos (hm (matrix_linear_exists_lem_612 e))) ≤ 3 := by
  refine ⟨CoreArithmeticNs2652.card_le_lem_4 κ, inferInstance, inferInstance, fun p => CoreArithmeticNs2652.norm_iff_lem p, fun e => ⟨_, CoreArithmeticNs2652.core_arithmetic_mem_lem_1252 e⟩,
    CoreArithmeticNs2652.inj_eq_lem_538.comp Subtype.val_injective, CoreArithmeticNs2652.core_arithmetic_lt_lem_640, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [CoreArithmeticNs2652.core_arithmetic_le_lem_4936 p.2 q.2]
  · obtain ⟨t, ht, h_step_hyp_7160⟩ := CoreArithmeticNs2652.log_sum_ne_zero_lem hh
      (fun w : ConvexMeasureIncNs (κ * h) × Fin 4 => CoreArithmeticNs2652.coreArithmeticDef_2112 (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 false)))
      (fun w => CoreArithmeticNs2652.coreArithmeticDef_2112 (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 true))) (fun w => core_arithmetic_prop_lem_1782 w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, CoreArithmeticNs2652.core_arithmetic_lt_lem_796 ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using h_step_hyp_7160
    · linarith [CoreArithmeticNs2652.core_arithmetic_le_lem_4748 ht e]

end CoreArithmeticNs552

end PlacedTensorLiouville
