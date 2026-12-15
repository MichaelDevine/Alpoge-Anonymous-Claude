module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2
public import Proofs.CoreArithmetic.PlaquetteModelsSum8
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.CoreArithmetic.CoreArithmeticNs586MatrixLinearNs2282Part2
import Proofs.CoreArithmetic.CoreArithmeticNs586CoreArithmetic1634Part2
import Proofs.CoreArithmetic.CoreArithmeticNs70MvpolyPolyEqPart2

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

private theorem abs_eq_lem_500 : CoreArithmeticNs586.IsAbsExistsPred126 := by
  intro J WittSubspaceNs754 Kg _ _ _ σ η matrix_eq_zero_lem_168 hη
  obtain ⟨col, hf, h⟩ := CoreArithmeticNs70.combinatorics_graph_le_lem_1572 (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kg := Kg) matrix_eq_zero_lem_168 η
  exact ⟨col, CoreArithmeticNs70.core_arithmetic_eq_lem_13576 hf (CoreArithmeticNs70.core_arithmetic_le_lem_5890 hη), h⟩

theorem core_arithmetic_prop_lem_3382 (T η : ℕ) (Q J WittSubspaceNs754 Kv : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv]
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ (2 * η)) :
    CoreArithmeticNs3216 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card WittSubspaceNs754 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card WittSubspaceNs754 + η + 1)) (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Q × Bool × BitHypercube η) (J := Fin 3 × BitHypercube η) (WittSubspaceNs754 := Fin η) (Kv := Kv)) :=
  CoreArithmeticNs586.core_arithmetic_prop_lem_2492 abs_eq_lem_500 T η Q J WittSubspaceNs754 Kv matrix_eq_zero_lem_168

theorem core_arithmetic_prop_lem_1174 (T N : ℕ) (J WittSubspaceNs754 Kv : Type) [Fintype J] [Fintype WittSubspaceNs754] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (matrix_eq_zero_lem_168 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card WittSubspaceNs754 + T) ^ 8 ≤ 2 ^ T) :
    CoreArithmeticNs3216 (100 * N * (card Kv + (card WittSubspaceNs754 + T) ^ 12)) (N * (card WittSubspaceNs754 + T) ^ 10) (100 * N * (card Kv + card WittSubspaceNs754 + T))
      (coreArithmeticDef_1132 (T := T) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := Kv))
      (prodDef_10 (Q := Fin 3) (J := Fin (16 * N)) (WittSubspaceNs754 := Fin T) (Kv := Kv)) :=
  CoreArithmeticNs586.core_arithmetic_prop_lem_1150 abs_eq_lem_500 T N J WittSubspaceNs754 Kv hT matrix_eq_zero_lem_168 h1 h2

end
end PlacedTensorLiouville.PlaquetteModels
