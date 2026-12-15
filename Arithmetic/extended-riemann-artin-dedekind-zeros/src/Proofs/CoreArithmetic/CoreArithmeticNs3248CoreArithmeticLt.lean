module

public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticNs3722
public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt
public import Proofs.CombinatoricsGraph.FrameCombinatoricsGraphCard
public import Proofs.ConvexMeasure.QuotZmodEq792
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs254CombinatoricsGraphStruct34
public import Proofs.CoreArithmetic.ConvexMeasureNs90CoreArithmeticEq
public import Proofs.CoreArithmetic.TensorRestrictsCoreArithmeticEq

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

namespace CoreArithmeticNs3722

variable (S : CoreArithmeticNs3722)

theorem core_arithmetic_lt_lem_248 (j : ℕ) : S.N j = S.P * S.IsSubmoduleIffPred60 j :=
  MatrixLinearNs116.core_arithmetic_lt_lem_248 S j

theorem core_arithmetic_eq_lem_19488 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  MatrixLinearNs116.core_arithmetic_eq_lem_19488 S j hj

theorem core_arithmetic_eq_lem_10904 : S.N 0 = S.Ω * S.cardSumZmodDef :=
  MatrixLinearNs116.core_arithmetic_eq_lem_10904 S

end CoreArithmeticNs3722

variable {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs2822

variable {S : CoreArithmeticNs3722} (L : CoreArithmeticNs2822 S D)

theorem core_arithmetic_eq_lem_3888 (j : ℕ) (a T : ℤ) : IsCombinatoricsGraphIffPred S.P j a T % S.P = T % S.P :=
  MatrixLinearNs116.core_arithmetic_eq_lem_3888 S j a T

theorem abs_lt_lem_170 (j : ℕ) (a T : ℤ) : (a + TensorLiouvilleStruct26 j * IsCombinatoricsGraphIffPred S.P j a T) / S.P = a / S.P :=
  MatrixLinearNs116.abs_lt_lem_170 S j a T

theorem abs_le_lem_2088 (j : ℕ) (a T : ℤ) : |IsCombinatoricsGraphIffPred S.P j a T| < S.P :=
  MatrixLinearNs116.abs_le_lem_2088 S j a T

theorem abs_le_lem_2142 (j : ℕ) (ω : towerBound) (c : D) : |L.T j ω c| ≤ S.Ω :=
  MatrixLinearNs116.abs_le_lem_2142 L j ω c

theorem matrix_linear_eq_of_zmod_lem_106 (j : ℕ) (hj : j ≤ S.r) :
    MatrixLinearNs1134 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.matrix_linear_eq_of_zmod_lem_106 L j hj

theorem card_ne_lem_42 (j : ℕ) (ω : towerBound) : zmodDef_106 S.P (L.X' j ω) = L.δ j ω :=
  MatrixLinearNs116.card_ne_lem_42 L j ω

theorem card_ne_lem_8 (j : ℕ) (hj : j < S.r) :
    card_abs_prod_le_lem (fun ω => abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.card_ne_lem_8 L j hj

theorem core_arithmetic_eq_lem_24506 : IsConvexMeasureEqPred184 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  MatrixLinearNs116.core_arithmetic_eq_lem_24506 L

theorem core_arithmetic_exists_lem_1200 : MatrixLinearNs1134 fun ω (j : Fin S.r) => L.H j ω :=
  CombinatoricsGraphNs254.core_arithmetic_exists_lem_1200 L

theorem core_arithmetic_exists_lem_1018 : ∃ (m : ℕ) (C : towerBound → Fin m),
    MatrixLinearNs1134 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ IsConvexMeasureEqPred184 C (fun ω => (L.V ω, L.A ω)) ∧
      IsConvexMeasureEqPred184 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  CombinatoricsGraphNs254.core_arithmetic_exists_lem_1018 L

theorem core_arithmetic_eq_lem_8260 (j : ℕ) (hj : j < S.r) :
    IsConvexMeasureEqPred184 (fun ω => (L.tensor_liouville_le_lem_2 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  ConvexMeasureNs90.core_arithmetic_eq_lem_8260 L j hj

theorem core_arithmetic_eq_lem_4686 (j : ℕ) (hj : j < S.r) :
    IsConvexMeasureEqPred184 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.tensor_liouville_le_lem_2 (j + 1) ω, L.V ω, L.A ω)) :=
  ConvexMeasureNs90.core_arithmetic_eq_lem_4686 L j hj

theorem core_arithmetic_eq_lem_14296 : MatrixLinearNs1134 fun ω => (L.tensor_liouville_le_lem_2 S.r ω, L.V ω, L.A ω) :=
  TensorRestricts.core_arithmetic_eq_lem_14296 L

end CoreArithmeticNs2822

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248
