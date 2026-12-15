module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEq
import Proofs.MatrixLinear.PlacedTensorLiouvilleLogCardLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem prod_eq_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : IsAbsMatrixLePred g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log N +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') :=
  CoreArithmeticNs2276.prod_eq_lem_2 d hS hS' hN hg h₁ h₂ h₃
theorem det_eq_lem_342 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ :
    Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixDef_868 S t₁ + d.matrixDef_868 S' t₂ - coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  CoreArithmeticNs2276.det_eq_lem_342 d hS hS' t₃ h₁ h₂
theorem matrix_eq_lem_1224 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t (x • t')) +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t t') +
        d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  CoreArithmeticNs2276.matrix_eq_lem_1224 d hS hS' t t' hx
theorem matrix_card_le_lem_20 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.ConvexMeasureNs104 X) :
    d.matrixDef_868 X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ coreArithmeticDef_2634 (Fintype.card ι +
      Fintype.card ι') :=
  CoreArithmeticNs2276.matrix_card_le_lem_20 d hX
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem convex_measure_eq_zero_lem_276 (h₀ : A.ConvexMeasureNs104 S₀) : d.matrixDef_590 S₀ t ⊥ = 0 :=
  d.matrix_linear_eq_zero_of_matrix_lem_46 (CoreArithmeticNs2276.core_arithmetic_eq_lem_12726 h₀ convex_measure_eq_lem_6724) (eq_bot_iff.2 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2
    inf_le_right))
theorem matrix_log_card_le_lem_2 : d.matrixDef_590 S₀ t ⊤ = d.matrixDef_868 S₀ t := by
  simp [matrixDef_590]
theorem log_card_abs_le_lem_12 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.ConvexMeasureNs104 U) {q :
    ℚ} (hq : 0 < q)
    (hn : IsAbsMatrixLePred t q) : |d.matrixDef_590 S₀ t U - (d.matrixDef_868 S₀ t - d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ U) (Matrix.fromCols t (q •
      1)) +
      ConvexMeasureNs826.matrixLinearDef_900 U * Real.log q)| ≤ 3 * coreArithmeticDef_2634 (2 * Fintype.card ι + 1) :=
  CoreArithmeticNs2276.log_card_abs_le_lem_12 d h₀ ht hU hq hn
theorem core_arithmetic_le_of_matrix_lem_50 (h₀ : A.ConvexMeasureNs104 S₀) (hS' : A.ConvexMeasureNs104 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : IsAbsMatrixLePred g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - q • (t * g))
      ⊥) :
    d.matrixDef_868 S' t' ≤ d.matrixDef_590 S₀ t (S'.map t') + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card ι') :=
  CoreArithmeticNs2276.core_arithmetic_le_of_matrix_lem_50 d h₀ hS' hq hg h₁ h₂
theorem log_prime_le_of_sum_lem_2 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.ConvexMeasureNs104 U)
    (hU' : A.ConvexMeasureNs104 U') :
    (d.matrixDef_590 S₀ t U + d.deg U) + (d.matrixDef_590 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ *
      A.matrixPrimeDef_8 ℓ U U' -
      4 * Fintype.card ι ≤ (d.matrixDef_590 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.matrixDef_590 S₀ t (U ⊓ U') + d.deg
        (U ⊓ U')) :=
  CoreArithmeticNs2276.log_prime_le_of_sum_lem_2 d h₀ ht hU hU'
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.convex_measure_ne_zero_lem_138 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) (R : ℕ) : A.ConvexMeasureNs104 (matrixDef_310 z R)
    :=
  matrix_linear_prop_lem_1896 fun _ => hz.2 _
theorem _root_.PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_366 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((matrixDef_310 z R).map (matrixDef_836 x R) : A.M.Sub Unit) = ⊤ :=
  CoreArithmeticNs2276.convex_measure_eq_lem_366 hz hx
theorem log_abs_le_lem_44 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R
    → 1 ≤ |x| →
    d.matrixDef_868 (matrixDef_310 z R) (matrixDef_836 x R) ≤ z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 *
      R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => CoreArithmeticNs2276.log_abs_le_lem_44 d hfin hz hx⟩
end ConvexMeasureNs62
end PlacedTensorLiouville
