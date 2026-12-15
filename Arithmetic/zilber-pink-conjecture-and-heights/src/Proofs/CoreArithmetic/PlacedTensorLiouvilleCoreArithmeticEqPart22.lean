module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsProdMemPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem core_arithmetic_eq_of_sum_lem_38 {ι : Type} [Fintype ι] [DecidableEq ι] (B : ConvexMeasureIncNs g → ι → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => ∑ i, B s i) = ∑ i : ConvexMeasureIncNs g → ι, sum_prod_eq_of_mvpoly_poly_lem fun s => B s (i s) :=
  WittSubspaceNs1056.core_arithmetic_eq_of_sum_lem_38 B
theorem abs_sum_prod_le_lem_8 (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (x) : |(sum_prod_eq_of_mvpoly_poly_lem B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  WittSubspaceNs1056.abs_sum_prod_le_lem_8 B x
theorem sum_le_lem_1516 {P : Type} (F : LogPlacedTensorCost P) (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (Φ : ConvexMeasureIndexNs2 g → P) :
    F.val (core_arithmetic_eq_lem_4396 (sum_prod_eq_of_mvpoly_poly_lem B) (Φ ∘ coreArithmeticDef_58)) ≤ ∑ s, F.val (core_arithmetic_eq_lem_4396 (B s) (Φ ∘ coreArithmeticDef_1676 s)) :=
  WittSubspaceNs1056.sum_le_lem_1516 F B Φ

variable (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)

theorem sum_prod_mem_lem_180 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    IsSumProdMemPred2 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * IsCombinatoricsGraphLtPred14 L k τ M z :=
  WittSubspaceNs1056.sum_prod_mem_lem_180 L τ hμ z
theorem core_arithmetic_eq_lem_13856 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CoreArithmeticNs2748 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : IsCombinatoricsGraphLtPred14 L k τ M z = IsCombinatoricsGraphLtPred14 L k τ M z' :=
  WittSubspaceNs1056.core_arithmetic_eq_lem_13856 L τ M h

theorem sum_exists_lem_8 {e b : ℝ} (h : MatrixLinearNs30 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (TensorLiouvilleTellNs g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPower j (polynomial_rings_exists_of_prime_lem g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ abs_le_lem_984 g k j A A',
          (sum_eq_lem_390 (X := fun _ _ => Fin k → Q) (fun i => core_arithmetic_prop_of_matrix_lem L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  WittSubspaceNs1056.sum_exists_lem_8 h g k j A A' θ

theorem core_arithmetic_eq_lem_11200 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : TensorLiouvilleTellNs (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : TensorLiouvilleTellNs a → Fin n → Q,
      tensorPower n (polynomial_rings_exists_of_prime_lem a Q) x = tensorPower j (polynomial_rings_exists_of_prime_lem (a * h) (Fin k → Q)) fun e => r e (x (matrix_linear_exists_lem_612 e)) :=
  WittSubspaceNs1056.core_arithmetic_eq_lem_11200 hn

end CoreArithmeticNs552

end PlacedTensorLiouville
