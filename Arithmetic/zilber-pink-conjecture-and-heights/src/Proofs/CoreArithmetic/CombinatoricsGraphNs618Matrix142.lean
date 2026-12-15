module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

def matrixDef_142 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def matrixDef_218 (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * matrixDef_736 matrixDef_142 e

theorem core_arithmetic_eq_lem_8482 (K : Type) [Field K] (q e : ℕ) :
    matrixMatrixDef_86 (matrixDef_26 (OnePoint.infty : OnePoint K)) q e = matrixMatrixDef_262 K (matrixDef_218 q e) := by
  have hmul : matrixDef_26 (OnePoint.infty : OnePoint K) * matrixDef_142.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDef_26, matrixDef_142, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (matrixDef_736 (matrixDef_26 (OnePoint.infty : OnePoint K)) e)⁻¹ =
      matrixDef_736 (matrixDef_142.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← polynomial_rings_eq_of_matrix_lem_104, hmul, matrix_det_coeff_ne_zero_lem]
  have matrix_linear_mem_lem_1702 : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold matrixMatrixDef_86 matrixDef_218
  rw [hinv]
  show _ = (trunc ℤ q e * matrixDef_736 matrixDef_142 e).map (Int.castRingHom K)
  rw [Matrix.map_mul, matrix_linear_mem_lem_1702, polynomial_rings_eq_of_matrix_lem_174]

variable (P : Nat.Primes)

theorem inj_eq_lem_254 : Function.Injective (convexMeasureDef_372 P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (PrimeZmodPrimeStruct P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem inj_zmod_ne_lem : Function.Injective (zmodZmodDef_76 P) := fun _ _ h => inj_eq_lem_254 P (OnePoint.coe_injective h)

theorem core_arithmetic_ne_of_zmod_lem (v : ZMod P) : zmodZmodDef_76 P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def sumZmodDef_14 : Finset (OnePoint (PrimeZmodPrimeStruct P)) := insert OnePoint.infty (Finset.univ.image (zmodZmodDef_76 P))

theorem zmod_prop_of_sum_lem_10 {β : Type} [AddCommMonoid β] (f : OnePoint (PrimeZmodPrimeStruct P) → β) :
    ∑ s ∈ sumZmodDef_14 P, f s = f OnePoint.infty + ∑ v : ZMod P, f (zmodZmodDef_76 P v) := by
  classical
  unfold sumZmodDef_14
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => inj_zmod_ne_lem P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => core_arithmetic_ne_of_zmod_lem P v

theorem card_sum_mem_lem_10 {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end AnalyticZeroFree
