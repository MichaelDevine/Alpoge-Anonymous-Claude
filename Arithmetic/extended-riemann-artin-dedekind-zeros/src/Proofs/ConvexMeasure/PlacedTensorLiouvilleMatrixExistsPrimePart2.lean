module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocal2Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocalMatrixLinearNePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem Full.matrix_exists_of_prime_lem_2 (Z : Full) (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) {ρ : Type} [Fintype ρ]
    [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.convexMeasureDef_504.IsAbsExistsPred4) (h0 : S 0 = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, MatrixStruct68 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 (U j)) fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n,
        (D ℓ).R.T.rel ((D ℓ).primePrimeDef_18.IsPolynomialRingsExistsPred102 (S (i + 1)))
        ((D ℓ).primePrimeDef_18.IsPolynomialRingsExistsPred102 (S i) ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (matrixDef_120 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx hxb using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext hxb
  have run : ConvexMeasureNs786.ConvexMeasureNs1236 (fun j => Z.F (x j)) b v S :=
    ⟨h0.trans (ConvexMeasureNs786.matrix_eq_lem_296 _), hS, hn⟩
  obtain ⟨w, hw, hd⟩ := ConvexMeasureNs786.convex_measure_exists_of_card_sum_lem (run.sum_eq_lem_1118 Z.rep.mass).le
    (fun a : Finset Nat.Primes × ℝ => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) *
      ConvexMeasureNs786.sumMatrixDef (D ℓ) v S (Real.exp a.2))
    fun a _ hε => ConvexMeasureNs786.matrix_log_exists_of_prime_lem hx run (Real.exp_pos _) D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun P => le_of_tendsto' (tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul
    ((ConvexMeasureNs786.tendsto_sum_eq_lem_4 (D ℓ)).comp Real.tendsto_exp_atTop) (.inr ENNReal.ofReal_ne_top))
    fun t => hd (P, t)
end PlacedTensorLiouville
