module

public import Proofs.WittSubspace.AnalyticZeroFreeCoreArithmeticEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArithCoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem matrix_eq_lem_2016 (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [matrixMatrixDef_262, Matrix.one_apply] <;> split_ifs <;> simp

theorem core_arithmetic_prop_of_prime_lem_62 (A : MatrixLinearNs110) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.artinGaloisDef_56 (A.IsPolynomialRingsExistsPred102 P S ⊔ A.IsPolynomialRingsExistsPred102 P S') := by
  have h := witt_subspace_prop_of_matrix_prime_lem_4 P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.convex_measure_eq_lem_4092 S')
  rw [A.matrix_linear_eq_of_finrank_lem_2, A.prop_fld_1888, matrix_eq_lem_2016, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
    CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem] at h
  exact h

theorem core_arithmetic_eq_lem_12926 (A : MatrixLinearNs110) : IsPrimeEqPred92 A := by
  classical
  intro P ι _ S S'
  have hX := A.prop_fld_224 P S
  have hY := A.prop_fld_224 P S'
  have h_le_hyp_14208 : A.IsPolynomialRingsExistsPred102 P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have h_step_hyp_23804 : A.IsPolynomialRingsExistsPred102 P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have combinatorics_graph_mem_lem_228 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 h_le_hyp_14208 zero_le_one
  have artinGaloisDef_670 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 h_step_hyp_23804 zero_le_one
  have h_eq_hyp_7298 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 (sup_le h_le_hyp_14208 h_step_hyp_23804) zero_le_one
  have hm := (A.pl P).T.core_arithmetic_eq_lem_17832 (A := (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S))
    (a := (A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S'))
    (b := (A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S) ⊔ (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S') =
      (A.IsPolynomialRingsExistsPred102 P S ⊔ A.IsPolynomialRingsExistsPred102 P S') ⊔ (A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow ι) := by
    simp only [Closed2.coreArithmeticDef_804]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed2.coreArithmeticDef_804, CoreArithmeticNs3730.matrix_linear_eq_lem_12718] at hm
  have combinatoricsGraphDef_404 : (A.pl P).T.rel ((A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S) ⊓ (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S'))
      ((A.pl P).T.tensorPower 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [Closed2.coreArithmeticDef_804] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨combinatorics_graph_mem_lem_228, artinGaloisDef_670⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add combinatorics_graph_mem_lem_228 artinGaloisDef_670, ENNReal.toReal_add h_eq_hyp_7298 (by simpa only [Closed2.coreArithmeticDef_804] using combinatoricsGraphDef_404)] at hr
  have hl := ConvexMeasureNs826.convex_measure_eq_lem_6674 (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [core_arithmetic_prop_of_prime_lem_62 A P S S', A.convex_measure_eq_lem_6836, A.convex_measure_eq_lem_6836] at hl
  simp only [Closed2.artinGaloisDef_56, Closed2.coreArithmeticDef_804] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem core_arithmetic_eq_lem_22242 (A : MatrixLinearNs110) : ConvexMeasureNs224 A :=
  convex_measure_eq_zero_lem_748 (core_arithmetic_eq_lem_12926 A)

end AnalyticZeroFree
