module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.CoreArithmetic.TensorLiouvilleNs6MatrixEq1188
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem matrix_eq_lem_2466 {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem core_arithmetic_prop_of_prime_lem_62 (Z : CoreArithmeticNs2216 B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := R) (Z.red S ⊔ Z.red S') = B.T.artinGaloisDef_56 (B.IsPolynomialRingsExistsPred102 S ⊔ B.IsPolynomialRingsExistsPred102 S') := by
  have h := Z.prop_fld_2214 (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.convex_measure_eq_lem_4092 S')
  rw [Z.matrix_linear_eq_of_finrank_lem_2, B.prop_fld_1888, B.matrix_eq_lem_1188, matrix_eq_lem_2466, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem_624,
    CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem] at h
  exact h

theorem core_arithmetic_eq_lem_12926 (Z : CoreArithmeticNs2216 B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.artinGaloisDef_56 (B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S) ⊓ B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S')) = ConvexMeasureNs826.matrixLinearDef_900 (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.prop_fld_224 S
  have hY := B.prop_fld_224 S'
  have h_le_hyp_14208 : B.IsPolynomialRingsExistsPred102 S ≤ B.T.o.pow κ := hX.1.2.1
  have h_step_hyp_23804 : B.IsPolynomialRingsExistsPred102 S' ≤ B.T.o.pow κ := hY.1.2.1
  have combinatorics_graph_mem_lem_228 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 h_le_hyp_14208 zero_le_one
  have artinGaloisDef_670 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 h_step_hyp_23804 zero_le_one
  have h_eq_hyp_7298 := ConvexMeasureNs56.core_arithmetic_ne_lem_116 (sup_le h_le_hyp_14208 h_step_hyp_23804) zero_le_one
  have hm := B.T.core_arithmetic_eq_lem_17832 (A := B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S)) (a := B.T.tensorPower 1 (B.T.o.pow κ))
    (B := B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S')) (b := B.T.tensorPower 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S) ⊔ B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S') =
      (B.IsPolynomialRingsExistsPred102 S ⊔ B.IsPolynomialRingsExistsPred102 S') ⊔ B.T.tensorPower 1 (B.T.o.pow κ) := by
    simp only [Closed2.coreArithmeticDef_804]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed2.coreArithmeticDef_804, CoreArithmeticNs3730.matrix_linear_eq_lem_12718] at hm
  have combinatoricsGraphDef_404 : B.T.rel (B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S) ⊓ B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S')) (B.T.tensorPower 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [Closed2.coreArithmeticDef_804] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨combinatorics_graph_mem_lem_228, artinGaloisDef_670⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add combinatorics_graph_mem_lem_228 artinGaloisDef_670, ENNReal.toReal_add h_eq_hyp_7298 (by simpa only [Closed2.coreArithmeticDef_804] using combinatoricsGraphDef_404)] at hr
  have hl := ConvexMeasureNs826.convex_measure_eq_lem_6674 (M := R) (Z.red S) (Z.red S')
  rw [core_arithmetic_prop_of_prime_lem_62 Z S S', Z.convex_measure_eq_lem_6836, Z.convex_measure_eq_lem_6836] at hl
  simp only [Closed2.artinGaloisDef_56, Closed2.coreArithmeticDef_804] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end AnalyticZeroFree.Field.TensorLiouvilleNs6
