module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_le_of_matrix_lem_68 {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (h_step_hyp_23804 : Y ≤ B.T.o.pow ι) :
    B.polynomial_rings_le_of_nat_deg_lem t Y ≤ B.polynomial_rings_le_of_nat_deg_lem t' Y ⊔ B.T.tensorPower (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have h_step_hyp_31158 : B.polynomial_rings_le_of_nat_deg_lem (Matrix.of r) Y ∈ B.T.C κ := B.prop_fld_2064 (Matrix.of r) Y hY
  have hro : B.polynomial_rings_le_of_nat_deg_lem (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.matrix_le_lem_250 (Matrix.of r)).monotone_l h_step_hyp_23804).trans (B.prop_fld_2112 (Matrix.of r))
  have h_eq_hyp_6708 : B.polynomial_rings_le_of_nat_deg_lem ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.tensorPower (B.val c) (B.polynomial_rings_le_of_nat_deg_lem (Matrix.of r) Y) := by
    rw [← B.core_arithmetic_eq_of_matrix_prime_lem_16]
    exact B.scalar c hc _ h_step_hyp_31158
  rw [ht]
  refine (B.submodule_le_of_matrix_lem _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [h_eq_hyp_6708]
  exact (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 (T := B.T) _ h_step_hyp_31158 PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976).2 hro

end AnalyticZeroFree.Field.TensorLiouvilleNs6
