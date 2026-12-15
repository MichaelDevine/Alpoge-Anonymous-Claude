module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_eq_of_matrix_prime_lem_16 (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.polynomial_rings_le_of_nat_deg_lem s (B.polynomial_rings_le_of_nat_deg_lem t S) = B.polynomial_rings_le_of_nat_deg_lem (s * t) S := by
  simp only [polynomial_rings_le_of_nat_deg_lem, OrderIso.symm_apply_apply, CoreArithmeticNs170.Sub.matrix_eq_lem_46]

theorem matrix_eq_lem_38 [DecidableEq ι] (S : B.T.Sub ι) : B.polynomial_rings_le_of_nat_deg_lem (1 : Matrix ι ι O) S = S := by
  simp only [polynomial_rings_le_of_nat_deg_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, OrderIso.apply_symm_apply]

theorem matrix_le_lem_250 (t : Matrix κ ι O) : GaloisConnection (B.polynomial_rings_le_of_nat_deg_lem t) (B.core_arithmetic_eq_of_prime_lem_4 t) := by
  intro S S'
  simp only [polynomial_rings_le_of_nat_deg_lem, core_arithmetic_eq_of_prime_lem_4]
  rw [← OrderIso.le_symm_apply]
  exact (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem submodule_le_of_matrix_lem (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.polynomial_rings_le_of_nat_deg_lem (t + t') S ≤ B.polynomial_rings_le_of_nat_deg_lem t S ⊔ B.polynomial_rings_le_of_nat_deg_lem t' S := by
  simp only [polynomial_rings_le_of_nat_deg_lem]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200, CoreArithmeticNs170.Sub.matrix_eq_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_12, matrix_eq_lem_1630]
  exact Submodule.map_add_le _ _ _

end AnalyticZeroFree.Field.TensorLiouvilleNs6
