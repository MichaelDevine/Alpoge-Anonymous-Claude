module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_eq_lem_1188 (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.polynomial_rings_le_of_nat_deg_lem (toCoreArithmeticNs16 t) S = S.map t := by
  rw [polynomial_rings_le_of_nat_deg_lem, B.iso_map, OrderIso.apply_symm_apply]

theorem core_arithmetic_eq_of_matrix_lem_672 (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.polynomial_rings_le_of_nat_deg_lem t A ⊔ C) C = B.T.rel A (B.core_arithmetic_eq_of_prime_lem_4 t C) := by
  have h1 : B.polynomial_rings_le_of_nat_deg_lem t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.polynomial_rings_le_of_nat_deg_lem t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.val_fld_5954.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.prop_fld_112 _ _
    _ = B.val_fld_5954.rel ((B.iso ι).symm A) (((B.iso κ).symm C).tensorLiouvilleDef_10 t) := B.val_fld_5954.rel_map _ _ _
    _ = B.T.rel A (B.core_arithmetic_eq_of_prime_lem_4 t C) := by
        rw [← B.prop_fld_112, OrderIso.apply_symm_apply]; rfl

end AnalyticZeroFree.Field.TensorLiouvilleNs6
