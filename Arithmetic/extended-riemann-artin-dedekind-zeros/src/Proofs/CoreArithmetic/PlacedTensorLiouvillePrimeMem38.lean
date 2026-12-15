module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart62
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart52

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville

theorem Full.prime_mem_lem_38 (Z : Full) : ∃ A : MatrixLinearNs110, ∀ ℓ : Nat.Primes, ∀ U ∈ A.IsAbsExistsPred4, ∀ U' ∈ A.IsAbsExistsPred4,
    A.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') = A.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.IsPolynomialRingsExistsPred102 ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.mvpoly_poly_exists_of_ideal_prime_lem_4 ℓ.2).some
  have r : ∀ P : Nat.Primes, MatrixLinearNs112 Z.convexMeasureDef_504 (D P).primePrimeDef_18 (PrimeZmodPrimeStruct P) :=
    fun P => ((D P).core_arithmetic_exists_of_prime_lem_12 P).some
  refine ⟨{
    toConvexMeasureNs210 := Z.convexMeasureDef_504
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).primePrimeDef_18.norm_iff_lem Z.rep.mass
    prop_fld_412 := fun _ => rfl
    coeffAbsSumDef := fun ℓ => (D ℓ).witt_subspace_eq_zero_of_prime_lem_2 ℓ.2
    IsPolynomialRingsExistsPred102 := fun ℓ => (D ℓ).primePrimeDef_18.IsPolynomialRingsExistsPred102
    prop_fld_2220 := fun _ _ => rfl
    prop_fld_224 := fun ℓ => (D ℓ).primePrimeDef_18.pure
    prop_fld_1888 := fun ℓ => (D ℓ).primePrimeDef_18.convex_measure_eq_lem_4092
    core_arithmetic_eq_of_matrix_prime_lem_12 := fun ℓ => (D ℓ).primePrimeDef_18.comap
    convex_measure_eq_of_matrix_lem_88 := fun ℓ => (D ℓ).primePrimeDef_18.map
    polynomial_rings_eq_of_mvpoly_poly_lem_238 := fun ℓ => (D ℓ).act
    prop_fld_916 := fun ℓ g _ _ S => (D ℓ).convex_measure_prop_lem_1384 ℓ.2 g S
    matrix_fld_18 := Z.matrix_exists_of_prime_lem_2 D
    res := fun P => (r P).res
    red := fun P => (r P).red
    convex_measure_eq_lem_6836 := fun P => (r P).convex_measure_eq_lem_6836
    artin_galois_mem_lem_548 := fun P => (r P).artin_galois_mem_lem_548
    convex_measure_eq_zero_lem_36 := fun P => (r P).convex_measure_eq_zero_lem_36
    matrix_linear_eq_of_finrank_lem_2 := fun P => (r P).matrix_linear_eq_of_finrank_lem_2
    convex_measure_le_of_matrix_lem_34 := fun P => (r P).convex_measure_le_of_matrix_lem_34 }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full.Local2.convex_measure_eq_lem_7610 ℓ.2 (D ℓ) hx hx' a a'

end PlacedTensorLiouville
