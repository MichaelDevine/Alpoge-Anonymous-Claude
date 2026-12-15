import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2
import Proofs.WittSubspace.WittSubspaceNs882PolynomialRingsLe

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882

private abbrev polynomialRingsDef_512 (K : Type) [Field K] {r n : ℕ} (S : Set (ConvexMeasureNs106 (primeDef_54 r n))) :
    Subalgebra K (CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 r n)) (primeDef_54 r n)) :=
  (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 (primeDef_54 r n)) (supported K S).val).range

private theorem polynomial_rings_mem_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (ConvexMeasureNs106 (primeDef_54 r n))}
    (hS : CoreArithmeticValuesNs S) {u : ConvexMeasureNs106 (primeDef_54 r n)} (hu : u ∈ S) :
    core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (X u) ∈ polynomialRingsDef_512 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ polynomialRingsDef_512 K S := fun t ht =>
    ⟨C ⟨X t, mvpoly_poly_supp_mem_lem_20 ht⟩, by simp⟩
  have hX : ∀ t, (X t : CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 r n)) (primeDef_54 r n)) ∈ polynomialRingsDef_512 K S := fun t => ⟨X t, by simp⟩
  have hc : sumDef_32 p K u ∈ polynomialRingsDef_512 K S :=
    witt_subspace_mem_lem_276 u (polynomialRingsDef_512 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (X u) = sumDef_32 p K u + C (X u) + X u := by rw [sumDef_32]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem supp_le_lem_4 : IsPrimeSuppMemPred2 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (polynomialRingsDef_512 K S).comap (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact polynomial_rings_mem_of_prime_lem_6 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K F := hG
  change ((core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end Arithmetic2.PolynomialRingsNs1992
