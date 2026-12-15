import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 coreArithmeticDef_1746 absDef_12)

private theorem coeff_eq_of_prime_lem_32 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (hx : (x coreArithmeticDef_1746).coeff 0 = 1) (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (absDef_12 n hn) e).prod fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := absDef_12 n hn) (b := e) (pow_zero ((x coreArithmeticDef_1746).coeff 0))
    (h := fun (i : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (absDef_12 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem supp_coeff_sum_mem_lem_4 : PrimeCoeffStruct := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (absDef_12 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact coeff_eq_of_prime_lem_32 hn x hx a _

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
