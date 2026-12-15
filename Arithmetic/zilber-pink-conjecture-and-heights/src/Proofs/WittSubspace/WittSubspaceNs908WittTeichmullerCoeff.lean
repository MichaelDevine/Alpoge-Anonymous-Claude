import Proofs.WittSubspace.WittSubspaceNs908WittTeichmullerPrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 absDef_346 IsWittSubspaceLePred124 IsSubmoduleAbsLtPred)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_teichmuller_coeff_eq_lem_18 (k : ℕ) (τ : ι → ℝ) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p)
    (c : MatrixLinearNs370.AlgClosureLoc6 p) (l : PolynomialRingsStruct44 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l).coeff j = c ^ (absDef_346 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, ← pow_mul]

private theorem witt_teichmuller_eq_lem (k : ℕ) (τ : ι → ℝ) (x : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p) (c : MatrixLinearNs370.AlgClosureLoc6 p)
    (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι Unit s => n)) (r : MatrixLinearNs370.AlgClosureLoc6 p) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ absDef_346 n k τ l) * x l) (monomial a r) =
      c ^ IsWittSubspaceLePred124 p n k τ a * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct44 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, witt_teichmuller_coeff_eq_lem_18, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (absDef_346 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ IsWittSubspaceLePred124 p n k τ a := by
    simp only [Arithmetic2.E.WittSubspaceNs908.IsWittSubspaceLePred124, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem supp_mem_lem_52 : WittTeichmullerPrimeStruct := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, IsWittSubspaceLePred124 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [witt_teichmuller_eq_lem, hsupp a ha]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
