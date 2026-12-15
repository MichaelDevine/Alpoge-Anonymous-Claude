import Proofs.WittSubspace.WittSubspaceNs908WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs908WittSubspace618

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908.WittSubspaceNs1204

namespace WittSubspaceNs1192

theorem witt_subspace_prop_of_witt_prime_lem_28 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ) 0 m
      (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Arithmetic2.E.WittSubspaceNs908.PolynomialRingsStruct44 ι Unit s => n)) c) := by
  have hk : ∀ x : MatrixLinearNs370.AlgClosureLoc6 p, algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      (fun _ : Arithmetic2.E.WittSubspaceNs908.PolynomialRingsStruct44 ι Unit s => n)) x ∈
      (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 hk c

end WittSubspaceNs1192

open WittSubspaceNs1192 in
theorem witt_subspace_eq_lem_1848 : WittSubspaceNs1192 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply witt_subspace_mem_lem_80
  have key : WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 (ι := ι) (φ := Unit) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ) (E i : ℤ) j
      (wittMvpolyPolyDef_66 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittMvpolyPolyDef_66, relativeLogHeight, mvpolyPolySuppDef_24]
    rw [← coe_eval₂Hom, map_sum]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_subspace_prop_of_witt_prime_lem_28 p n k τ j _).mul (witt_subspace_eq_of_witt_lem_48 _ _ _ (fun v => (Arithmetic2.E.WittSubspaceNs908.absDef_346 n k τ v : ℤ))
      fun v _ => witt_subspace_mem_lem_192 p _ n k τ v j)).core_arithmetic_eq_lem_216 ?_
    rw [zero_add, supp_sum_mem_lem_12, witt_subspace_prop_lem_286 (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
