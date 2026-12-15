import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_772 ackermannBound)

namespace PolynomialRingsNs252

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound polynomialRingsDef_772
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem polynomial_rings_le_lem_108 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end PolynomialRingsNs252

open PolynomialRingsNs252 in
theorem polynomial_rings_eq_lem_5632 : MvpolyPolySuppStruct12 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ IsPolyCoeffNatDegLePred6 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (IsPolyCoeffNatDegLePred6 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (ackermannBound n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          polynomial_rings_le_lem_108 _ _ (artin_galois_le_lem_42 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (IsPolyCoeffNatDegLePred6 i))
      _ = (n + 1) * k ^ 3 := by ring

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
