module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

private theorem coeff_eq_lem_564 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : ArtinGaloisNs1088 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem coeff_exists_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ}
    {a : Fin d → WittVector p K} {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N)
    (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

theorem witt_subspace_eq_lem_1564 : WittPrimeProdStruct := by
  intro F _ _ p _ d r m σ z e hσ hp
  have hc := coeff_exists_lem_2 (hσ (z CoreArithmeticNs2806.coreArithmeticDef_472)) hp
  simp only [map_prod, map_pow, coeff_eq_lem_564]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pow_ne_zero _ (hc i))

end Arithmetic2.WittSubspaceNs82
