import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs856

theorem coeff_eq_lem_564 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : ArtinGaloisNs1088 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [IsPolynomialRingsExistsPred102, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end WittSubspaceNs856

theorem witt_subspace_exists_lem_66 : WittSubspaceNs856 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, WittSubspaceNs856.coeff_eq_lem_564]
  exact pow_ne_zero _ (pow_ne_zero _ (WittSubspaceNs856.coeff_ne_zero_of_witt_prime_lem ha))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
