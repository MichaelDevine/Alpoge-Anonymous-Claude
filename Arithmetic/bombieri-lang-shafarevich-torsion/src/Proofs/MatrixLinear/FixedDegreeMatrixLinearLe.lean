import Proofs.WittSubspace.FixedDegreeSubmoduleStruct84

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 IsConvexMeasureLePred100)

namespace MatrixLinearNs1548

private theorem matrix_linear_le_lem_1886 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    IsSubmoduleAbsLePred4 p dep K 1 t ≤ IsSubmoduleAbsLePred4 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem matrix_linear_le_lem_1172 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    IsSubmoduleAbsLePred p dep K 1 k ≤ IsSubmoduleAbsLePred p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem matrix_linear_le_of_prime_lem_46 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) :
    IsConvexMeasureLePred100 p K n t k r ≤ IsConvexMeasureLePred100 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (matrix_linear_le_lem_1886 ht) (matrix_linear_le_lem_1172 (by exact_mod_cast hk)))

end MatrixLinearNs1548

open MatrixLinearNs1548 in
theorem matrix_linear_eq_lem_3948 : MatrixLinearNs1548 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (matrix_linear_le_of_prime_lem_46 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (matrix_linear_le_lem_1172 (by exact_mod_cast hk)) hQ⟩

end Arithmetic2.FixedDegree
