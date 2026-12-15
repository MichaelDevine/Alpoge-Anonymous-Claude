import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

theorem matrix_linear_prop_lem_1420 : IsWittMvpolyPolyExistsPred32 → IsWittMvpolyPolyLePred52 → IsWittMvpolyPolyLePred46 →
    IsWittMvpolyPolyEqPred16 → IsWittMvpolyPolyEqZeroPred4 → IsWittMvpolyPolyLePred48 := by
  intro hC hL hO hR h_step_hyp_14024 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_mem_hyp_1406 hxv hu h_le_hyp_4390 hI hA
  by_cases abs_exists_of_submodule_lem_2 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_ne_zero_hyp_604 := h_step_hyp_14024 p m t k K S σ ν ρ Q x abs_exists_of_submodule_lem_2 h_mem_hyp_1406 (IsUnit.of_mul_eq_one _ ha')
    subst h_ne_zero_hyp_604
    have h0 : mvpolyPolyDerivDef_50 p m x v (0 : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) = 0 := by simp [mvpolyPolyDerivDef_50]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have h_le_hyp_7916 : t ≤ k := Nat.le_of_not_lt abs_exists_of_submodule_lem_2
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk h_le_hyp_7916 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_le_hyp_4390 hI')
      (fun I' hI' h_step_hyp_57022 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_mem_hyp_1406
        (fun l => (hxv l).1) hu hg hI' h_step_hyp_57022) hI hA

end Arithmetic2.FixedDegree
