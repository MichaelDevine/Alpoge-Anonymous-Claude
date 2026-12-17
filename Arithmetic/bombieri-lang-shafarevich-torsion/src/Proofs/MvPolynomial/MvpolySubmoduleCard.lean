import Proofs.WittVector.WittMvpolyMatrix30

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

theorem aux_lem_19351 : wittMvpolyPrimeDef_31 → wittMvpolySubmoduleDef_26 → wittMvpolyPrimeDef_45 →
    wittMvpolyMatrixDef_10 → wittMvpolyPrimeDef_55 → wittMvpolyMatrixDef_12 := by
  intro hC hL hO hR h_step_12375 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_step_17180 hxv hu h_step_16022 hI hA
  by_cases aux_sym_3163 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_step_17208 := h_step_12375 p m t k K S σ ν ρ Q x aux_sym_3163 h_step_17180 (IsUnit.of_mul_eq_one _ ha')
    subst h_step_17208
    have h0 : aux_sym_6637 p m x v (0 : AuxNs536 K (m + 1) (σ ⊕ ν)) = 0 := by simp [aux_sym_6637]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have h_step_28334 : t ≤ k := Nat.le_of_not_lt aux_sym_3163
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk h_step_28334 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_step_16022 hI')
      (fun I' hI' h_step_50472 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_step_17180
        (fun l => (hxv l).1) hu hg hI' h_step_50472) hI hA

end aux_sym_5167.AuxNs1036
