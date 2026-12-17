module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs2701

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def subgroupDef_30 (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def subgroupComplexDef_13 (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (subgroupDef_30 H).toMonoidHom

theorem eq_of_subgroup_lem_21 (H : Subgroup Gal(M/ℚ)) : algHomSubgroupDef_2 (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem complex_eq_of_subgroup_lem (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    subgroupComplexDef_12 H ψ = subgroup_complex_aux (algHomSubgroupDef_2 (fixedField H) M) (complexDef_201 (fun g => (subgroupComplexDef_13 H ψ g : ℂ))) := by
  have e := eq_of_subgroup_lem_21 H
  funext g
  unfold subgroupComplexDef_12 subgroup_complex_aux
  have hc : Nat.card (algHomSubgroupDef_2 (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ algHomSubgroupDef_2 (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold complexDef_201 subgroupComplexDef_13
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ algHomSubgroupDef_2 (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end aux_sym_10207.AuxNs135.AuxNs2701
