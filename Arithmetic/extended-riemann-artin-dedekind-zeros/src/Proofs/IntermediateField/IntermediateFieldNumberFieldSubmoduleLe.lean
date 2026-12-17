module

public import Proofs.IntermediateField.IntermediateFieldTraceSubmodule3

@[expose] public section

namespace aux_sym_10207.AuxNs4469

variable {G : Type*} [Group G]

theorem le_of_subgroup_lem_3 {H H' : Subgroup G} (h : H ≤ H') : auxDef_12973 H' ≤ auxDef_12973 H :=
  fun f hf x hx g => hf x (h hx) g

theorem eq_of_subgroup_lem_28 (H₁ H₂ : Subgroup G) :
    auxDef_12973 H₁ ⊓ auxDef_12973 H₂ = auxDef_12973 (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨le_of_subgroup_lem_3 le_sup_left hf, le_of_subgroup_lem_3 le_sup_right hf⟩

theorem mem_of_subgroup_lem_24 (H : Subgroup G) (g : G) : ∀ f ∈ auxDef_12973 H, linearMapComplexDef_2 g f ∈ auxDef_12973 H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem mem_of_subgroup_complex_lem (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, linearMapComplexDef_2 x f = f) :
    f ∈ auxDef_12973 H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem le_of_number_field_lem_54 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    algHomSubgroupDef_2 L M ≤ algHomSubgroupDef_2 K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem eq_of_intermediate_field_number_field_lem {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : algHomSubgroupDef_2 K M = intermediateFieldAlgHomSubgroupDef_2 K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end aux_sym_10207.AuxNs4469
