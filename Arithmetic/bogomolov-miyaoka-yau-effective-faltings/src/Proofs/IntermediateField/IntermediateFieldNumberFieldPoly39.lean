import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs3526

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ}
  (C : AuxNs1909 F K n)

def intermediateFieldAlgHomDef : IntermediateField aux_sym_7787 K where
  carrier := {x | ∃ Z : Finset aux_sym_7787, ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, aux_sym_5944⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, aux_sym_5944 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, aux_sym_5944⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, aux_sym_5944 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.aux_sym_1933, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, aux_sym_5944⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, aux_sym_5944 γ hγ]⟩

theorem aux_eq_lem_6550 : intermediateFieldAlgHomDef C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.aux_sym_3472.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end AuxNs3526

theorem AuxNs3526 : auxDef_646 := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset aux_sym_7787, ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ AuxNs3526.intermediateFieldAlgHomDef C := by
      rw [AuxNs3526.aux_eq_lem_6550]; exact IntermediateField.mem_top
    exact hφ
  choose Z aux_sym_5944 using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply aux_sym_5944 φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end aux_sym_5167.AuxNs6225.aux_sym_3661
