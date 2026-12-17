module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem galois_number_field_eq_of_finset_lem (F : Type) [Field F] [NumberField F] (σ₀ : F →+* ℂ) (s : Finset ℂ)
    (hs : ∀ x ∈ s, IsAlgebraic ℚ x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (ι : L →+* ℂ) (a₀ : F →+* L),
      ι.comp a₀ = σ₀ ∧ ∀ x ∈ s, x ∈ ι.fieldRange := by
  classical
  let K : IntermediateField ℚ ℂ :=
    σ₀.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ (s : Set ℂ)
  have hF : FiniteDimensional ℚ σ₀.toRatAlgHom.fieldRange :=
    σ₀.toRatAlgHom.toLinearMap.finiteDimensional_range
  have hs' : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ (hs x hx).isIntegral
  have hK : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup _ _
  let E : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ K ℂ
  have h_step_4225 : K ≤ E := IntermediateField.le_normalClosure K
  have hnormal : Normal ℚ E :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := K) (L := ℂ)
      fun _ ↦ IsAlgClosed.splits _).normal
  have hE : FiniteDimensional ℚ E := inferInstance
  have aux_sym_6672 : NumberField E := NumberField.mk
  have h_step_43967 : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, hnormal⟩
  have hσ : ∀ x, σ₀ x ∈ E := fun x ↦
    h_step_4225 (le_sup_left (a := σ₀.toRatAlgHom.fieldRange) ⟨x, rfl⟩)
  refine ⟨E, inferInstance, aux_sym_6672, h_step_43967, E.val.toRingHom, σ₀.codRestrict E hσ, ?_, ?_⟩
  · ext x
    rfl
  · intro x hx
    have hxE : x ∈ E := h_step_4225 (le_sup_right (a := σ₀.toRatAlgHom.fieldRange)
      (IntermediateField.subset_adjoin ℚ (s : Set ℂ) hx))
    exact ⟨⟨x, hxE⟩, rfl⟩

end AuxNs3019.AuxNs273
