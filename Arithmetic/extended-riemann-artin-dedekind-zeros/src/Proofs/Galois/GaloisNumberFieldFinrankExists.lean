module

public import Proofs.NumberField.NumberFieldLinearMapAlgHom
public import Proofs.Galois.GaloisNumberFieldFinrank4

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finrank_complex_exists_of_galois_lem (h : galoisNumberFieldAlgHomDef) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, algHomComplexDerivDef (complexDef_448 ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, aux_sym_3246⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, aux_sym_8200⟩ := aux_sym_3246 P hP
  exact ⟨f, finrank_complex_of_galois_lem ρ P hP f hfd aux_sym_8200⟩

end

end aux_sym_10207.AuxNs5906
