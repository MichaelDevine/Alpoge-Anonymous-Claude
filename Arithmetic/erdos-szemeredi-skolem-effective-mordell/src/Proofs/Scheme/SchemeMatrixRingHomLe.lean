import Proofs.Scheme.SchemeNumberFieldPolyDefs

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944
variable {f f' : ℂ → ℂ → ℂ}
namespace SchemeMatrixNs2

theorem aux_lem_7174 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (AuxNs372.schemeRingHomDef_27 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, AuxNs372.ev (AuxNs372.schemeRingHomDef_27 σ ≫ x) U s = σ (AuxNs372.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : AuxNs372.schemeRingHomDef_27 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (AuxNs372.schemeRingHomDef_27 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [AuxNs372.ev, AuxNs372.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (AuxNs372.schemeRingHomDef_27 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end SchemeMatrixNs2

end aux_sym_2950.T
