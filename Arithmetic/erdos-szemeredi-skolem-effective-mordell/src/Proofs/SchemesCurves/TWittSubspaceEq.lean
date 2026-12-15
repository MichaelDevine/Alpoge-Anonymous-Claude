import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesStruct78

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790
variable {f f' : ℂ → ℂ → ℂ}
namespace SchemesCurvesNs458

theorem witt_subspace_eq_lem_746 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (SchemesCurvesNs36.specMap σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, SchemesCurvesNs36.ev (SchemesCurvesNs36.specMap σ ≫ x) U s = σ (SchemesCurvesNs36.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : SchemesCurvesNs36.specMap σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (SchemesCurvesNs36.specMap σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [SchemesCurvesNs36.ev, SchemesCurvesNs36.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (SchemesCurvesNs36.specMap σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end SchemesCurvesNs458

end SchemesCurvesNs286.T
