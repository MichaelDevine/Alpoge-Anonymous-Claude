import Proofs.Scheme.SchemeIntermediateFieldNumberField34
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

theorem aux_lem_18136 (_ : AuxStruct117) : derivationDef_115 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc d
  obtain ⟨δ, hδ⟩ : ∃ δ : Ω → Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k) :=
    ⟨fun z => ℓ fun k => d k (Function.surjInv hl.1 z k), fun w => (SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).2
      (((SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).1 (Function.surjInv_eq hl.1 (ℓ w))).mono fun k h => by simp only [h])⟩
  refine ⟨Derivation.mk' ⟨⟨δ, fun a b => ?_⟩, fun c a => ?_⟩ fun a b => ?_, hδ⟩
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    rw [← map_add, hδ, hδ, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => map_add (d k) _ _)
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨c, rfl⟩ := he.1 c
    simp only [Algebra.smul_def, RingHom.id_apply, hc, ← map_mul, hδ]
    exact congrArg ℓ (funext fun k => by simp [← Algebra.smul_def])
  · obtain ⟨a, rfl⟩ := hl.1 a
    obtain ⟨b, rfl⟩ := hl.1 b
    change δ _ = _ * δ _ + _ * δ _
    simp only [← map_mul, hδ, ← map_add]
    exact congrArg ℓ (funext fun k => by simp)

end aux_sym_5167.AuxNs99.aux_sym_5586
