module
public import Proofs.Scheme.SchemeNumberFieldLocalRing

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
open CategoryTheory AlgebraicGeometry

private lemma scheme_lem_65 {L : Type} [Field L] (A : AuxNs6036 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.auxDef_212)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.auxDef_212)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem aux_lem_25679 : schemeAlgHomDef_8 := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.auxDef_212).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.auxDef_212, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [scheme_lem_65, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
