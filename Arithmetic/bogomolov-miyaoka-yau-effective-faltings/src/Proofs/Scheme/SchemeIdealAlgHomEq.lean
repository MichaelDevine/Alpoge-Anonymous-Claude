import Proofs.Scheme.MeasureIntegralSchemeDefs
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry AuxNs2369

namespace AuxNs6251

lemma scheme_ideal_eq_lem_3 {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end AuxNs6251

open AuxNs6251 in
theorem AuxNs6251 : auxDef_8453 := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, aux_sym_6589, huv, hz, hX⟩
    have h_step_25586 : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, h_step_52143, h_step_50199⟩ := exists_isAffineOpen_mem_and_subset h_step_25586
    have hWU : W ≤ u ⁻¹ᵁ U := h_step_50199
    let aux_sym_7431 : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let aux_sym_10081 : CommRingCat.of (auxDef_13011 b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have h_step_51284 : Spec.map aux_sym_10081 = hW.fromSpec ≫ v := Spec.map_preimage _
    have h_step_1129 : Spec.map aux_sym_7431 ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let aux_sym_1296 : W := ⟨z, h_step_52143⟩
    let aux_sym_5994 : Spec Γ(Y, W) := hW.primeIdealOf aux_sym_1296
    have hpW : hW.fromSpec aux_sym_5994 = z := hW.fromSpec_primeIdealOf aux_sym_1296
    have e1 : Spec.map aux_sym_7431 ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, h_step_1129, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (aux_sym_7431.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (aux_sym_10081.hom.comp (algebraMap A (auxDef_13011 b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, h_step_51284, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map aux_sym_7431 aux_sym_5994 = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, h_step_1129, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map aux_sym_10081 aux_sym_5994 := by
      rw [h_step_51284, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, aux_sym_7431.hom, aux_sym_10081.hom, aux_sym_5994.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := aux_sym_6589
      have : Etale (Spec.map aux_sym_10081) := by rw [h_step_51284]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (scheme_ideal_eq_lem_3 aux_sym_7431 aux_sym_5994).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := scheme_ideal_eq_lem_3 aux_sym_10081 aux_sym_5994
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, aux_sym_7431, aux_sym_10081, q', hu, aux_sym_6589, huv, hq', hcomap, hX⟩
    let aux_sym_5578 : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have h_step_45611 : aux_sym_5578.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec aux_sym_7431 ≫ hU.fromSpec, spec aux_sym_10081, aux_sym_5578, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec aux_sym_7431) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr aux_sym_6589
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec aux_sym_7431 aux_sym_5578 = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, scheme_ideal_eq_lem_3, h_step_45611]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, scheme_ideal_eq_lem_3, h_step_45611]
      exact hX j

end aux_sym_5167.AuxNs6225.aux_sym_956
