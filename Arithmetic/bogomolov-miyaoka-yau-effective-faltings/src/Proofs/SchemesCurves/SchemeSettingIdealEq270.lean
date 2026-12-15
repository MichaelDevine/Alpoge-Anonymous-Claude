import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry SmoothCurve

namespace SchemesCurvesNs896

lemma ideal_eq_lem_270 {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end SchemesCurvesNs896

open SchemesCurvesNs896 in
theorem SchemesCurvesNs896 : IsSchemesCurvesEqPred254 := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, core_arithmetic_eq_lem_15176, huv, hz, hX⟩
    have h_mem_hyp_1992 : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, h_le_hyp_14420, h_le_hyp_13874⟩ := exists_isAffineOpen_mem_and_subset h_mem_hyp_1992
    have hWU : W ≤ u ⁻¹ᵁ U := h_le_hyp_13874
    let IsPolynomialRingsExistsPred342 : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let coreArithmeticDef_2690 : CommRingCat.of (NodeRing b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have h_mem_hyp_3984 : Spec.map coreArithmeticDef_2690 = hW.fromSpec ≫ v := Spec.map_preimage _
    have h_mem_hyp_98 : Spec.map IsPolynomialRingsExistsPred342 ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let val_fld_610 : W := ⟨z, h_le_hyp_14420⟩
    let matrix_linear_eq_lem_7568 : Spec Γ(Y, W) := hW.primeIdealOf val_fld_610
    have hpW : hW.fromSpec matrix_linear_eq_lem_7568 = z := hW.fromSpec_primeIdealOf val_fld_610
    have e1 : Spec.map IsPolynomialRingsExistsPred342 ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, h_mem_hyp_98, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (IsPolynomialRingsExistsPred342.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (coreArithmeticDef_2690.hom.comp (algebraMap A (NodeRing b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, h_mem_hyp_3984, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map IsPolynomialRingsExistsPred342 matrix_linear_eq_lem_7568 = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, h_mem_hyp_98, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map coreArithmeticDef_2690 matrix_linear_eq_lem_7568 := by
      rw [h_mem_hyp_3984, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, IsPolynomialRingsExistsPred342.hom, coreArithmeticDef_2690.hom, matrix_linear_eq_lem_7568.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := core_arithmetic_eq_lem_15176
      have : Etale (Spec.map coreArithmeticDef_2690) := by rw [h_mem_hyp_3984]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (ideal_eq_lem_270 IsPolynomialRingsExistsPred342 matrix_linear_eq_lem_7568).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := ideal_eq_lem_270 coreArithmeticDef_2690 matrix_linear_eq_lem_7568
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, IsPolynomialRingsExistsPred342, coreArithmeticDef_2690, q', hu, core_arithmetic_eq_lem_15176, huv, hq', hcomap, hX⟩
    let submoduleDef_176 : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have h_eq_hyp_7932 : submoduleDef_176.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec IsPolynomialRingsExistsPred342 ≫ hU.fromSpec, spec coreArithmeticDef_2690, submoduleDef_176, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec IsPolynomialRingsExistsPred342) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr core_arithmetic_eq_lem_15176
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec IsPolynomialRingsExistsPred342 submoduleDef_176 = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, ideal_eq_lem_270, h_eq_hyp_7932]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, ideal_eq_lem_270, h_eq_hyp_7932]
      exact hX j

end Arithmetic2.Parshin.SchemeSetting
