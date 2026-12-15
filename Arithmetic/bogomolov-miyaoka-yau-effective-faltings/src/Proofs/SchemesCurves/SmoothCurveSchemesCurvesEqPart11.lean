import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem schemes_curves_eq_lem_52 : IsCoreArithmeticEqPred2304 := by
  intro formHeight h_step_hyp_42626 h_step_hyp_41150 h_step_hyp_46506 h_step_hyp_59878 h_step_hyp_36606 F _ _ C
  obtain ⟨hff, h_step_hyp_44314, -, -⟩ := h_step_hyp_36606 F C
  obtain ⟨hfd, hH⟩ := (formHeight F C.field).2 hff
  refine ⟨h_step_hyp_44314 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := h_step_hyp_46506 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := h_step_hyp_59878 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (h_step_hyp_41150 F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := h_step_hyp_42626 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold MatrixLinearNs8
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, genus, h_step_hyp_44314]

end Arithmetic2.SmoothCurve
