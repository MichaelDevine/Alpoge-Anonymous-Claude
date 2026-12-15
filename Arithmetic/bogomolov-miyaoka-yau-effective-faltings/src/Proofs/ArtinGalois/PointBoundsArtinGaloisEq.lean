import Proofs.ArtinGalois.ArtinGaloisNs3104ComplexAnalyticEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open IntermediateField ArtinGaloisNs2148 ArtinGaloisNs3104

theorem artin_galois_eq_lem_4460 : IsMatrixLinearEqPred1424 := by
  intro hK hV h_step_hyp_39002 g hg Ω F _ _ _ _ hG
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_182
  have formHeight := h_step_hyp_39002 g hg Ω F hG
  have coreArithmeticDef_2274 : MatrixLinearNs2546 (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    artin_galois_prop_of_surj_lem_4 _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, formHeight.1, ?_,
    core_arithmetic_prop_of_exp_lem hK formHeight.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : MatrixLinearNs2546 σ.toAlgHom.toRingHom (j : F →+* F) :=
      artin_galois_prop_of_surj_lem_4 _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j coreArithmeticDef_2274 hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.polynomial_rings_mem_of_has_deriv_deriv_lem.prime_spectrum_abs_mem_lem
    obtain ⟨D, hD⟩ := hK.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.val_fld_5834 Ω F X (hG.finrank_mem_lem_8 ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ coreArithmeticDef_2274 X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) := formHeight.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) ≤
        (adjoin Ω (mvpolyPolyDef_1390 Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end Arithmetic2.CoreArithmeticNs3662.PointBounds
