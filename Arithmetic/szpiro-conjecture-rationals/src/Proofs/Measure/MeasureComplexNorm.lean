module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem aux_lem_30157 : measurableComplexDef := by
  intro g γ s hs
  have hinj : Set.InjOn (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) (UpperHalfPlane.coe '' s) :=
    .image_of_comp <| by simp
  have main := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (Set.forall_mem_image.mpr fun z _ ↦
      (hasStrictFDerivAt_smul (γ : GL (Fin 2) ℝ) z).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ‖g (ofComplex w)‖ₑ ^ 2)
  have h_step_5657 : UpperHalfPlane.coe '' ((fun τ ↦ γ • τ) '' s) =
      (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) '' (UpperHalfPlane.coe '' s) := by
    simp [Set.image_image, ModularGroup.sl_moeb]
  unfold aux_sym_6545
  rw [h_step_5657, main]
  apply setLIntegral_congr_fun hs
  rintro _ ⟨τ, -, rfl⟩
  simp [ModularForm.SL_slash_apply, det_smulFDeriv]
  rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm]

end AuxNs3019
