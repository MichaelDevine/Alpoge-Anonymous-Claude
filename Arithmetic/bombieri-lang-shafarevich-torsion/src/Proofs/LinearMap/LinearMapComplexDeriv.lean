import Proofs.Measure.MeasurableMeasureIntegrable23
import Proofs.Submodule.SubmoduleLinearMapComplexEq

set_option autoImplicit false
noncomputable section
open Complex
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_15752 : detNormDef → complexSumDef_33 → complexDerivSumDef → derivDef_7 := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.aux_sym_6275 f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact AuxNs119.aux_sym_121 D G.e G.Γ G.aux_sym_9180 G.cyc G.fld_1771 G.fld_249 (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end aux_sym_7646.aux_sym_8701
