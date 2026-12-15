import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.ConvexMeasure.WittSubspaceLawsNs2AbsIntegralLe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem norm_integral_eq_lem_18 : IsNormIntegralExistsPred4 := by
  refine ⟨fun p => 4 * Real.pi / p.val, (ArtinGaloisNs2378.const _).core_arithmetic_le_lem_2132 ArtinGaloisNs2378.id', fun δ hδ => ?_⟩
  refine ⟨4 * Real.pi / δ, rfl, fun c r R hr hrR => ?_⟩
  have h1 :
      ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2)
      = ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T‖ / r) (R / ‖T‖) ^ δ / ‖T‖ ^ 2) :=
    MeasureTheory.lintegral_sub_right_eq_self
      (fun T : ℂ => ENNReal.ofReal (min (‖T‖ / r) (R / ‖T‖) ^ δ / ‖T‖ ^ 2)) c
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
  rw [polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.Measure.prod_restrict]
  have h2 := MeasureTheory.lintegral_prod_mul
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))
    (f := fun ρ : ℝ => ENNReal.ofReal ρ *
      ENNReal.ofReal (min (|ρ| / r) (R / |ρ|) ^ δ / |ρ| ^ 2))
    (g := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [mul_one, one_mul, MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo] at h2
  rw [h2]
  calc _ ≤ ENNReal.ofReal (2 / δ * (R / r) ^ δ) * ENNReal.ofReal (Real.pi - -Real.pi) :=
        by gcongr; exact ConvexMeasureNs938.abs_integral_le_lem_8 hδ hr hrR
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_two hδ.le)
          (Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _))]
        congr 1
        ring

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2
