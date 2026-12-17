module
public import Proofs.Measure.MeasureGaloisIntermediateField
import Proofs.Measure.MeasurableMeasureIntegralLe7

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory MeasurableMeasureNs59

variable {g : ℕ}

private lemma norm_ennreal_eq_of_complex_lem_7 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma complex_norm_eq_lem_48 (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma matrix_det_eq_lem_14 {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have h_step_52345 : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [matrix_det_lem_44, h_step_52345]
  rfl

theorem aux_lem_19901 : auxDef_5950 := by
  intro h_step_49761 hCA h_step_24403 aux_sym_8794 h_step_35311 g M hM L _ F _ _ ρ s τ σ ε m c h_step_52168 h_step_22640 hc
  obtain ⟨m', hle, h_step_40667, hcoeff, h_step_206⟩ := aux_sym_8794 g M hM L F ρ h_step_22640 m
  have h_step_18916 : mvpolyMatrixDetDef_8 hM m s τ σ ε = mvpolyMatrixDetDef_8 hM m' s τ σ ε := by
    funext z
    simp only [mvpolyMatrixDetDef_8, h_step_40667, hcoeff]
  have hc' : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m' s τ σ ε z = c := by rwa [← h_step_18916]
  rw [h_step_35311 g L _ m m' hle h_step_40667 hcoeff s]
  obtain ⟨U, X, H, hU, h_step_36880, hX, hH, h_step_51422, h_step_31441, h_step_28251⟩ :=
    h_step_24403 g M hM L F ρ s τ σ ε m' h_step_52168 h_step_206
  have hτ : AuxNs1421 τ := h_step_52168.1
  set P := matrixComplexDef_210 τ (M : ℝ) with h_step_45036
  have hA : MeasurableSet P := (h_step_49761 g τ M hτ).1
  have h_step_33826 : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have aux_sym_8200 : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [h_step_51422, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have h_step_46331 : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [h_step_36880, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem h_step_33826, ae_restrict_of_ae aux_sym_8200] with u hu hpu
      rw [norm_ennreal_eq_of_complex_lem_7, hpu hu.1]
    calc m'.integralRingHomAlgHomDef s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono h_step_31441
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [h_step_46331]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have aux_sym_6804 : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact aux_sym_8200
    set S := (U ∩ P) \ N with hS
    have h_step_50624 : MeasurableSet S := h_step_33826.diff (measurableSet_toMeasurable _ _)
    have h_step_15575 : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have h_step_37235 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (h_step_15575 u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((h_step_37235 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h_step_55943 : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [matrix_det_eq_lem_14 (h_step_37235 u hu), Complex.normSq_eq_zero] at h0
      have hg := (h_step_15575 u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have h_step_17788 : volume S = volume P := by
      rw [hS, measure_sdiff_null aux_sym_6804, h_step_46331]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun h_step_50624 fun u hu => ?_
      rw [matrix_det_eq_lem_14 (h_step_37235 u hu), complex_norm_eq_lem_48, (h_step_15575 u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, h_step_17788]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          integral_det_le_of_measurable_lem_2 volume h_step_50624 hfd h_step_55943 _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.integralRingHomAlgHomDef s := lintegral_mono_ae h_step_28251

end aux_sym_5167.aux_sym_6953
