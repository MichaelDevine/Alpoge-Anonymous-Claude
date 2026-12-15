module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory MatrixLinearAnalyticNs

variable {g : ℕ}

private lemma norm_eq_lem_384 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma norm_abs_eq_lem_16 (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma matrix_det_eq_of_diff_lem {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have h_deriv_hyp_30 : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [matrix_det_eq_lem_356, h_deriv_hyp_30]
  rfl

theorem coeff_eq_lem_614 : IsArtinGaloisEqPred966 := by
  intro h_step_hyp_56208 hCA h_le_hyp_6798 zmodDef_324 h_step_hyp_40020 g M hM L _ F _ _ ρ s τ σ ε m c h_step_hyp_58940 h_lt_hyp_894 hc
  obtain ⟨m', hle, h_step_hyp_46074, hcoeff, h_step_hyp_260⟩ := zmodDef_324 g M hM L F ρ h_lt_hyp_894 m
  have h_step_hyp_21404 : mvpolyPolyDef_400 hM m s τ σ ε = mvpolyPolyDef_400 hM m' s τ σ ε := by
    funext z
    simp only [mvpolyPolyDef_400, h_step_hyp_46074, hcoeff]
  have hc' : ∀ᵐ z, mvpolyPolyDef_400 hM m' s τ σ ε z = c := by rwa [← h_step_hyp_21404]
  rw [h_step_hyp_40020 g L _ m m' hle h_step_hyp_46074 hcoeff s]
  obtain ⟨U, X, H, hU, h_eq_hyp_6392, hX, hH, h_eq_hyp_8974, h_mem_hyp_2430, h_step_hyp_32032⟩ :=
    h_le_hyp_6798 g M hM L F ρ s τ σ ε m' h_step_hyp_58940 h_step_hyp_260
  have hτ : Siegel τ := h_step_hyp_58940.1
  set P := IsMatrixAbsMatrixExistsPred2 τ (M : ℝ) with h_step_hyp_50862
  have hA : MeasurableSet P := (h_step_hyp_56208 g τ M hτ).1
  have h_le_hyp_9500 : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [h_eq_hyp_8974, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have h_step_hyp_52350 : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [h_eq_hyp_6392, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem h_le_hyp_9500, ae_restrict_of_ae mvpoly_poly_tot_deg_le_lem_206] with u hu hpu
      rw [norm_eq_lem_384, hpu hu.1]
    calc m'.IsCoeffNormSumEqPred s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono h_mem_hyp_2430
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [h_step_hyp_52350]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have val_fld_4070 : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact mvpoly_poly_tot_deg_le_lem_206
    set S := (U ∩ P) \ N with hS
    have h_step_hyp_57186 : MeasurableSet S := h_le_hyp_9500.diff (measurableSet_toMeasurable _ _)
    have h_mem_hyp_1274 : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have h_mem_hyp_2866 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (h_mem_hyp_1274 u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((h_mem_hyp_2866 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h_mem_hyp_4368 : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [matrix_det_eq_of_diff_lem (h_mem_hyp_2866 u hu), Complex.normSq_eq_zero] at h0
      have hg := (h_mem_hyp_1274 u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have h_step_hyp_20102 : volume S = volume P := by
      rw [hS, measure_sdiff_null val_fld_4070, h_step_hyp_52350]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun h_step_hyp_57186 fun u hu => ?_
      rw [matrix_det_eq_of_diff_lem (h_mem_hyp_2866 u hu), norm_abs_eq_lem_16, (h_mem_hyp_1274 u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, h_step_hyp_20102]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          matrix_linear_mem_of_measurable_det_lem volume h_step_hyp_57186 hfd h_mem_hyp_4368 _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.IsCoeffNormSumEqPred s := lintegral_mono_ae h_step_hyp_32032

end Arithmetic2.AbelianHeights
