module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory

private lemma norm_eq_lem_140 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem convex_measure_eq_lem_7036 : IsConvexMeasureEqPred154 := by
  intro h_step_hyp_56208 hCA h_le_hyp_6798 g M hM L _ F _ _ ρ s τ σ ε m c hτ hε det_exists_lem_30 hhom polynomial_rings_eq_lem_148 h_step_hyp_260 hc
  obtain ⟨U, X, H, hU, hX, hH, h_eq_hyp_8974, h_mem_hyp_2430⟩ :=
    h_le_hyp_6798 g M hM L F ρ s τ σ ε m hτ hε det_exists_lem_30 hhom polynomial_rings_eq_lem_148 h_step_hyp_260
  have hA : MeasurableSet (IsMatrixAbsMatrixExistsPred2 τ M) := (h_step_hyp_56208 g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ IsMatrixAbsMatrixExistsPred2 τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae h_eq_hyp_8974,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [norm_eq_lem_140, hd hu.1, hcu]
  calc m.IsCoeffNormSumEqPred s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ IsMatrixAbsMatrixExistsPred2 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono h_mem_hyp_2430
    _ ≤ ∫⁻ u in U ∩ IsMatrixAbsMatrixExistsPred2 τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (IsMatrixAbsMatrixExistsPred2 τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ IsMatrixAbsMatrixExistsPred2 τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ IsMatrixAbsMatrixExistsPred2 τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (IsMatrixAbsMatrixExistsPred2 τ M) :=
        by gcongr; exact Set.inter_subset_right

end Arithmetic2.AbelianHeights
