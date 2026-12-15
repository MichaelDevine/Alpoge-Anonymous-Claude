import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

section
open Hyperbolic
open scoped ContDiff

theorem norm_sum_eq_lem_26 (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (matrixNormSumDef : Space2 m → ℝ) := by
  have h : (matrixNormSumDef : Space2 m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem deriv_log_le_lem_2 {m : ℕ} (w : Space2 m) : 0 ≤ matrixNormSumDef w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deriv_log_eq_lem_4 (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem deriv_log_eq_lem_8 (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [deriv_log_eq_lem_4]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem norm_le_lem_1126 {m : ℕ} (w u : Space2 m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ matrixNormSumDef w * matrixNormSumDef u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem deriv_log_norm_eq_lem_4 (hL : IsMatrixExistsPred148) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : Space2 n → Space2 m)
    (y : Space2 n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + matrixNormSumDef (g z))) y ∧ ∀ v,
      derivDef_60 (fun z => Real.log (δ + matrixNormSumDef (g z))) y v =
        matrixNormSumDef (fderiv ℂ g y v) / (δ + matrixNormSumDef (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + matrixNormSumDef (g y)) ^ 2 := by
  have hpos : ∀ w : Space2 m, δ + matrixNormSumDef w ≠ 0 := fun w => by
    have := deriv_log_le_lem_2 w
    exact ne_of_gt (by linarith)
  have h_norm_hyp_100 : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : Space2 m),
      ContDiffAt ℝ k (fun w : Space2 m => Real.log (δ + matrixNormSumDef w)) w := fun k w =>
    (contDiffAt_const.add (norm_sum_eq_lem_26 m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + matrixNormSumDef (g z))) =
      (fun w : Space2 m => Real.log (δ + matrixNormSumDef w)) ∘ g := rfl
  constructor
  · have h_eq_hyp_9244 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y h_eq_hyp_9244
  · intro v
    rw [hcomp, hL.2.1 (Space2 n) (Space2 m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (Space2 m) (fun t : ℝ => Real.log (δ + t)) matrixNormSumDef (g y) (fderiv ℂ g y v)
      ((norm_sum_eq_lem_26 m).contDiffAt) (h_norm_hyp_100 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : Space2 m => Real.log (δ + matrixNormSumDef w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ matrixNormSumDef := rfl
    rw [h5, h3, deriv_log_eq_lem_8 δ _ (hpos (g y)), deriv_log_eq_lem_4, h4.1, h4.2]
    ring

theorem log_le_lem_90 (hL : IsMatrixExistsPred148) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : Space2 n → ι → ℂ) (y : Space2 n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + matrixNormSumDef (G z))) y ∧
      ∀ v, 0 ≤ derivDef_60 (fun z => Real.log (δ + matrixNormSumDef (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : Space2 n → Space2 (Fintype.card ι) := fun z k => G z (e.symm k) with h_step_hyp_50890
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + matrixNormSumDef (G z))) = fun z => Real.log (δ + matrixNormSumDef (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [h_step_hyp_50890]
  rw [hsum]
  obtain ⟨h1, h2⟩ := deriv_log_norm_eq_lem_4 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := deriv_log_le_lem_2 (g y)
  have hU := deriv_log_le_lem_2 (fderiv ℂ g y v)
  have hcs := norm_le_lem_1126 (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + matrixNormSumDef (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + matrixNormSumDef (g y)) * matrixNormSumDef (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + matrixNormSumDef (g y))
      ≤ (δ + matrixNormSumDef (g y)) * matrixNormSumDef (fderiv ℂ g y v) * (δ + matrixNormSumDef (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = matrixNormSumDef (fderiv ℂ g y v) * (δ + matrixNormSumDef (g y)) ^ 2 := by ring

theorem deriv_log_norm_eq_lem_6 (hL : IsMatrixExistsPred148) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : Space2 n → ℂ)
    (y : Space2 n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      derivDef_60 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : Space2 n → Space2 1 := fun z _ => l z with h_step_hyp_50890
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, matrixNormSumDef (g z) = ‖l z‖ ^ 2 := fun z => by simp [matrixNormSumDef, h_step_hyp_50890]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + matrixNormSumDef (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := deriv_log_norm_eq_lem_4 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [matrixNormSumDef, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    h_step_hyp_50890, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem core_arithmetic_eq_lem_9240 : IsCoreArithmeticEqPred2028 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => log_le_lem_90 K.derivDef_60 δ hδ G y hG,
    fun l hl => deriv_log_norm_eq_lem_6 K.derivDef_60 δ hδ l y hl⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs144
