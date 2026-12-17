import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

section
open AuxNs5459
open scoped ContDiff

theorem aux_lem_31403 (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (aux_sym_1914 : AuxStruct22 m → ℝ) := by
  have h : (aux_sym_1914 : AuxStruct22 m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem aux_le_lem_10041 {m : ℕ} (w : AuxStruct22 m) : 0 ≤ aux_sym_1914 w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deriv_log_eq_lem_2 (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem deriv_log_eq_lem_4 (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [deriv_log_eq_lem_2]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem norm_le_lem_300 {m : ℕ} (w u : AuxStruct22 m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ aux_sym_1914 w * aux_sym_1914 u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem complex_deriv_of_analytic_lem_8 (hL : matrixComplexAnalyticDef_2) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : AuxStruct22 n → AuxStruct22 m)
    (y : AuxStruct22 n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + aux_sym_1914 (g z))) y ∧ ∀ v,
      aux_sym_3547 (fun z => Real.log (δ + aux_sym_1914 (g z))) y v =
        aux_sym_1914 (fderiv ℂ g y v) / (δ + aux_sym_1914 (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + aux_sym_1914 (g y)) ^ 2 := by
  have hpos : ∀ w : AuxStruct22 m, δ + aux_sym_1914 w ≠ 0 := fun w => by
    have := aux_le_lem_10041 w
    exact ne_of_gt (by linarith)
  have h_step_34581 : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : AuxStruct22 m),
      ContDiffAt ℝ k (fun w : AuxStruct22 m => Real.log (δ + aux_sym_1914 w)) w := fun k w =>
    (contDiffAt_const.add (aux_lem_31403 m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + aux_sym_1914 (g z))) =
      (fun w : AuxStruct22 m => Real.log (δ + aux_sym_1914 w)) ∘ g := rfl
  constructor
  · have h_step_52882 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y h_step_52882
  · intro v
    rw [hcomp, hL.2.1 (AuxStruct22 n) (AuxStruct22 m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (AuxStruct22 m) (fun t : ℝ => Real.log (δ + t)) aux_sym_1914 (g y) (fderiv ℂ g y v)
      ((aux_lem_31403 m).contDiffAt) (h_step_34581 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : AuxStruct22 m => Real.log (δ + aux_sym_1914 w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ aux_sym_1914 := rfl
    rw [h5, h3, deriv_log_eq_lem_4 δ _ (hpos (g y)), deriv_log_eq_lem_2, h4.1, h4.2]
    ring

theorem log_le_of_complex_analytic_lem (hL : matrixComplexAnalyticDef_2) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : AuxStruct22 n → ι → ℂ) (y : AuxStruct22 n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + aux_sym_1914 (G z))) y ∧
      ∀ v, 0 ≤ aux_sym_3547 (fun z => Real.log (δ + aux_sym_1914 (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : AuxStruct22 n → AuxStruct22 (Fintype.card ι) := fun z k => G z (e.symm k) with h_step_45057
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + aux_sym_1914 (G z))) = fun z => Real.log (δ + aux_sym_1914 (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [h_step_45057]
  rw [hsum]
  obtain ⟨h1, h2⟩ := complex_deriv_of_analytic_lem_8 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := aux_le_lem_10041 (g y)
  have hU := aux_le_lem_10041 (fderiv ℂ g y v)
  have hcs := norm_le_lem_300 (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + aux_sym_1914 (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + aux_sym_1914 (g y)) * aux_sym_1914 (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + aux_sym_1914 (g y))
      ≤ (δ + aux_sym_1914 (g y)) * aux_sym_1914 (fderiv ℂ g y v) * (δ + aux_sym_1914 (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = aux_sym_1914 (fderiv ℂ g y v) * (δ + aux_sym_1914 (g y)) ^ 2 := by ring

theorem complex_deriv_of_analytic_lem_10 (hL : matrixComplexAnalyticDef_2) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : AuxStruct22 n → ℂ)
    (y : AuxStruct22 n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      aux_sym_3547 (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : AuxStruct22 n → AuxStruct22 1 := fun z _ => l z with h_step_45057
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, aux_sym_1914 (g z) = ‖l z‖ ^ 2 := fun z => by simp [aux_sym_1914, h_step_45057]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + aux_sym_1914 (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := complex_deriv_of_analytic_lem_8 hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [aux_sym_1914, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    h_step_45057, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem aux_lem_11954 : auxDef_9653 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => log_le_of_complex_analytic_lem K.aux_sym_3547 δ hδ G y hG,
    fun l hl => complex_deriv_of_analytic_lem_10 K.aux_sym_3547 δ hδ l y hl⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
