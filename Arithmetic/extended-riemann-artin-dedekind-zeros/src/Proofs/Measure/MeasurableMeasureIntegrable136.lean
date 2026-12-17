module

public import Proofs.Measure.MeasureIntegrableIntegralLe79
public import Proofs.Measure.MeasureIntegrableComplex2

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem integral_complex_lem_15 (D : AuxNs208 sh) (h_step_45126 : aux_sym_9833.AuxNs6334 sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        primeComplexLogDef_2 sh σ (1 / 2 + δ) pj * (aux_decl_489 T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have aux_sym_8526 : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), primeComplexLogDef_2 sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        primeComplexLogDef_2 sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold primeComplexLogDef_2
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have h_step_50880 : ∀ σ, Integrable (fun t : ℝ => complexSumDef_76 T F σ (c + t * I)) := fun σ =>
    aux_sym_10207.AuxNs3275.integrable_lem_17 hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖primeComplexLogDef_2 sh σ (2 + t * I) pj‖ =
      ‖primeComplexLogDef_2 sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have aux_sym_8919 : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← aux_sym_8526 σ pj t, ← aux_sym_8526 σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, aux_sym_8919,
      aux_sym_8919]
  obtain ⟨w, h_step_21501⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖primeComplexLogDef_2 sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [h_step_21501]
    exact summable_norm_iff.2 (D.aux_sym_10313 σ _ (by norm_num)).summable
  have h_step_53751 : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => primeComplexLogDef_2 sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => primeComplexLogDef_2 sh σ (2 + t * I) pj) = fun t : ℝ =>
        primeComplexLogDef_2 sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (aux_sym_8526 σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have h_step_29459 : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      complexSumDef_76 T F σ (c + t * I) * primeComplexLogDef_2 sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((h_step_50880 σ).norm.mul_const (w σ pj)).mono'
      ((h_step_50880 σ).aestronglyMeasurable.mul (h_step_53751 σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, h_step_21501])
  obtain ⟨aux_sym_6047, hFn⟩ : ∃ aux_sym_6047 : ℕ × ℕ → ℝ → ℂ, aux_sym_6047 = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, complexSumDef_76 T F σ (c + t * I) * primeComplexLogDef_2 sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have h_step_12102 : ∀ pj, Integrable (aux_sym_6047 pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => h_step_29459 σ pj
  have hbound : ∀ pj, ∫ t, ‖aux_sym_6047 pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖complexSumDef_76 T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖aux_sym_6047 pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖complexSumDef_76 T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (h_step_12102 pj).norm
            (integrable_finset_sum _ fun σ _ => (h_step_50880 σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, h_step_21501]
      _ = ∑ σ, (∫ t : ℝ, ‖complexSumDef_76 T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (h_step_50880 σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖aux_sym_6047 pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have h_step_8873 := hasSum_integral_of_summable_integral_norm h_step_12102 hsum
  have h_step_52917 : ∀ t : ℝ, ∑' pj, aux_sym_6047 pj t = ∑ σ, complexSumDef_76 T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.aux_sym_10313 σ (2 + t * I) (by norm_num)).mul_left
      (complexSumDef_76 T F σ (c + t * I))).tsum_eq
  have h_step_12338 : ∀ pj : ℕ × ℕ, ∑ σ : G, primeComplexLogDef_2 sh σ (1 / 2 + δ) pj *
      (aux_decl_489 T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, aux_sym_6047 pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => h_step_29459 σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc primeComplexLogDef_2 sh σ (1 / 2 + δ) pj * (aux_decl_489 T F σ (pj.2 * Real.log pj.1) : ℂ) =
          primeComplexLogDef_2 sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            complexSumDef_76 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_lem_7 hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, primeComplexLogDef_2 sh σ (1 / 2 + δ) pj *
            (complexSumDef_76 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            complexSumDef_76 T F σ (c + t * I) * primeComplexLogDef_2 sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← aux_sym_8526 σ pj t]
          ring
  have hfin := h_step_8873.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact h_step_12338 pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (h_step_52917 t).symm)

end aux_sym_10207.AuxNs4591
