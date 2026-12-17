module

public import Proofs.Measure.MeasureIntegrableIntegralEq55
public import Proofs.Measure.MeasurableMeasureIntegrableLe33

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem integral_sum_lem_2 (D : AuxNs208 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) :
    ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, complexSumDef_76 T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, complexSumDef_76 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have h_step_30822 : ∀ τ, Differentiable ℂ (integralComplexDef_5 T (F τ)) := by
    intro τ
    refine complex_deriv_of_measurable_lem hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (complexSumDef_76 T F σ) := by
    intro σ
    unfold complexSumDef_76
    have := h_step_30822
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z h_step_18726 _
    have h_step_42921 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have aux_sym_8036 : D.fn k z ≠ 0 := D.fld_1716 k z (by linarith)
      exact (((D.aux_sym_1562 k).analyticAt z).deriv.differentiableAt).div ((D.aux_sym_1562 k) z) aux_sym_8036
    rw [show f = fun s => ∑ σ : G, complexSumDef_76 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (complexSumDef_76 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (integrable_lem_75 D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => norm_le_of_measurable_lem hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨aux_sym_5538, -, aux_sym_7773⟩ := D.aux_lem_5742
  set aux_sym_1951 : ℝ := ∑ τ : G, |C τ| with aux_sym_10051
  have h_step_31440 : 0 ≤ aux_sym_1951 := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have h_step_48674 : ∀ τ, C τ ≤ aux_sym_1951 := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * aux_sym_1951 ^ 2 with hA
  set B : ℝ := |aux_sym_5538| / δ with hB
  set aux_sym_2428 : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with h_step_10688
  set K : ℝ := A * B * aux_sym_2428 with hK
  have aux_sym_7917 : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have h_step_20551 : ∀ τ, ‖integralComplexDef_5 T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ aux_sym_1951 / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_step_48674 τ) hu0.le
    have h_step_47151 : ∀ τ, ‖integralComplexDef_5 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ aux_sym_1951 / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (h_step_48674 τ) hu0.le
    have h_step_16059 : ∀ σ, ‖complexSumDef_76 T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold complexSumDef_76
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖integralComplexDef_5 T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              integralComplexDef_5 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, aux_sym_1951 / (|y| + 1) * (aux_sym_1951 / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (h_step_20551 _) (h_step_47151 _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have aux_sym_8919 : ((x : ℂ) + y * I).re = x := by simp
    have aux_sym_6739 : ((x : ℂ) + y * I).im = y := by simp
    have h_step_46413 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have h_step_28299 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have h_step_42921 : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := aux_sym_7773 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [aux_sym_8919]; exact hx0)
        (by rw [aux_sym_8919]; linarith)
      rw [aux_sym_6739] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_5538) h_step_46413).trans
        (mul_le_mul_of_nonneg_left h_step_28299 (abs_nonneg aux_sym_5538))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖complexSumDef_76 T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (h_step_16059 σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h_step_42921 k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, h_step_10688, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := integral_eq_of_integrable_complex_lem (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε aux_sym_7917
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, complexSumDef_76 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have aux_sym_3783 : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, complexSumDef_76 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => aux_sym_3783 t)

end aux_sym_10207.AuxNs4591
