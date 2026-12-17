import Proofs.Measure.MeasureMvpolyTrace

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace aux_sym_5167.AuxNs6095

open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_8265)

variable {B : Type} [Fintype B]

private theorem aux_lem_866 (j : B → ℕ) (κ : ℝ) (β : B) :
    HasLaw (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => (ω β).1)
      (gaussianReal 0 ((j β + 1) * κ).toNNReal) (aux_sym_8265 j κ) := by
  refine ⟨(measurable_pi_apply β).fst.aemeasurable, ?_⟩
  have hmp := measurePreserving_eval
    (fun β : B => (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod
      (gaussianReal 0 ((j β + 1) * κ).toNNReal)) β
  have hcomp : (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => (ω β).1) =
      Prod.fst ∘ fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => ω β := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply β)]
  unfold aux_sym_8265
  rw [hmp.map_eq, Measure.map_fst_prod]
  simp

private theorem sum_mem_of_finset_lem_19 (j : B → ℕ) (κ : ℝ) (T : Finset B) :
    HasLaw (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => ∑ β ∈ T, (ω β).1)
      (gaussianReal 0 (∑ β ∈ T, ((j β + 1) * κ).toNNReal)) (aux_sym_8265 j κ) := by
  classical
  have h_step_16837 : IsProbabilityMeasure (aux_sym_8265 j κ) := by unfold aux_sym_8265; infer_instance
  have hind : iIndepFun (fun β (ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B) => (ω β).1) (aux_sym_8265 j κ) := by
    unfold aux_sym_8265
    exact iIndepFun_pi (X := fun _ (u : ℝ × ℝ) => u.1) fun _ => measurable_fst.aemeasurable
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (.of_forall fun _ => rfl)
  | insert β T hβ ih =>
    have hsum : (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => ∑ γ ∈ insert β T, (ω γ).1) =
        (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => (ω β).1) +
          fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => ∑ γ ∈ T, (ω γ).1 := by
      funext ω
      simp [Finset.sum_insert hβ]
    have hindep : IndepFun (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => (ω β).1)
        (fun ω : aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs34 B => ∑ γ ∈ T, (ω γ).1) (aux_sym_8265 j κ) := by
      have h := (hind.indepFun_finsetSum_of_notMem
        (fun γ => (measurable_pi_apply γ).fst) hβ).symm
      convert h using 1
      funext ω
      simp [Finset.sum_apply]
    have aux_sym_5060 := gaussianReal_add_gaussianReal_of_indepFun hindep (aux_lem_866 j κ β) ih
    rw [hsum, Finset.sum_insert hβ]
    refine ⟨by fun_prop, ?_⟩
    simpa using aux_sym_5060

private theorem le_of_nnreal_lem_97 {v : ℝ≥0} (aux_sym_6589 : v ≠ 0) (c w : ℝ) (hw : 0 ≤ w) :
    (gaussianReal 0 v).real (Set.Icc c (c + w)) ≤ (√(2 * Real.pi * v))⁻¹ * w := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ aux_sym_6589,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ => gaussianPDFReal_nonneg _ _ x)]
  have hbound : ∀ x ∈ Set.Icc c (c + w), ‖gaussianPDFReal 0 v x‖ ≤ (√(2 * Real.pi * v))⁻¹ := by
    intro x _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ x), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hbound
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  simpa using (le_abs_self _).trans h

theorem aux_lem_28151 : finsetSumDef_117 := by
  intro B _ j σ c w T hσ hw hT
  obtain ⟨β₀, hβ₀⟩ := hT
  set V : ℝ≥0 := ∑ β ∈ T, ((j β + 1) * σ ^ 2).toNNReal with h_step_49860
  have h_step_10905 : σ ^ 2 ≤ (V : ℝ) := by
    have h₁ : ((j β₀ + 1) * σ ^ 2).toNNReal ≤ V :=
      Finset.single_le_sum (f := fun β => ((j β + 1) * σ ^ 2).toNNReal)
        (fun _ _ => zero_le) hβ₀
    have h₂ : σ ^ 2 ≤ (((j β₀ + 1) * σ ^ 2).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith [sq_nonneg σ, (Nat.cast_nonneg (j β₀) : (0 : ℝ) ≤ j β₀)]
    exact h₂.trans (by exact_mod_cast h₁)
  have hV : V ≠ 0 := by
    intro h0
    have : σ ^ 2 ≤ 0 := by simpa [h0] using h_step_10905
    nlinarith [sq_pos_of_pos hσ]
  have h_step_25479 := (sum_mem_of_finset_lem_19 j (σ ^ 2) T).measureReal_eq
    (p := fun x => c ≤ x ∧ x ≤ c + w) measurableSet_Icc
  rw [h_step_25479]
  refine (le_of_nnreal_lem_97 hV c w hw).trans ?_
  have hsq : 5 / 2 * σ ≤ √(2 * Real.pi * V) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_gt_d2, sq_nonneg σ]
  have hpos : 0 < 5 / 2 * σ := by positivity
  have hinv : (√(2 * Real.pi * V))⁻¹ ≤ 2 / 5 / σ := by
    rw [show 2 / 5 / σ = (5 / 2 * σ)⁻¹ by field_simp]
    exact inv_anti₀ hpos hsq
  calc (√(2 * Real.pi * V))⁻¹ * w ≤ 2 / 5 / σ * w := mul_le_mul_of_nonneg_right hinv hw
    _ = 2 / 5 * w / σ := by ring

end aux_sym_5167.AuxNs6095
