module
public import Proofs.Measure.MeasurableMeasureZmodLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem nnreal_i_inf_le_lem_2 {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem nnreal_i_inf_le_lem {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem aux_lem_19624 : IsFiniteMeasure (measureEnnrealDef p) := by
  constructor
  unfold measureEnnrealDef
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_of_measurable_lem_12 {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (measureEnnrealDef p) :=
  haveI := aux_lem_19624 (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem le_of_measurable_lem_3 {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (aux_sym_5513 : 0 ≤ δ')
    (h_step_52389 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (1 - δ') ≤ r / ((1 + δ') * lo) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ∧
      r / ((1 + δ') * lo) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤ r * integralPrimeNnrealDef_3 p (aux_sym_9676 U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (aux_sym_9676 U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (aux_sym_9676 U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(h_step_52389 hμ).1])]
      exact (h_step_52389 hμ).2
    · simp only [aux_sym_9676, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (aux_sym_9676 U μ : ℝ)) (measureEnnrealDef p) :=
    integrable_of_measurable_lem_12 hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (aux_sym_9676 U μ : ℝ) * aux_sym_9676 U μ) (measureEnnrealDef p) :=
    integrable_of_measurable_lem_12 (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (1 - δ') = ∫ μ, r * (aux_sym_9676 U μ : ℝ) * (1 - δ') ∂measureEnnrealDef p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) =
      ∫ μ, r / ((1 + δ') * lo) * ((aux_sym_9676 U μ : ℝ) * aux_sym_9676 U μ) ∂measureEnnrealDef p := by
    rw [integral_const_mul]
    rfl
  have aux_sym_7858 : r * integralPrimeNnrealDef_3 p (aux_sym_9676 U) = ∫ μ, r * (aux_sym_9676 U μ : ℝ) ∂measureEnnrealDef p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, aux_sym_7858]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      have h_step_1756 := (h_step_52389 hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      have h_step_1756 := (h_step_52389 hμ).1
      have h_step_23156 := (h_step_52389 hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h_step_23156 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

theorem le_of_zmod_lem_31 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo δ' : ℝ} (hlo : 0 < lo)
    (aux_sym_5513 : 0 ≤ δ') (h_step_52389 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (aux_sym_6589 : v ∉ N') {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {h_step_31073 : ℝ → ℝ≥0} (h_step_40490 : ∀ μ ∈ U, (h_step_31073 μ : ℝ) ≤ μ)
    (h_step_30987 : ∀ μ ∈ U, c m μ + h_step_31073 μ ≤ a m μ)
    (h_step_49295 : (∃ t : ℝ≥0, ∀ μ ∈ aux_decl_165 p, h_step_31073 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    aux_decl_156 p n (a + c) (auxDef_5939 m (aux_sym_9676 U)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9676 U) +
        ((⨅ μ : U, h_step_31073 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealFinsetDef S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, h_step_31073 μ with h_step_7004
  set hi : ℝ := (1 + δ') * lo with h_step_43435
  have hhi : 0 < hi := by positivity
  have h_step_26770 : lo ≤ hi := by nlinarith
  have h_step_52792 : (r : ℝ) ≤ hi := nnreal_i_inf_le_lem_2 hhi.le fun μ hμ => (h_step_40490 μ hμ).trans (h_step_52389 hμ).2
  have hℓ : 0 ≤ integralPrimeNnrealDef_3 p (aux_sym_9676 U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have h_step_32178 : 0 ≤ (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases h_step_49295 with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ aux_decl_165 p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := nnreal_i_inf_le_lem_2 (U := U) (f := h_step_31073) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have h_step_36781 : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (nnreal_i_inf_le_lem (f := h_step_31073) hμ)).trans (h_step_30987 μ hμ)
    refine le_trans ?_ (card_le_of_measurable_zmod_lem_5 S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF ha hc h_step_52792 hra h_step_36781)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact h_step_26770
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) aux_sym_5513,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key h_step_32178]
  · set θ : ℝ≥0 := r / hi.toNNReal with h_step_22209
    have h_step_5732 : (θ : ℝ) = r / hi := by
      rw [h_step_22209, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, h_step_5732, NNReal.coe_one, div_le_one hhi]
      exact h_step_52792
    have h_step_13206 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have h_step_1756 := (h_step_52389 hμ).1
      have h_step_23156 := (h_step_52389 hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_step_5732, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left h_step_23156 r.coe_nonneg
      exact h1.trans ((nnreal_i_inf_le_lem hμ).trans (le_tsub_of_add_le_left (h_step_30987 μ hμ)))
    refine le_trans ?_ (card_le_of_measurable_zmod_lem_3 S hW hU hUI hlo h_step_52389 hm hk hE aux_sym_6589 hF ha hc hint hθ h_step_13206)
    obtain ⟨hX1, hX2⟩ := le_of_measurable_lem_3 (p := p) hU hlo aux_sym_5513 h_step_52389 r.coe_nonneg
    rw [← h_step_43435, ← h_step_5732] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with h_step_23018
    have aux_sym_2568 : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * ((2 * n + 3) * δ') := mul_nonneg h_step_32178 (by positivity)
    have e : (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * F - (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * δ' * F ≤ (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg h_step_32178 aux_sym_5513) aux_sym_2568
      have h5 : (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * δ' ≤ (r : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_step_32178
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end aux_sym_9833.Cone.AuxNs2527
