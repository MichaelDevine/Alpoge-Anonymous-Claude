module
public import Proofs.Measure.MeasurableMeasureIntegralLe43
public import Proofs.Measure.MeasureIntegrableIntegralLe78

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs124.MeasurableMeasureNs68
open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def nnrealDef_91 (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => auxDef_5939 n fun _ => lo
  | 2 => auxDef_5939 n fun _ => hi

def nnrealDef_228 (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def nnrealDef_191 (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def integralPrimeNnrealDef_2 (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (aux_decl_156 p n a a + aux_decl_156 p n c c)
  | 1 => lo * aux_sym_9833.Cone.aux_sym_127 p n a
  | 2 => hi * aux_sym_9833.Cone.aux_sym_127 p n c + ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p

theorem measurable_lem_43 : MeasurableSet (aux_decl_165 p) := by
  unfold aux_decl_165
  exact measurableSet_Ioo

theorem aux_sym_75 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_step_20863 : ∀ μ, f μ ≤ F) (h_step_47354 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (measureEnnrealDef p) := by
  haveI := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast h_step_20863 μ) (by exact_mod_cast h_step_47354 μ) (by positivity) (by positivity)

theorem integrable_lem_31 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_step_20863 : ∀ μ, f μ ≤ F) (h_step_47354 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ) (measureEnnrealDef p) :=
  aux_sym_75 (hf.indicator measurable_lem_43) (hg.indicator measurable_lem_43)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (h_step_20863 μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (h_step_47354 μ))

theorem log_le_of_measurable_nnreal_lem {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (h_step_20863 : ∀ μ, f μ ≤ F)
    (h_step_47354 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    integralPrimeNnrealDef p f g ≤ K * Real.log (hi / lo) := by
  haveI := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  unfold integralPrimeNnrealDef
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (measureEnnrealDef p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂measureEnnrealDef p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂measureEnnrealDef p :=
        integral_mono (aux_sym_75 hf hg h_step_20863 h_step_47354) hint fun μ => h μ
    _ = (measureEnnrealDef p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (aux_sym_9833.AuxNs5138.log_ennreal_le_lem_2 p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem log_le_lem_874 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem integrable_of_measurable_lem {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (measureEnnrealDef p) := by
  haveI := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem le_of_nnreal_lem_186 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) ≤ K := by
  have h_step_54627 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                         linarith
  have h_step_26881 : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, aux_sym_9833.aux_sym_23 p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, aux_sym_9833.aux_sym_23 p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := log_le_of_measurable_nnreal_lem (p := p) (hf.indicator measurable_lem_43) (hg.indicator measurable_lem_43) hcf hcg
    (K := K) K.2 h_step_54627 h_step_26881 (fun μ => by
      show (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : aux_sym_9833.aux_sym_23 p g μ = 0 := by
          unfold aux_sym_9833.aux_sym_23
          by_cases hμ : μ ∈ aux_decl_165 p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (aux_sym_9833.aux_sym_23 p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := log_le_lem_874 h_step_54627 h_step_26881 hhi
  calc integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem of_nnreal_lem_89 (σ : ℝ≥0) (m : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((σ • a + σ • c) m)) (aux_sym_9833.aux_sym_23 p (c m)) +
            integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((σ • c) m + (σ • (a - c)) m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      σ * (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m)) (aux_sym_9833.aux_sym_23 p (a m)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c m)) (aux_sym_9833.aux_sym_23 p (c m))) := by
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  have aux_sym_9440 := ha.1 m
  have aux_sym_9701 := hc.1 m
  have aux_sym_8407 : ∀ μ, (σ • a + σ • c) m μ ≤ σ * aux_sym_7615 + σ * aux_sym_7990 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (h_step_37978 m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have aux_sym_6691 : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * aux_sym_7990 + σ * aux_sym_7615 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (h_step_37978 m μ)) zero_le)
  have aux_sym_7635 : Integrable (fun μ => (aux_sym_9833.aux_sym_23 p ((σ • a + σ • c) m) μ : ℝ) * aux_sym_9833.aux_sym_23 p (c m) μ) (measureEnnrealDef p) :=
    integrable_lem_31 (p := p) ((aux_sym_9440.const_smul σ).add (aux_sym_9701.const_smul σ)) aux_sym_9701 aux_sym_8407 (hBc m)
  have aux_sym_4725 : Integrable (fun μ => (aux_sym_9833.aux_sym_23 p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * aux_sym_9833.aux_sym_23 p (a m - c m) μ)
      (measureEnnrealDef p) :=
    integrable_lem_31 (p := p) ((aux_sym_9701.const_smul σ).add ((aux_sym_9440.sub aux_sym_9701).const_smul σ)) (aux_sym_9440.sub aux_sym_9701) aux_sym_6691
    (fun μ => tsub_le_self.trans (h_step_37978 m μ))
  have aux_sym_5959 := integrable_lem_31 (p := p) aux_sym_9440 aux_sym_9440 (h_step_37978 m) (h_step_37978 m)
  have aux_sym_6145 := integrable_lem_31 (p := p) aux_sym_9701 aux_sym_9701 (hBc m) (hBc m)
  unfold integralPrimeNnrealDef
  rw [← integral_add aux_sym_7635 aux_sym_4725, ← integral_add aux_sym_5959 aux_sym_6145, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · have hca := (hac m μ hμ).1
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem of_nnreal_lem_183 {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ => lo)) (aux_sym_9833.aux_sym_23 p (c m)) +
            integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min lo μ.toNNReal)) (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      lo * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a m)) := by
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  have aux_sym_9440 := ha.1 m
  have aux_sym_9701 := hc.1 m
  have aux_sym_7635 := integrable_lem_31 (p := p) (measurable_const (a := lo)) aux_sym_9701 (fun _ => le_rfl) (hBc m)
  have aux_sym_4725 := integrable_lem_31 (p := p) (measurable_const.min measurable_real_toNNReal) (aux_sym_9440.sub aux_sym_9701)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (h_step_37978 m μ))
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  rw [← integral_add aux_sym_7635 aux_sym_4725, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · have hca := (hac m μ hμ).1
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have aux_sym_2099 : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [aux_sym_2099, NNReal.coe_sub hca]
      ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem integral_of_nnreal_lem_5 {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun _ => hi)) (aux_sym_9833.aux_sym_23 p (c m)) +
            integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min hi μ.toNNReal)) (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      hi * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (c m)) + ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p := by
  obtain ⟨aux_sym_7615, h_step_37978⟩ := ha.2.1
  obtain ⟨aux_sym_7990, hBc⟩ := hc.2.1
  have aux_sym_9440 := ha.1 m
  have aux_sym_9701 := hc.1 m
  have aux_sym_7635 := integrable_lem_31 (p := p) (measurable_const (a := hi)) aux_sym_9701 (fun _ => le_rfl) (hBc m)
  have aux_sym_4725 := integrable_lem_31 (p := p) (measurable_const.min measurable_real_toNNReal) (aux_sym_9440.sub aux_sym_9701)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (h_step_37978 m μ))
  have aux_sym_5959 : Integrable (fun μ => (hi : ℝ) * aux_sym_9833.aux_sym_23 p (c m) μ) (measureEnnrealDef p) :=
    (integrable_of_measurable_lem (aux_sym_9701.indicator measurable_lem_43).coe_nnreal_real aux_sym_7990 fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have aux_sym_6145 : Integrable ((aux_decl_165 p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (measureEnnrealDef p) := by
    refine integrable_of_measurable_lem ((((aux_sym_9440.coe_nnreal_real).sub aux_sym_9701.coe_nnreal_real).mul measurable_id).indicator
      measurable_lem_43) ((aux_sym_7615 + aux_sym_7990) * p) fun μ => ?_
    by_cases hμ : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold aux_decl_165 at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ aux_sym_7615 + aux_sym_7990 := by
        rw [abs_le]
        have := h_step_37978 m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ aux_sym_7615 by exact_mod_cast h_step_37978 m μ), (show (c m μ : ℝ) ≤ aux_sym_7990 by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator measurable_lem_43]
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  rw [← integral_add aux_sym_7635 aux_sym_4725, ← integral_const_mul, ← integral_add aux_sym_5959 aux_sym_6145]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold aux_decl_165 at h
        exact h
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have aux_sym_2099 : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [aux_sym_2099, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc aux_sym_4153 hlo hlh hhi hsupp in
theorem le_of_measurable_nnreal_lem_2 {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p (a m - c m)) ≤ K :=
  le_of_nnreal_lem_186 (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (aux_sym_4153 m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc aux_sym_4153 hlo hlh hhi hsupp in
theorem aux_le_lem_10314 : aux_decl_156 p n (a - c) (a - c) ≤ n := by
  unfold aux_decl_156
  calc ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((a - c) i)) (aux_sym_9833.aux_sym_23 p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := le_of_measurable_nnreal_lem_2 (p := p) ha hc aux_sym_4153 hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (aux_sym_4153 i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem measurable_lem_55 (j : Fin 3) (m : ℕ) : Measurable (nnrealDef_191 σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include aux_sym_4153 hσ hlh in
theorem aux_le_lem_8834 (j : Fin 3) (m : ℕ) (μ : ℝ) : nnrealDef_191 σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (aux_sym_4153 m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc aux_sym_4153 hσ hlo hlh hhi hsupp in
theorem finset_sum_le_lem_138 (j : Fin 3) :
    ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_191 σ lo hi a c j m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_191 σ lo hi a c j m)) (aux_sym_9833.aux_sym_23 p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          le_of_measurable_nnreal_lem_2 (p := p) ha hc aux_sym_4153 hlo hlh hhi hsupp (measurable_lem_55 ha hc j m) (aux_le_lem_8834 aux_sym_4153 hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem finset_sum_mem_lem_71 (j : Fin 3) :
    aux_decl_156 p n (nnrealDef_91 n σ lo hi a j + nnrealDef_228 σ c j) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_228 σ c j m + nnrealDef_191 σ lo hi a c j m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      integralPrimeNnrealDef_2 p n σ lo hi a c j := by
  fin_cases j
  · show aux_decl_156 p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((σ • c) m + (σ • (a - c)) m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      σ * (aux_decl_156 p n a a + aux_decl_156 p n c c)
    unfold aux_decl_156
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => of_nnreal_lem_89 ha hc hac σ m
  · show aux_decl_156 p n (auxDef_5939 n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (aux_sym_9833.aux_sym_23 p (a m - c m)) = lo * aux_sym_9833.Cone.aux_sym_127 p n a
    unfold aux_decl_156 aux_sym_9833.Cone.aux_sym_127
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (auxDef_5939 n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [auxDef_5939, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact of_nnreal_lem_183 ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show aux_decl_156 p n (auxDef_5939 n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (aux_sym_9833.aux_sym_23 p (a m - c m)) =
      hi * aux_sym_9833.Cone.aux_sym_127 p n c + ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p
    unfold aux_decl_156 aux_sym_9833.Cone.aux_sym_127
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (auxDef_5939 n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [auxDef_5939, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact integral_of_nnreal_lem_5 ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp in
theorem finset_sum_le_lem_15 (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    integralPrimeNnrealDef_2 p n σ lo hi a c j - ε * (n * hi) ≤
      aux_decl_156 p n (nnrealDef_91 n σ lo hi a j + nnrealDef_228 σ c j) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_228 σ c j m + nnrealDef_191 σ lo hi a c j m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_191 σ lo hi a c j m)) (aux_sym_9833.aux_sym_23 p (a m - c m)) := by
  rw [finset_sum_mem_lem_71 ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (finset_sum_le_lem_138 ha hc aux_sym_4153 hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end aux_sym_10207.AuxNs124.MeasurableMeasureNs68
