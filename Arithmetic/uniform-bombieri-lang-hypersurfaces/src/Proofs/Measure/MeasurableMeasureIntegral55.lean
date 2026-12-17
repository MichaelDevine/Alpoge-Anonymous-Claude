import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs2473

def aux_decl_11 (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

lemma measurable_lem_104 (δ : ℝ) : MeasurableSet (aux_decl_11 δ) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma measure_lt_lem_4 (δ : ℝ) : volume (aux_decl_11 δ) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma aux_sym_1259 {δ : ℝ} {s : ℂ} : s ∈ aux_decl_11 δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [aux_decl_11, and_comm]

lemma integral_ennreal_lt_of_complex_lem_2 {δ M : ℝ} {v : ℂ → ℝ} (h : ∀ s ∈ aux_decl_11 δ, v s ≤ M) :
    ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (v s) < ⊤ := by
  calc ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (v s) ≤ ∫⁻ _ in aux_decl_11 δ, ENNReal.ofReal M :=
        setLIntegral_mono' (measurable_lem_104 δ) fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
    _ = ENNReal.ofReal M * volume (aux_decl_11 δ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_lem_4 δ)

lemma integral_ennreal_lt_of_complex_lem {δ K : ℝ} {u v : ℂ → ℝ} (hK : 0 ≤ K) (h : ∀ s ∈ aux_decl_11 δ, u s ≤ K * v s)
    (aux_sym_6589 : ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (v s) < ⊤) : ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (u s) < ⊤ := by
  have : ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (u s) ≤
      ENNReal.ofReal K * ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (v s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurable_lem_104 δ) fun s hs => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top aux_sym_6589)

lemma integral_norm_iff_lem {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (‖s‖ ^ y) < ⊤ ↔ -2 < y := by
  set f : ℝ → ℝ := (Ioo 0 δ).indicator fun t => t ^ y with h_step_21895
  have hmem : ∀ s : ℂ, ‖s‖ ∈ Ioo 0 δ ↔ s ∈ aux_decl_11 δ := by
    intro s; rw [aux_sym_1259, mem_Ioo, norm_pos_iff]
  have hf : ∀ s : ℂ, ENNReal.ofReal (f ‖s‖) =
      (aux_decl_11 δ).indicator (fun s : ℂ => ENNReal.ofReal (‖s‖ ^ y)) s := by
    intro s
    by_cases hs : s ∈ aux_decl_11 δ
    · rw [indicator_of_mem hs, h_step_21895, indicator_of_mem ((hmem s).2 hs)]
    · rw [indicator_of_notMem hs, h_step_21895, indicator_of_notMem (mt (hmem s).1 hs),
        ENNReal.ofReal_zero]
  have hfm : Measurable f := (measurable_id.pow_const y).indicator measurableSet_Ioo
  have aux_sym_706 : ∀ t, 0 ≤ f t := fun t => by
    rw [h_step_21895]; exact indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) t
  have h1 : ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (‖s‖ ^ y) = ∫⁻ s : ℂ, ENNReal.ofReal (f ‖s‖) := by
    rw [← lintegral_indicator (measurable_lem_104 δ)]
    exact lintegral_congr fun s => (hf s).symm
  rw [h1, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℂ => f ‖s‖) (hfm.comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun s => aux_sym_706 _),
    integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h2 : (fun t : ℝ => t ^ (2 - 1) • f t) = (Ioo 0 δ).indicator fun t => t ^ (y + 1) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · rw [indicator_of_mem ht, h_step_21895, indicator_of_mem ht, smul_eq_mul,
        Real.rpow_add_one ht.1.ne']
      norm_num; ring
    · rw [indicator_of_notMem ht, h_step_21895, indicator_of_notMem ht, smul_zero]
  rw [h2, integrableOn_iff_integrable_of_support_subset, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  · constructor <;> intro h <;> linarith
  · intro t ht
    by_contra h'
    exact ht (indicator_of_notMem (fun h'' => h' h''.1) _)

lemma aux_lem_7383 {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ1 : δ ≤ 1) (hδr : δ ≤ r / 2) :
    aux_decl_11 δ ⊆ complexNormDef_42 e (r / 2) := by
  intro s hs
  rw [aux_sym_1259] at hs
  refine ⟨hs.1, ?_⟩
  calc ‖s‖ ^ e ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (hs.2.le.trans hδ1) he.ne'
    _ < δ := hs.2
    _ ≤ r / 2 := hδr

lemma integral_ennreal_iff_of_complex_lem {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ r / 2) {v : ℂ → ℝ} (aux_sym_6589 : ContinuousOn v (complexNormDef_42 e r)) :
    ∫⁻ s in complexNormDef_42 e (r / 2), ENNReal.ofReal (v s) < ⊤ ↔
      ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (v s) < ⊤ := by
  have hsub := aux_lem_7383 he hδ1 hδr
  set K : Set ℂ := {s | δ ≤ ‖s‖ ∧ ‖s‖ ^ e ≤ r / 2} with h_step_23840
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_norm.pow e) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 1 (r / 2), fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases h : ‖s‖ ≤ 1
      · exact h.trans (le_max_left _ _)
      · push Not at h
        exact (le_self_pow₀ h.le he.ne').trans (hs.2.trans (le_max_right _ _))
  have h_step_23481 : K ⊆ complexNormDef_42 e r := fun s hs =>
    ⟨norm_pos_iff.1 (hδ.trans_le hs.1), hs.2.trans_lt (by linarith)⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (aux_sym_6589.mono h_step_23481)
  have hK : ∫⁻ s in K, ENNReal.ofReal (v s) < ⊤ := by
    calc ∫⁻ s in K, ENNReal.ofReal (v s) ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
          setLIntegral_mono' hKc.measurableSet fun s hs => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  constructor
  · intro h; exact (lintegral_mono_set hsub).trans_lt h
  · intro h
    have hcov : complexNormDef_42 e (r / 2) ⊆ aux_decl_11 δ ∪ K := by
      intro s hs
      by_cases h1 : ‖s‖ < δ
      · exact Or.inl (aux_sym_1259.2 ⟨hs.1, h1⟩)
      · exact Or.inr ⟨not_lt.1 h1, hs.2.le⟩
    calc ∫⁻ s in complexNormDef_42 e (r / 2), ENNReal.ofReal (v s)
        ≤ ∫⁻ s in aux_decl_11 δ ∪ K, ENNReal.ofReal (v s) := lintegral_mono_set hcov
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h, hK⟩

lemma deriv_norm_eq_of_complex_lem (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (complexOptionDef_17 β e) s‖ = e * ‖s‖ ^ complexOptionDef_10 β e := by
  cases β with
  | none =>
    have h : complexOptionDef_17 none e = fun s : ℂ => s ^ (-(e : ℤ)) := by
      funext s; simp [complexOptionDef_17, zpow_neg, zpow_natCast]
    rw [h, deriv_zpow, norm_mul, norm_zpow]
    simp [complexOptionDef_10]
    left; ring_nf
  | some b =>
    have h : complexOptionDef_17 (some b) e = fun s : ℂ => b + s ^ ((e : ℤ)) := by
      funext s; simp [complexOptionDef_17, zpow_natCast]
    rw [h, deriv_const_add, deriv_zpow, norm_mul, norm_zpow]
    simp [complexOptionDef_10]


def aux_sym_5586 (δ : ℝ) (w : ℂ → ℝ) (y : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ∈ aux_decl_11 δ, c * ‖s‖ ^ y ≤ w s ∧ w s ≤ C * ‖s‖ ^ y

lemma aux_sym_5586.mono {δ δ' y : ℝ} {w : ℂ → ℝ} (h : aux_sym_5586 δ w y) (hδ : δ' ≤ δ) : aux_sym_5586 δ' w y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => h s (by rw [aux_sym_1259] at hs ⊢; exact ⟨hs.1, hs.2.trans_le hδ⟩)⟩

lemma aux_sym_5586.congr {δ y : ℝ} {w w' : ℂ → ℝ} (h : aux_sym_5586 δ w y) (hw : ∀ s ∈ aux_decl_11 δ, w s = w' s) :
    aux_sym_5586 δ w' y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => hw s hs ▸ h s hs⟩

lemma aux_sym_5586.aux_lem_439 {δ y y' : ℝ} {w : ℂ → ℝ} (h : aux_sym_5586 δ w y) (hy : y = y') : aux_sym_5586 δ w y' := hy ▸ h

lemma aux_sym_5586.mul {δ y y' : ℝ} {w w' : ℂ → ℝ} (h : aux_sym_5586 δ w y) (h' : aux_sym_5586 δ w' y') :
    aux_sym_5586 δ (fun s => w s * w' s) (y + y') := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_nonneg hC hC', fun s hs => ?_⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (aux_sym_1259.1 hs).1
  have aux_sym_10818 := Real.rpow_pos_of_pos hs0 y
  have h_step_44054 := Real.rpow_pos_of_pos hs0 y'
  have a1 := h s hs
  have a2 := h' s hs
  have aux_sym_6643 : 0 ≤ w s := (by positivity : (0 : ℝ) ≤ c * ‖s‖ ^ y).trans a1.1
  have h_step_31896 : 0 ≤ w' s := (by positivity : (0 : ℝ) ≤ c' * ‖s‖ ^ y').trans a2.1
  rw [Real.rpow_add hs0]
  constructor
  · calc c * c' * (‖s‖ ^ y * ‖s‖ ^ y') = (c * ‖s‖ ^ y) * (c' * ‖s‖ ^ y') := by ring
      _ ≤ w s * w' s := mul_le_mul a1.1 a2.1 (by positivity) aux_sym_6643
  · calc w s * w' s ≤ (C * ‖s‖ ^ y) * (C' * ‖s‖ ^ y') := mul_le_mul a1.2 a2.2 h_step_31896 (by positivity)
      _ = C * C' * (‖s‖ ^ y * ‖s‖ ^ y') := by ring

lemma integral_ennreal_iff_of_complex_lem_2 {δ y : ℝ} (hδ : 0 < δ) {w : ℂ → ℝ} (h : aux_sym_5586 δ w y) :
    ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (w s) < ⊤ ↔ -2 < y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  rw [← integral_norm_iff_lem hδ y]
  constructor
  · intro hw
    refine integral_ennreal_lt_of_complex_lem (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    exact (h s hs).1
  · intro hp
    exact integral_ennreal_lt_of_complex_lem hC (fun s hs => (h s hs).2) hp

lemma integral_norm_iff_of_complex_lem {δ y : ℝ} {w : ℂ → ℝ} (F : ℂ → ℂ) (h : aux_sym_5586 δ w y) :
    ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (‖F s‖ ^ 2 * w s) < ⊤ ↔
      ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ y) < ⊤ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  constructor
  · intro hw
    refine integral_ennreal_lt_of_complex_lem (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    calc c * (‖F s‖ ^ 2 * ‖s‖ ^ y) = ‖F s‖ ^ 2 * (c * ‖s‖ ^ y) := by ring
      _ ≤ ‖F s‖ ^ 2 * w s := mul_le_mul_of_nonneg_left (h s hs).1 (by positivity)
  · intro hp
    refine integral_ennreal_lt_of_complex_lem hC (fun s hs => ?_) hp
    calc ‖F s‖ ^ 2 * w s ≤ ‖F s‖ ^ 2 * (C * ‖s‖ ^ y) :=
          mul_le_mul_of_nonneg_left (h s hs).2 (by positivity)
      _ = C * (‖F s‖ ^ 2 * ‖s‖ ^ y) := by ring

lemma norm_le_of_integral_complex_lem (l : AuxNs263) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (aux_decl_11 δ))
    (hL : ∫⁻ s in aux_decl_11 δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ aux_decl_11 δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : AuxStruct22 1, ξ ∈ ball (0 : AuxStruct22 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have h_step_10316 : ∀ ξ : AuxStruct22 1, ξ ∈ {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ aux_decl_11 δ := by
    intro ξ
    rw [aux_sym_1259, mem_ofPred_eq, hball, and_comm]
  have h_step_23906 : Differentiable ℂ (fun ξ : AuxStruct22 1 => ξ 0) := differentiable_apply 0
  have aux_sym_446 : ball (0 : AuxStruct22 1) δ ⊆ closure {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : AuxStruct22 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : AuxStruct22 1 => G (ξ 0))
      {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0} :=
    hG.comp h_step_23906.differentiableOn (fun ξ hξ => (h_step_10316 ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : AuxStruct22 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (aux_decl_11 δ)
    have h_step_10179 : {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' aux_decl_11 δ := by
      ext ξ
      exact h_step_10316 ξ
    rw [h_step_10179]
    exact key.trans_lt hL
  obtain ⟨g, hg, h_step_31969⟩ := l.aux_sym_4003 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    h_step_23906.differentiableOn aux_sym_446 hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, h_step_17449⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [aux_sym_1259] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : AuxStruct22 1) δ | ξ 0 ≠ 0} := by
    rw [h_step_10316, aux_sym_1259]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := h_step_31969 hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := h_step_17449 hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

lemma of_integral_complex_lem (l : AuxNs263) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (aux_decl_11 δ))
    (hL : ∫⁻ s in aux_decl_11 δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    complexEventuallyNhdsDef_3 F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (aux_decl_11 δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (aux_sym_1259.1 h).1 rfl))
  have h_step_52494 : ∫⁻ s in aux_decl_11 δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', aux_sym_5513, hM⟩ := norm_le_of_integral_complex_lem l hδ hG h_step_52494
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', aux_sym_5513, fun s hs hs0 => ?_⟩)⟩
  have h_step_52723 : s ≠ 0 := hs0
  have h_step_52516 : s ∈ aux_decl_11 δ' := aux_sym_1259.2 ⟨h_step_52723, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s h_step_52516
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N h_step_52723, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma norm_le_of_complex_lem_166 {F : ℂ → ℂ} {N : ℤ} (h : complexEventuallyNhdsDef_3 F N) :
    ∃ K δ' : ℝ, 0 < δ' ∧ ∀ s ∈ aux_decl_11 δ', ‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ', aux_sym_5513, h_step_53108⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c ^ 2, δ', aux_sym_5513, fun s hs => ?_⟩
  rw [aux_sym_1259] at hs
  have h1 : ‖F s‖ ≤ c * ‖s‖ ^ N := h_step_53108 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have h2 : ‖F s‖ ^ 2 ≤ (c * ‖s‖ ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) = c ^ 2 := by
    rw [mul_pow, ← zpow_natCast (‖s‖ ^ N), ← zpow_mul, mul_assoc, ← zpow_add₀ hs0,
      show N * ((2 : ℕ) : ℤ) + -2 * N = 0 by push_cast; ring, zpow_zero, mul_one]
  rw [Real.rpow_intCast]
  calc ‖F s‖ ^ 2 * ‖s‖ ^ (-2 * N) ≤ (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = c ^ 2 := h3


lemma deriv_norm_eq_of_complex_lem_2 (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (complexOptionDef_17 β e) s‖ ^ 2 = (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (complexOptionDef_10 β e : ℝ)) := by
  rw [deriv_norm_eq_of_complex_lem, mul_pow, ← Real.rpow_intCast,
    ← Real.rpow_natCast (‖s‖ ^ ((complexOptionDef_10 β e : ℤ) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

lemma deriv_norm_of_complex_lem (β : Option ℂ) {e : ℕ} (he : 0 < e) (δ : ℝ) :
    aux_sym_5586 δ (fun s => ‖deriv (complexOptionDef_17 β e) s‖ ^ 2) (2 * (complexOptionDef_10 β e : ℝ)) :=
  ⟨(e : ℝ) ^ 2, (e : ℝ) ^ 2, pow_pos (Nat.cast_pos.2 he) 2, by positivity, fun s _ => by
    dsimp only; rw [deriv_norm_eq_of_complex_lem_2]; exact ⟨le_rfl, le_rfl⟩⟩

lemma exp_exists_of_complex_lem {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : complexEventuallyNhdsDef_13 σ φ a) :
    ∃ δ > 0, aux_sym_5586 δ (fun s => Real.exp (φ (σ s))) (2 * a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ, h_step_53108⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨δ, hδ, Real.exp (-c), Real.exp c, Real.exp_pos _, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [aux_sym_1259] at hs
  have h1 := h_step_53108 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hx : Real.exp (a * Real.log (‖s‖ ^ 2)) = ‖s‖ ^ (2 * a) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs.1), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← hx, ← Real.exp_add, ← Real.exp_add]
  rw [abs_le] at h1
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [h1.1, h1.2]

lemma of_complex_lem_911 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : complexEventuallyNhdsDef_13 σ φ a) :
    complexEventuallyNhdsDef_13 σ (fun x => -φ x) (-a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun s hs => ?_⟩
  rw [← abs_neg]
  convert hs using 2
  ring

lemma norm_of_complex_option_lem (β : Option ℂ) (e : ℕ) (m : ℕ) :
    aux_sym_5586 1 (fun s => ((1 + ‖complexOptionDef_17 β e s‖ ^ 2) ^ m)⁻¹)
      (2 * (((β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ)) : ℝ)) := by
  cases β with
  | none =>
    refine ⟨(2 ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [aux_sym_1259] at hs
    have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs.1
    set Y := ‖complexOptionDef_17 none e s‖ ^ 2 with hY
    have h_step_20093 : Y = ((‖s‖ ^ e)⁻¹) ^ 2 := by
      rw [hY]; simp [complexOptionDef_17, norm_inv, norm_pow]
    have h_step_40752 : 1 ≤ Y := by
      rw [h_step_20093]
      have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.2.le
      have h2 : 1 ≤ (‖s‖ ^ e)⁻¹ := one_le_inv₀ (by positivity) |>.2 this
      nlinarith
    have aux_sym_5406 : ‖s‖ ^ (2 * (((none : Option ℂ).elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ) : ℝ)) =
        (Y ^ m)⁻¹ := by
      rw [h_step_20093]
      simp only [Option.elim]
      rw [show (2 : ℝ) * (((m : ℤ) * (e : ℤ) : ℤ) : ℝ) = ((2 * m * e : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, ← pow_mul, inv_pow, inv_inv, ← pow_mul]
      ring_nf
    rw [aux_sym_5406]
    have aux_sym_5173 : 0 < Y := by linarith
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    · rw [one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ aux_sym_5173.le (by linarith) m)
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [aux_sym_1259] at hs
    simp only [Option.elim, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hb : ‖complexOptionDef_17 (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [complexOptionDef_17, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs.2.le (n := e)]
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (complexOptionDef_17 (some b) e s)]) m)
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [norm_nonneg (complexOptionDef_17 (some b) e s)]))


lemma deriv_continuous_of_complex_lem (β : Option ℂ) (e : ℕ) (r : ℝ) :
    ContinuousOn (fun s => ‖deriv (complexOptionDef_17 β e) s‖ ^ 2) (complexNormDef_42 e r) := by
  refine ContinuousOn.congr (f := fun s => (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (complexOptionDef_10 β e : ℝ))) ?_
    fun s _ => deriv_norm_eq_of_complex_lem_2 β e s
  exact continuousOn_const.mul
    (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1))

lemma integral_deriv_iff_of_complex_lem_2 {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) (β : Option ℂ)
    {σ : ℂ → X} {φ : X → ℝ} (h_step_27194 : ContinuousOn (fun s => φ (σ s)) (complexNormDef_42 e r)) {a : ℝ}
    (ha : complexEventuallyNhdsDef_13 σ φ a) :
    ∫⁻ s in complexNormDef_42 e (r / 2), ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (complexOptionDef_17 β e) s‖ₑ ^ 2 < ⊤ ↔ -1 < a + complexOptionDef_10 β e := by
  set W : ℂ → ℝ := fun s => Real.exp (φ (σ s)) * ‖deriv (complexOptionDef_17 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (complexOptionDef_17 β e) s‖ₑ ^ 2 = ENNReal.ofReal (W s) := by
    intro s
    rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have h_step_16388 : ContinuousOn W (complexNormDef_42 e r) :=
    (Real.continuous_exp.comp_continuousOn h_step_27194).mul (deriv_continuous_of_complex_lem β e r)
  obtain ⟨δ0, aux_sym_6035, hc0⟩ := exp_exists_of_complex_lem ha
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min aux_sym_6035 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have h_step_37944 : aux_sym_5586 (min (min δ0 1) (r / 2)) W (2 * a + 2 * (complexOptionDef_10 β e : ℝ)) :=
    (hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul (deriv_norm_of_complex_lem β he _)
  exact (integral_ennreal_iff_of_complex_lem he hδ hδ1 hδr h_step_16388).trans ((integral_ennreal_iff_of_complex_lem_2 hδ h_step_37944).trans
    ⟨fun h => by linarith, fun h => by linarith⟩)

lemma integral_deriv_iff_of_complex_lem (l : AuxNs263) {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r)
    (β : Option ℂ) {σ : ℂ → X} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (complexNormDef_42 e r))
    {ψ : X → ℝ} (h_step_3450 : ContinuousOn (fun s => ψ (σ s)) (complexNormDef_42 e r)) {φ : X → ℝ} (m : ℕ)
    (hψ : ∀ s ∈ complexNormDef_42 e r, ψ (σ s) = φ (σ s) + m * Real.log (1 + ‖complexOptionDef_17 β e s‖ ^ 2))
    {a : ℤ} (ha : complexEventuallyNhdsDef_13 σ φ a) :
    ∫⁻ s in complexNormDef_42 e (r / 2), ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (complexOptionDef_17 β e) s‖ₑ ^ 2 < ⊤ ↔
      complexEventuallyNhdsDef_3 F (a - complexOptionDef_10 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0) := by
  set N : ℤ := a - complexOptionDef_10 β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 with hN
  set W : ℂ → ℝ := fun s => Real.exp (-ψ (σ s)) * ‖deriv (complexOptionDef_17 β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (complexOptionDef_17 β e) s‖ₑ ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2 * W s) := by
    intro s
    rw [hW, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have h_step_16388 : ContinuousOn (fun s => ‖F s‖ ^ 2 * W s) (complexNormDef_42 e r) :=
    (hF.continuousOn.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn h_step_3450.neg).mul (deriv_continuous_of_complex_lem β e r))
  obtain ⟨δ0, aux_sym_6035, hc0⟩ := exp_exists_of_complex_lem (of_complex_lem_911 ha)
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min aux_sym_6035 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → δ ≤ r / 2 → aux_decl_11 δ ⊆ complexNormDef_42 e r := fun h1 h2 s hs => by
    have := aux_lem_7383 he h1 h2 hs
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have h_step_37944 : aux_sym_5586 (min (min δ0 1) (r / 2)) W ((-2 * N : ℤ) : ℝ) := by
    have h3 := ((hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul
      ((norm_of_complex_option_lem β e m).mono hδ1)).mul (deriv_norm_of_complex_lem β he (min (min δ0 1) (r / 2)))
    refine (h3.congr fun s hs => ?_).aux_lem_439 ?_
    · show Real.exp (-φ (σ s)) * ((1 + ‖complexOptionDef_17 β e s‖ ^ 2) ^ m)⁻¹ *
          ‖deriv (complexOptionDef_17 β e) s‖ ^ 2 = Real.exp (-ψ (σ s)) * ‖deriv (complexOptionDef_17 β e) s‖ ^ 2
      rw [hψ s (hsub hδ1 hδr hs), neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _),
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    · rw [hN]
      push_cast
      ring
  constructor
  · intro h
    exact of_integral_complex_lem l hδ N (hF.mono (hsub hδ1 hδr))
      ((integral_norm_iff_of_complex_lem F h_step_37944).1 ((integral_ennreal_iff_of_complex_lem he hδ hδ1 hδr h_step_16388).1 h))
  · intro h
    obtain ⟨K, δ', aux_sym_5513, hK⟩ := norm_le_of_complex_lem_166 h
    have hm : 0 < min (min (min δ0 1) (r / 2)) δ' := lt_min hδ aux_sym_5513
    have hm1 : min (min (min δ0 1) (r / 2)) δ' ≤ 1 := (min_le_left _ _).trans hδ1
    have h_step_37784 : min (min (min δ0 1) (r / 2)) δ' ≤ r / 2 := (min_le_left _ _).trans hδr
    refine (integral_ennreal_iff_of_complex_lem he hm hm1 h_step_37784 h_step_16388).2 ((integral_norm_iff_of_complex_lem F (h_step_37944.mono (min_le_left _ _))).2
      (integral_ennreal_lt_of_complex_lem_2 fun s hs => hK s ?_))
    rw [aux_sym_1259] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

end AuxNs2473

theorem AuxNs2473 : auxDef_5130 := by
  intro l X _ C k β e σ r φ hC hE hφ
  obtain ⟨h_step_52819, -, -, -, -, -, h_step_42243⟩ := l.fld_1389 X C k β e σ r hC hE
  obtain ⟨hpc, -, -, -, -, hcont, -, -⟩ := l.aux_sym_8886 1 X C hC
  obtain ⟨hr, -, h_step_13132, -⟩ := hE
  have h_step_34771 : ∀ i, ContinuousOn (σ i) (complexNormDef_42 (e i) r) := fun i => (h_step_13132 i).2.2.1
  have h_step_19365 : ∀ i, MapsTo (σ i) (complexNormDef_42 (e i) r) C.Ω := fun i s hs => ((h_step_13132 i).2.2.2 s hs).1
  have hα : ContinuousOn C.α C.Ω := by
    have hn : Continuous fun v : AuxStruct22 1 => aux_sym_1914 v :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
    refine ContinuousOn.log (continuousOn_const.add (hn.comp_continuousOn hpc)) fun x _ => ?_
    have : 0 ≤ aux_sym_1914 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨fun a ha => ?_, fun a m ha => ?_⟩
  · have hg : ContinuousOn (fun x => Real.toNNReal (Real.exp (φ x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    refine (h_step_42243 _ hg).trans (forall_congr' fun i => ?_)
    exact AuxNs2473.integral_deriv_iff_of_complex_lem_2 (h_step_13132 i).1 hr (β i) (hφ.comp (h_step_34771 i) (h_step_19365 i)) (ha i)
  · ext f
    simp only [aux_sym_2191.aux_decl_76, aux_sym_2191.aux_decl_58, complexOptionDef_12, mem_ofPred_eq]
    refine and_congr_right fun hf => and_congr_right fun _ => ?_
    have hfc : ContinuousOn f C.Ω := hcont f hf
    have h_step_20513 : ContinuousOn (φ + (m : ℝ) • C.α) C.Ω := hφ.add (continuousOn_const.smul hα)
    have hg : ContinuousOn (fun x => Real.toNNReal (‖f x‖ ^ 2 *
        Real.exp (-(φ + (m : ℝ) • C.α) x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn
        ((hfc.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn h_step_20513.neg))
    have h_step_47120 : C.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(φ + (m : ℝ) • C.α) x))) =
        C.aux_sym_127 (fun x => ((Real.toNNReal (‖f x‖ ^ 2 *
          Real.exp (-(φ + (m : ℝ) • C.α) x)) : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [h_step_47120]
    refine (h_step_42243 _ hg).trans (forall_congr' fun i => ?_)
    refine AuxNs2473.integral_deriv_iff_of_complex_lem (σ := σ i) (ψ := φ + (m : ℝ) • C.α) (φ := φ) l
      (h_step_13132 i).1 hr (β i)
      (h_step_52819 f i hf) (h_step_20513.comp (h_step_34771 i) (h_step_19365 i)) m
      (fun s hs => ?_) (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_2191.α, aux_sym_1914, Fin.sum_univ_one,
      ((h_step_13132 i).2.2.2 s hs).2]

end aux_sym_5167.aux_sym_7962.AuxNs20
