module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11
public import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {s s' : ℝ → L} {x y : aux_sym_6440 L}

structure AuxNs1718 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem AuxNs381.aux_sym_3831 {R : ℝ} (h : AuxNs381 x R) : AuxNs1718 x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem aux_lem_14077 (h : (range x.step).Finite) : AuxNs1718 x.step :=
  let ⟨_, hR⟩ := nnreal_exists_lem_5 h
  hR.aux_sym_3831

theorem AuxNs1718.aux_lem_15416 (h : AuxNs1718 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem AuxNs1718.aux_sym_60 (h : AuxNs1718 s) (c : ℝ) : AuxNs1718 fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem AuxNs1718.aux_decl_208 (h : AuxNs1718 s) (h' : AuxNs1718 s') : AuxNs1718 fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.aux_lem_15416
  obtain ⟨R', -, aux_sym_10273, -⟩ := h'.aux_lem_15416
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), aux_sym_10273 _ (min_le_right _ _), inf_idem]

theorem AuxNs1718.aux_decl_213 (h : AuxNs1718 s) (h' : AuxNs1718 s') : AuxNs1718 fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.aux_lem_15416
  obtain ⟨R', -, -, h_step_40604⟩ := h'.aux_lem_15416
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), h_step_40604 _ (le_max_right _ _), sup_idem]

def aux_sym_5807 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then aux_sym_127 L else 0

theorem AuxNs1718.integrable_lem_30 (h : AuxNs1718 s) : Integrable (aux_sym_5807 s) := by
  obtain ⟨R, hR, low, high⟩ := h.aux_lem_15416
  have h₁ : Antitone fun a => val (s a) := fun a b e => AuxStruct315.aux_sym_5520 (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then aux_sym_127 L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, aux_sym_7861.aux_sym_505, le_rfl]
  have int : IntegrableOn (aux_sym_5807 s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [aux_sym_5807, low a (not_le.1 h).le, ite_eq_left (by linarith), aux_sym_127, sub_self]
  · rw [aux_sym_5807, high a (not_le.1 h).le, ite_eq_right (by linarith), aux_sym_7861.val_bot, sub_self]

theorem aux_eq_lem_16015 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = aux_sym_5807 s a - aux_sym_5807 (fun a => s a ⊓ s' a) a := by
  rw [rel, aux_sym_5807, aux_sym_5807]; ring

theorem aux_eq_lem_15328 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = aux_sym_5807 (fun a => s a ⊔ s' a) a - aux_sym_5807 s' a := by
  rw [aux_eq_lem_12754, aux_sym_5807, aux_sym_5807]; ring

theorem AuxNs1718.integrable_lem_19 (h : AuxNs1718 s) (h' : AuxNs1718 s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [aux_eq_lem_16015 s s']
  exact h.integrable_lem_30.sub (h.aux_decl_208 h').integrable_lem_30

theorem AuxNs1718.integral_eq_lem_18 (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, aux_sym_5807 s a) - ∫ a, aux_sym_5807 (fun a => s a ⊓ s' a) a := by
  simp only [aux_eq_lem_16015 s s']
  exact integral_sub h.integrable_lem_30 (h.aux_decl_208 h').integrable_lem_30

theorem AuxNs1718.integral_eq_lem_34 (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, aux_sym_5807 (fun a => s a ⊔ s' a) a) - ∫ a, aux_sym_5807 s' a := by
  simp only [aux_eq_lem_15328 s s']
  exact integral_sub (h.aux_decl_213 h').integrable_lem_30 h'.integrable_lem_30

theorem aux_lem_2976 : AuxNs381 (0 : aux_sym_6440 L) 0 :=
  ⟨fun a ha => aux_eq_lem_12571 (by simpa using ha), fun _ ha => aux_eq_lem_3421 ha⟩

theorem integral_eq_zero_lem_3 : ∫ a, aux_sym_5807 (0 : aux_sym_6440 L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [aux_sym_5807, aux_sym_8603, ite_eq_left h.le, ite_eq_left h, aux_sym_127, sub_self, Pi.zero_apply]
  · rw [aux_sym_5807, aux_sym_8603, ite_eq_right h.not_ge, ite_eq_right h.not_gt, aux_sym_7861.val_bot, sub_self, Pi.zero_apply]

theorem AuxNs1718.aux_sym_5814 (h : AuxNs1718 x.step) : x.aux_sym_181 = ∫ a, aux_sym_5807 x.step a := by
  have h₀ : AuxNs1718 (0 : aux_sym_6440 L).step := aux_lem_2976.aux_sym_3831
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (aux_decl_825 x 0) := (integrable_lem_87 x 0).sub (integrable_lem_50 x 0)
  have pos := integral_eq_lem_107 x 0
  have neg := integral_eq_lem_107 0 x
  rw [aux_eq_lem_4314 x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_eq_lem_18 h,
    integral_eq_zero_lem_3] at neg
  rw [h.integral_eq_lem_18 h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂aux_decl_825 x 0 = x.aux_sym_181 := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_lem_87 x 0) (integrable_lem_50 x 0), ← integral_eq_lem_109, ← integral_eq_lem_87, aux_sym_8397, sub_zero]
  have aux_sym_3811 : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (aux_decl_825 x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part aux_sym_3811, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : aux_sym_6440 L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem AuxNs1718.integrable_lem_15 (hx : AuxNs1718 x.step) (hy : AuxNs1718 y.step) : IntegrableOn (aux_sym_3447 x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.aux_lem_15416
  obtain ⟨R', hR', aux_sym_10273, h_step_40604⟩ := hy.aux_lem_15416
  have aux_sym_4220 : AuxNs381 x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have aux_sym_10634 : AuxNs381 y (R + R') := ⟨fun a ha => aux_sym_10273 a (by linarith), fun a ha => h_step_40604 a (by linarith)⟩
  have anti : Antitone (aux_sym_3447 x y) := fun r r' e =>
    integral_mono (hx.integrable_lem_19 (hy.aux_sym_60 r')) (hx.integrable_lem_19 (hy.aux_sym_60 r)) fun a =>
      aux_le_lem_9646 _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * aux_sym_127 L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (aux_le_lem_9860 x y r)]
  refine indicator_le_lem_5 aux_sym_4220 aux_sym_10634 (fun a => ?_) hr
  rw [rel]
  linarith [aux_sym_7861.aux_sym_630 (x.step a), aux_sym_7861.aux_sym_10201 (x.step a ⊓ y.step a)]

theorem eventually_nhds_eq_lem_13 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => AuxStruct315.aux_sym_5520 (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact aux_eq_lem_1841 (x.anti h) e.ge
  · exact (aux_eq_lem_1841 (x.anti h) e.le).symm

theorem aux_lem_17952 : Dense {y : aux_sym_6440 L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := dist_lt_lem x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem aux_lem_3373 (hx : (range x.step).Finite) (c : ℝ) : (range (x.aux_sym_366 c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem aux_lem_573 : (range (0 : aux_sym_6440 L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [aux_sym_8603]; split_ifs <;> simp)

theorem of_nnreal_lem_266 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2]; exact aux_lem_573
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (aux_sym_10291 ht x a).symm⟩)

theorem aux_lem_28296 (c : ℝ) : Isometry fun x : aux_sym_6440 L => x.aux_sym_366 c :=
  Isometry.of_dist_eq fun x y => dist_eq_lem_94 x y c

theorem continuous_lem_94 : Continuous (aux_sym_181 : aux_sym_6440 L → ℝ) := by
  have e : (aux_sym_181 : aux_sym_6440 L → ℝ) = fun x => aux_sym_6129 (const 1) x := funext fun x => by rw [aux_eq_lem_2372, one_mul]
  rw [e]
  exact continuous_lem_125.comp (Continuous.prodMk_right _)

theorem aux_eq_zero_lem_1335 : (0 : aux_sym_6440 L).aux_sym_2728 = 0 := by rw [aux_sym_2728, aux_sym_8397, neg_zero, aux_eq_lem_6083]

theorem eq_of_nnreal_lem_268 (t : ℝ≥0) (x : aux_sym_6440 L) : (t • x).aux_sym_2728 = t • x.aux_sym_2728 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_zero_lem_1335]
  · ext a
    rw [aux_sym_2728, aux_sym_2728, aux_sym_3903, aux_sym_10291 ht, aux_sym_10291 ht, aux_sym_3903, aux_sym_1080]
    congr 1
    field_simp

end aux_sym_6440
end aux_sym_4249
