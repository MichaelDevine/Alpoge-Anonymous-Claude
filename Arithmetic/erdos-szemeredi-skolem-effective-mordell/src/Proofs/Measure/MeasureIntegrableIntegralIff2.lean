module

public import Proofs.Measure.MeasurableMeasureFilterIff

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

variable {x x' : aux_sym_6440 L}

theorem aux_sym_6701 (h : aux_sym_9799 x x') (z : aux_sym_6440 L) : AuxNs5301 x x' z ↔ aux_sym_6129 z x + aux_sym_6129 z x' = 0 := by
  have split : ∀ a, (aux_sym_6129 (aux_sym_294 (z.step a)) x - if a ≤ 0 then x.aux_sym_181 else 0) +
      (aux_sym_6129 (aux_sym_294 (z.step a)) x' - if a ≤ 0 then x'.aux_sym_181 else 0) =
      aux_sym_6129 (aux_sym_294 (z.step a)) x + aux_sym_6129 (aux_sym_294 (z.step a)) x' := fun a => by
    rw [aux_eq_lem_3383 h]
    split_ifs <;> ring
  have int : Integrable fun a => aux_sym_6129 (aux_sym_294 (z.step a)) x + aux_sym_6129 (aux_sym_294 (z.step a)) x' :=
    ((integrable_le_lem_5 z x).add (integrable_le_lem_5 z x')).congr (.of_forall split)
  have aux_sym_8705 : aux_sym_6129 z x + aux_sym_6129 z x' = ∫ a, (aux_sym_6129 (aux_sym_294 (z.step a)) x + aux_sym_6129 (aux_sym_294 (z.step a)) x') := by
    rw [integral_lem_11 z x, integral_lem_11 z x', ← integral_add (integrable_le_lem_5 z x) (integrable_le_lem_5 z x')]
    simp only [split]
  rw [aux_sym_8705]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := measure_of_integrable_integral_lem int (integrable_zero ..) (.of_forall fun a => aux_le_lem_7342 h _) (by simp [e])
  exact eq_of_measure_tendsto_lem ae ((tendsto_nhds_lem_294 z x a).add (tendsto_nhds_lem_294 z x' a))
    tendsto_const_nhds

private theorem aux_lem_3619 (x x' : aux_sym_6440 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_le_lem_2 S x
  have aux_sym_3811 := (integrable_le_lem_2 S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add aux_sym_3811).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int aux_sym_3811, integral_le_lem_47, integral_le_lem_47,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem aux_eq_lem_15810 (h : aux_sym_9799 x x') (S : L) {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← AuxStruct315.aux_sym_4634, ← inf_inf_distrib_left, (aux_lem_10401 h ha).inf_eq_bot, inf_bot_eq, aux_sym_7861.val_bot, add_zero]

theorem aux_iff_lem_127 (h : aux_sym_9799 x x') (S : L) :
    AuxNs6352 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := aux_lem_3619 x x' S
  refine ⟨fun k a => ?_, fun k => (aux_le_lem_7342 h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [aux_eq_zero_lem_966 x] with b hb
    rw [← aux_eq_lem_15810 h S hb]
    exact sub_nonpos.2 (aux_sym_5520 (sup_le inf_le_left inf_le_left))
  have ae := measure_of_integrable_integral_lem int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_tendsto_nhds_lem_16 ?_ tendsto_const_nhds ((tendsto_nhds_lem_121 S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := aux_sym_5520 (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem aux_iff_lem_110 (h : aux_sym_9799 x x') (S : L) : AuxNs6352 x x' S ↔
    ∀ a, x.aux_decl_3 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (aux_le_lem_7342 h _).antisymm ?_⟩
  · refine (AuxStruct315.aux_eq_lem_1841 (sup_le inf_le_left inf_le_left) ?_).symm
    rw [aux_eq_lem_15810 h S ha]
    exact (aux_iff_lem_127 h S).1 k a
  · rw [(aux_lem_3619 x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [aux_eq_zero_lem_966 x] with a ha
    rw [← aux_eq_lem_15810 h S ha, ← k a ha, sub_self]
    rfl

theorem aux_lem_31950 (h : aux_sym_9799 x x') {S T : L} (hS : AuxNs6352 x x' S) (hT : AuxNs6352 x x' T) :
    AuxNs6352 x x' (S ⊔ T) ∧ AuxNs6352 x x' (S ⊓ T) := by
  have h₁ := aux_le_lem_735 x S T
  have h₂ := aux_le_lem_735 x' S T
  have h₃ := aux_le_lem_7342 h (aux_sym_294 (S ⊔ T))
  have h₄ := aux_le_lem_7342 h (aux_sym_294 (S ⊓ T))
  simp only [AuxNs6352] at *
  constructor <;> linarith

theorem aux_subset_lem_98 (h : aux_sym_9799 x x') : AuxNs6352 x x' ⊥ ∧ AuxNs6352 x x' ⊤ ∧
    SupClosed {S | AuxNs6352 x x' S} ∧ InfClosed {S | AuxNs6352 x x' S} ∧
    AuxStruct315.aux_decl_224 {S | AuxNs6352 x x' S} ⊆ {S | AuxNs6352 x x' S} := by
  refine ⟨by simp [AuxNs6352, aux_eq_zero_lem_892], by simp [AuxNs6352, aux_eq_lem_4633, aux_eq_lem_3383 h],
    fun _ hS _ hT => (aux_lem_31950 h hS hT).1, fun _ hS _ hT => (aux_lem_31950 h hS hT).2, fun S hS => ?_⟩
  refine (aux_lem_2706 x x').closure_subset (a := aux_sym_294 S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨aux_sym_294 T, hT, by rwa [dist_eq_lem_95, Real.sqrt_lt' hε]⟩

private theorem aux_le_lem_7117 (h : aux_sym_9799 x x') {S A B : L} (hS : AuxNs6352 x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (aux_sym_5520 (inf_le_inf_left S hA)) _)
  refine le_of_tendsto_nhds_lem_16 (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_nhds_lem_121 S x t).add_const _)
  exact ((aux_iff_lem_127 h S).1 hS c).trans (add_le_add_right (aux_sym_5520 (inf_le_inf_left S (hB c hc))) _)

theorem aux_lem_24368 (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hφ' : AuxNs1460 fun a => -φ (-a))
    {S : L} (hS : AuxNs6352 x x' S) : AuxNs6352 (aux_sym_6440.comp φ hφ x) (aux_sym_6440.comp _ hφ' x') S := by
  refine (aux_iff_lem_127 (aux_lem_15066 h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (aux_sym_6440.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (aux_sym_6440.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (aux_sym_10201 _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (aux_sym_6440.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (aux_sym_10201 _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact aux_le_lem_7117 h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact aux_le_lem_7117 ((aux_sym_7494 _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end aux_sym_4249.aux_sym_6440.AuxNs820
