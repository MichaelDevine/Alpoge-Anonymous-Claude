module

public import Proofs.Measure.MeasureIntegrableIntegralLe24
public import Proofs.Measure.MeasureFilterDistEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

variable {x x' : aux_sym_6440 L}

theorem aux_iff_lem_1675 : aux_sym_9799 x x' ↔ ∀ᵐ p ∂aux_decl_825 x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : aux_sym_6440 L).aux_decl_3, a ∈ Icc (-0 : ℝ) 0 :=
      aux_mem_lem_935 (aux_eq_lem_12571 (by simp)) fun a ha => aux_eq_lem_3421 ha
    rw [← h, aux_eq_lem_12986] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine aux_iff_lem_479.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [integral_eq_lem_94, aux_eq_lem_12986, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem aux_eq_lem_16051 (h : aux_sym_9799 x x') : aux_decl_825 x x' = x.aux_decl_3.map fun a => (a, -a) := by
  rw [← aux_eq_lem_11641 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [aux_iff_lem_1675.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem aux_eq_lem_16570 (h : aux_sym_9799 x x') : x'.aux_decl_3 = x.aux_decl_3.map Neg.neg := by
  rw [← aux_eq_lem_6242 x x', aux_eq_lem_16051 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem aux_eq_lem_3383 (h : aux_sym_9799 x x') : x'.aux_sym_181 = -x.aux_sym_181 := by
  rw [aux_sym_181, aux_eq_lem_16570 h, integral_map (by fun_prop) (by fun_prop), integral_neg, aux_sym_181]

theorem aux_eq_lem_8604 (h : aux_sym_9799 x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.aux_decl_3.real (Icc a b) := by
  rw [← aux_eq_lem_1601, aux_eq_lem_16051 h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem aux_le_lem_10547 (h : aux_sym_9799 x x') (a : ℝ) : aux_sym_127 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.aux_decl_3.real (Iic a) := by
    rw [← aux_eq_lem_3850, aux_eq_lem_16570 h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.aux_decl_3) (Iio_subset_Iic_self (a := a))
  rw [aux_eq_lem_10225] at this
  linarith

theorem aux_eq_lem_11153 (h : aux_sym_9799 x x') {a b : ℝ} (hab : x.aux_decl_3 (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (by rw [aux_eq_lem_8604 h, Measure.real, hab, ENNReal.toReal_zero])

private theorem aux_eq_lem_15248 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← AuxStruct315.aux_sym_4634, h, aux_sym_7861.val_bot, add_zero]

theorem aux_lem_10401 (h : aux_sym_9799 x x') {a : ℝ} (ha : x.aux_decl_3 {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have aux_sym_2866 := aux_eq_lem_11153 h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq aux_sym_2866 (aux_sym_7861.aux_eq_lem_10454 (by rw [aux_eq_lem_15248 aux_sym_2866]; exact aux_le_lem_10547 h a))

theorem i_sup_mem_lem_3 (h : aux_sym_9799 x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have aux_sym_2866 : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    aux_eq_lem_11153 h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (aux_sym_7861.aux_eq_lem_10454 ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', aux_sym_7861.i_sup_eq_lem_11 dir]
    exact iSup_eq_bot.2 fun b => by simpa using aux_sym_2866 (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_tendsto_nhds_lem_16 (f := fun _ => aux_sym_127 L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_nhds_lem_297 x a).const_add _)
    have h₁ := aux_eq_lem_15248 (aux_sym_2866 c hc)
    have h₂ := aux_sym_5520 (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [aux_le_lem_10547 h c]

private theorem aux_le_lem_7052 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂aux_decl_825 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (aux_decl_825 x x').real (Ici a ×ˢ Ici b) = 0 := by rw [aux_eq_lem_1601, h.inf_eq_bot, aux_sym_7861.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (aux_decl_825 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := aux_decl_825 x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, aux_eq_lem_4120, aux_eq_lem_8665,
      ← aux_eq_lem_15248 h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, aux_eq_lem_11026, aux_sym_127, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem aux_lem_25392 {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : aux_sym_9799 x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine aux_iff_lem_1675.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => aux_le_lem_7052 (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem aux_lem_15066 (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hφ' : AuxNs1460 fun a => -φ (-a)) :
    aux_sym_9799 (comp φ hφ x) (comp _ hφ' x') := by
  have aux_sym_8596 : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [aux_iff_lem_1675, aux_eq_lem_11156, ae_map_iff aux_sym_8596.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [aux_iff_lem_1675.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem aux_eq_zero_lem_966 (x : aux_sym_6440 L) : ∀ᵐ a, x.aux_decl_3 {a} = 0 := by
  have count : {a | 0 < x.aux_decl_3 {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end aux_sym_4249.aux_sym_6440.AuxNs820
