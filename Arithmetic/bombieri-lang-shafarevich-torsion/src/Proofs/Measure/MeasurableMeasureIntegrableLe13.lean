module

public import Proofs.Measure.MeasurableMeasureIntegrable43
public import Proofs.Measure.MeasureFilterEnnrealLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

private theorem measure_le_lem_5 (x : aux_sym_6440 L) : (fun a => val (x.step a) - if a ≤ 0 then aux_sym_127 L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then aux_sym_127 L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_lt_lem (x : aux_sym_6440 L) : Integrable fun a => val (x.step a) - if a < 0 then aux_sym_127 L else 0 := by
  refine Integrable.congr ?_ (measure_le_lem_5 x)
  simpa only [top_inf_eq, aux_sym_127] using integrable_le_lem_2 ⊤ x

theorem integral_lt_lem_2 (x : aux_sym_6440 L) : x.aux_sym_181 = ∫ a, (val (x.step a) - if a < 0 then aux_sym_127 L else 0) := by
  rw [← integral_congr_ae (measure_le_lem_5 x)]
  simpa only [top_inf_eq, aux_sym_127, aux_eq_lem_4087, aux_eq_lem_2372, one_mul] using integral_le_lem_47 ⊤ x

theorem aux_le_lem_7189 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) : x.aux_sym_181 ≤ y.aux_sym_181 := by
  rw [integral_eq_lem_109 x y, integral_eq_lem_87 x y]
  exact integral_mono_ae (integrable_lem_87 x y) (integrable_lem_50 x y) (aux_le_lem_3372 h)

theorem integrable_lem_73 (x y : aux_sym_6440 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => aux_sym_5520 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => aux_sym_5520 (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_lt_lem x).abs.add (integrable_lt_lem y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (aux_le_lem_9282 _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := aux_le_lem_5168 (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - aux_sym_127 L)
    rw [rel, aux_sym_127] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), aux_sym_10201 (x.step a ⊓ y.step a)]

theorem integral_dist_le_lem_6 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (aux_decl_825 x y) := isProbabilityMeasure_iff_real.2 (by rw [aux_eq_lem_11026, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (aux_decl_825 x y) := (aux_lem_11108 x y).sub (aux_lem_1879 x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (aux_decl_825 x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← aux_sym_4449] at var
  rw [← integral_eq_lem_107]
  calc ∫ p, max (p.1 - p.2) 0 ∂aux_decl_825 x y ≤ ∫ p, |p.1 - p.2| ∂aux_decl_825 x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuous_lem_199 (x : aux_sym_6440 L) {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_nhds_lem_297 x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.aux_decl_3) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.aux_decl_3.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← aux_eq_lem_3850, ← aux_eq_lem_3850, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using aux_sym_5520 (x.anti (le_of_lt hr))

theorem tendsto_nhds_lem_78 (y : aux_sym_6440 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := AuxStruct315.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact aux_sym_10201 _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, aux_sym_7861.val_bot] at lim

theorem of_sum_lem_3 {L' : Type*} [aux_sym_7861 L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → aux_sym_6440 L) :
    AuxNs639 fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have aux_sym_8596 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => aux_sym_5520 (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, aux_sym_7861.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, aux_sym_127 L' - val (f fun i => (y i).step a) ≤ ∑ i, (aux_sym_127 L - val ((y i).step a)) := fun a => by
    simpa only [top, aux_sym_127, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => aux_eq_lem_1841 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    aux_sym_7861.aux_eq_lem_10454 ?_, aux_sym_7861.aux_eq_lem_16269 ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_nhds_lem_297 (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := aux_sym_5520 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_nhds_lem_126 (y i)).const_sub (aux_sym_127 L)).const_sub (aux_sym_127 L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), aux_sym_5520 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => tendsto_nhds_lem_78 (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (aux_sym_5520 (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_fld)
      (measurable_id.mul aux_sym_8596).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (aux_sym_10201 _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_fld_2).neg
      (measurable_id.mul (aux_sym_8596.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (aux_sym_630 _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end aux_sym_6440
end aux_sym_4249
