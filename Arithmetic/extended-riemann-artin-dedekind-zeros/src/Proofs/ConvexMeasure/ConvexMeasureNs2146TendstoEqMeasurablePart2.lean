module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2146
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section IsConvexMeasureEventuallyPred10
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_eq_of_measurable_lem_2 {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top ρ _⟩)

theorem tendsto_eq_lem_74 (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx => not_lt.1 fun hlt => ?_,
      fun hx n => (sub_le_self a Nat.one_div_pos_of_nat.le).trans hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hx n]
  have h := tendsto_eq_of_measurable_lem_2 (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  rwa [e] at h

theorem tendsto_eq_lem_190 : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (exists_nat_gt x).elim fun n hn => (mem_iInter.1 hx n).not_gt hn
  have h := tendsto_eq_of_measurable_lem_2 (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  rwa [e, measureReal_empty] at h

theorem tendsto_eq_lem_372 :
    Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp <| (tendsto_measure_Ici_atBot ρ).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private theorem integrable_abs_le_lem (h : MemLp (fun a : ℝ => a) 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ |a|}) (Ioi 0) := by
  have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
    simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a => abs_nonneg a)
    measurable_abs.aemeasurable two_pos] at fin
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun t => ρ {a | t ≤ |a|} :=
    Antitone.measurable fun s t hst => measure_mono fun a (ha : t ≤ |a|) => hst.trans ha
  refine (integrable_toReal_of_lintegral_ne_top (measurable_exp_eq_of_cont_lem_2.mul (by fun_prop)).aemeasurable
    fun h' => fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  norm_num [ENNReal.toReal_mul, measureReal_def, ht.le, mul_comm]
end IsConvexMeasureEventuallyPred10

private theorem integrable_prop_lem_6 {v : ℝ → ℝ} (h : IntegrableOn (fun t => v (-t)) (Ioi 0)) :
    IntegrableOn v (Iio 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact h

theorem convex_measure_prop_of_integrable_lem_2 {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (core_arithmetic_eq_lem_15176 : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : mass_2 L = ρ.real univ) :
    ConvexMeasureRingNs s := by
  have hmeas : Measurable fun a => val (s a) :=
    Antitone.measurable fun a b hab => ConvexMeasureNs2062.convex_measure_le_lem_2072 (anti hab)
  have tail := integrable_abs_le_lem hρ
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [core_arithmetic_eq_lem_15176 a]
    exact ge_of_tendsto' (tendsto_eq_lem_74 a) fun n => (ConvexMeasureNs2062.convex_measure_le_lem_2072
      (iInf₂_le (a - 1 / ((n : ℝ) + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))).trans (core_arithmetic_eq_lem_15176 _).le
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_
    rw [hm]
    exact le_of_tendsto' tendsto_eq_lem_372 fun n =>
      (core_arithmetic_eq_lem_15176 _).symm.le.trans (ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup s _))
  · exact CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (ge_of_tendsto' tendsto_eq_lem_190 fun n =>
      (ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le s _)).trans (core_arithmetic_eq_lem_15176 _).le)
  ·
    refine Integrable.mono tail (measurable_id.mul hmeas).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [core_arithmetic_eq_lem_15176, norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : a ≤ x) => hx.trans (le_abs_self x)) (norm_nonneg _)
  ·
    have hW : IntegrableOn (fun a => -a * ρ.real {x | -a ≤ |x|}) (Iio 0) :=
      integrable_prop_lem_6 (by simpa only [neg_neg] using tail)
    refine Integrable.mono hW (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [hm, core_arithmetic_eq_lem_15176, ← measureReal_compl measurableSet_Ici, norm_mul, norm_mul, norm_neg,
      Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : ¬ a ≤ x) =>
      (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)) (norm_nonneg _)

private theorem convex_measure_eq_of_disjoint_lem_4 {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S ⊓ A) (S ⊓ B)
  rwa [(h.mono inf_le_right inf_le_right).eq_bot, CoreArithmeticExtendNs4.val_bot, add_zero] at this

theorem convex_measure_le_of_disjoint_lem_12 {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) :=
  (convex_measure_eq_of_disjoint_lem_4 h S).symm.le.trans
    (ConvexMeasureNs2062.convex_measure_le_lem_2072 (sup_le (inf_le_inf_left S le_sup_left) (inf_le_inf_left S le_sup_right)))

theorem convex_measure_iff_of_measurable_lem {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) :=
  ⟨fun e => (congrArg val e).le.trans (convex_measure_eq_of_disjoint_lem_4 h S).le, fun hle =>
    (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le inf_le_left inf_le_left) (by rwa [convex_measure_eq_of_disjoint_lem_4 h S])).symm⟩

theorem convex_measure_eq_of_disjoint_lem_44 {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B)
    (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [convex_measure_iff_of_measurable_lem h]
  have h_eq_hyp_3618 := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 A S T
  have val_fld_168 := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 B S T
  simp only [inf_comm A, inf_comm B] at h_eq_hyp_3618 val_fld_168
  linarith [(convex_measure_iff_of_measurable_lem h S).1 hS, (convex_measure_iff_of_measurable_lem h T).1 hT, convex_measure_le_of_disjoint_lem_12 h (S ⊔ T),
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_left : (S ⊔ T) ⊓ (A ⊔ B) ≤ S ⊔ T), ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T]

end PlacedTensorLiouville.ConvexMeasureNs2146
