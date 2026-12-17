module

public import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6650
variable {L : Type*} [aux_sym_7861 L]

section eventuallyFilterDistDef
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_nhds_of_measurable_lem_2 {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top ρ _⟩)

theorem tendsto_nhds_lem_43 (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) = Ici a := by
    ext x
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun hx => not_lt.1 fun hlt => ?_,
      fun hx n => (sub_le_self a Nat.one_div_pos_of_nat.le).trans hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    linarith [hx n]
  have h := tendsto_nhds_of_measurable_lem_2 (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  rwa [e] at h

theorem tendsto_nhds_lem_100 : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (exists_nat_gt x).elim fun n hn => (mem_iInter.1 hx n).not_gt hn
  have h := tendsto_nhds_of_measurable_lem_2 (ρ := ρ) (fun _ => measurableSet_Ici) fun m n hmn =>
    Ici_subset_Ici.2 (Nat.cast_le.2 hmn)
  rwa [e, measureReal_empty] at h

theorem tendsto_nhds_lem_192 :
    Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) :=
  (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp <| (tendsto_measure_Ici_atBot ρ).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private theorem integrable_le_lem_4 (h : MemLp (fun a : ℝ => a) 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ |a|}) (Ioi 0) := by
  have fin : ∫⁻ a, ENNReal.ofReal (|a| ^ (2 : ℝ)) ∂ρ ≠ ∞ := by
    simpa only [Real.rpow_two, sq_abs] using h.integrable_sq.lintegral_lt_top.ne
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ρ (.of_forall fun a => abs_nonneg a)
    measurable_abs.aemeasurable two_pos] at fin
  have aux_sym_8596 : Measurable fun t => ρ {a | t ≤ |a|} :=
    Antitone.measurable fun s t hst => measure_mono fun a (ha : t ≤ |a|) => hst.trans ha
  refine (integrable_toReal_of_lintegral_ne_top (aux_sym_8596.mul (by fun_prop)).aemeasurable
    fun h' => fin (ENNReal.mul_eq_top.2 (.inl ⟨by simp, h'⟩))).congr
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
  norm_num [ENNReal.toReal_mul, measureReal_def, ht.le, mul_comm]
end eventuallyFilterDistDef

private theorem integrable_lem_48 {v : ℝ → ℝ} (h : IntegrableOn (fun t => v (-t)) (Ioi 0)) :
    IntegrableOn v (Iio 0) := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  exact h

theorem of_measure_lem_2 {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (aux_sym_6589 : ∀ a, val (s a) = ρ.real (Ici a))
    (hm : aux_sym_127 L = ρ.real univ) :
    AuxNs639 s := by
  have hmeas : Measurable fun a => val (s a) :=
    Antitone.measurable fun a b hab => AuxStruct315.aux_sym_5520 (anti hab)
  have tail := integrable_le_lem_4 hρ
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine AuxStruct315.aux_eq_lem_1841 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [aux_sym_6589 a]
    exact ge_of_tendsto' (tendsto_nhds_lem_43 a) fun n => (AuxStruct315.aux_sym_5520
      (iInf₂_le (a - 1 / ((n : ℝ) + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))).trans (aux_sym_6589 _).le
  · refine aux_sym_7861.aux_eq_lem_10454 ?_
    rw [hm]
    exact le_of_tendsto' tendsto_nhds_lem_192 fun n =>
      (aux_sym_6589 _).symm.le.trans (AuxStruct315.aux_sym_5520 (le_iSup s _))
  · exact aux_sym_7861.aux_eq_lem_16269 (ge_of_tendsto' tendsto_nhds_lem_100 fun n =>
      (AuxStruct315.aux_sym_5520 (iInf_le s _)).trans (aux_sym_6589 _).le)
  ·
    refine Integrable.mono tail (measurable_id.mul hmeas).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [aux_sym_6589, norm_mul, norm_mul, Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono fun x (hx : a ≤ x) => hx.trans (le_abs_self x)) (norm_nonneg _)
  ·
    have hW : IntegrableOn (fun a => -a * ρ.real {x | -a ≤ |x|}) (Iio 0) :=
      integrable_lem_48 (by simpa only [neg_neg] using tail)
    refine Integrable.mono hW (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      (.of_forall fun a => ?_)
    rw [hm, aux_sym_6589, ← measureReal_compl measurableSet_Ici, norm_mul, norm_mul, norm_neg,
      Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : ¬ a ≤ x) =>
      (neg_le_neg (not_le.1 hx).le).trans (neg_le_abs x)) (norm_nonneg _)

private theorem aux_eq_lem_934 {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
  have := AuxStruct315.aux_sym_4634 (S ⊓ A) (S ⊓ B)
  rwa [(h.mono inf_le_right inf_le_right).eq_bot, aux_sym_7861.val_bot, add_zero] at this

theorem aux_le_lem_8746 {A B : L} (h : Disjoint A B) (S : L) :
    val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) :=
  (aux_eq_lem_934 h S).symm.le.trans
    (AuxStruct315.aux_sym_5520 (sup_le (inf_le_inf_left S le_sup_left) (inf_le_inf_left S le_sup_right)))

theorem aux_iff_lem_871 {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) :=
  ⟨fun e => (congrArg val e).le.trans (aux_eq_lem_934 h S).le, fun hle =>
    (AuxStruct315.aux_eq_lem_1841 (sup_le inf_le_left inf_le_left) (by rwa [aux_eq_lem_934 h S])).symm⟩

theorem aux_eq_lem_10423 {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B)
    (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [aux_iff_lem_871 h]
  have h_step_20546 := AuxStruct315.aux_le_lem_10552 A S T
  have aux_sym_678 := AuxStruct315.aux_le_lem_10552 B S T
  simp only [inf_comm A, inf_comm B] at h_step_20546 aux_sym_678
  linarith [(aux_iff_lem_871 h S).1 hS, (aux_iff_lem_871 h T).1 hT, aux_le_lem_8746 h (S ⊔ T),
    AuxStruct315.aux_sym_5520 (inf_le_left : (S ⊔ T) ⊓ (A ⊔ B) ≤ S ⊔ T), AuxStruct315.aux_sym_4634 S T]

end aux_sym_4249.AuxNs6650
