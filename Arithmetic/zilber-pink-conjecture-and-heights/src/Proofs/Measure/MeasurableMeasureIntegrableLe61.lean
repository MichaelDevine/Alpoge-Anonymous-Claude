module

public import Proofs.Measure.MeasureIntegrableIntegralLe41
public import Proofs.Measure.MeasurableMeasureIntegrable148

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_6193 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [aux_lem_27740]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem aux_eq_lem_2248 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.aux_sym_181 ≤ x.aux_sym_181) :
    x = y :=
  aux_eq_lem_3528 h hm

theorem aux_eq_lem_1030 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.aux_sym_181 ≤ x.aux_sym_181 + y.aux_sym_181) : x ⊞₂ y = z :=
  aux_eq_lem_2248 (aux_le_lem_1601 h) (by rw [aux_eq_lem_2289]; exact hm)

theorem eq_of_finset_lem_225 {x y z : aux_sym_6440 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine aux_eq_lem_1030 (fun a b => ?_) (by simp only [aux_eq_lem_2289]; linarith)
  rw [aux_lem_27740 x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [aux_lem_27740]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [aux_sym_7861.i_sup_eq_lem_11 (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((aux_le_lem_6193 y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem tendsto_nhds_lem_152 (y : aux_sym_6440 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, aux_sym_7861.val_bot] using aux_sym_7861.tendsto_nhds_lem_204 y.anti

theorem of_sum_lem_44 {L' J : Type*} [aux_sym_7861 L'] [Fintype J] (y : J → aux_sym_6440 L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, aux_sym_127 L - val (s a) ≤ ∑ j, (aux_sym_127 L' - val ((y j).step a))) : AuxNs639 s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => AuxStruct315.aux_sym_5520 (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine AuxStruct315.aux_eq_lem_1841 (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (tendsto_nhds_lem_297 (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [AuxStruct315.aux_sym_5520 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine aux_sym_7861.aux_eq_lem_10454 (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => aux_sym_127 L - ∑ j, (aux_sym_127 L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => aux_sym_7861.tendsto_nhds_lem_146 (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, aux_sym_6440.top] at h
      simpa [aux_sym_127] using (tendsto_const_nhds (x := aux_sym_127 L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := aux_sym_127 L')).sub (h j))
    · linarith [lo (-a), AuxStruct315.aux_sym_5520 (le_iSup s (-a))]
  · refine aux_sym_7861.aux_eq_lem_16269 (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => tendsto_nhds_lem_152 (y j)
    · exact (AuxStruct315.aux_sym_5520 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_fld)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (aux_sym_7861.aux_sym_10201 _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_fld_2.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (aux_sym_7861.aux_sym_630 _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem integral_le_lem_2 (x : aux_sym_6440 L) :
    x.aux_sym_181 = ∫ a, (val (x.step a) - if a ≤ 0 then aux_sym_127 L else 0) := by
  simpa only [aux_eq_lem_4633, top_inf_eq, aux_sym_127] using integral_le_lem_47 (⊤ : L) x

theorem aux_le_lem_4862 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) : |x.aux_sym_181| ≤ aux_sym_2804 x := by
  have h := aux_le_lem_2748 (aux_sym_294 (⊤ : L)) x
  rwa [aux_eq_lem_4633, (pow_eq_one_iff_of_nonneg (a := aux_sym_2804 (aux_sym_294 (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((aux_eq_lem_10643 ⊤).trans hm), one_mul] at h

end aux_sym_6440
end aux_sym_4249
