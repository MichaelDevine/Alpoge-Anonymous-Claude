module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private def core_arithmetic_prop_lem_2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem abs_le_lem_1736 (s : ℝ) :
    (core_arithmetic_prop_lem_2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |core_arithmetic_prop_lem_2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [core_arithmetic_prop_lem_2, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrable_integral_eq_lem_4 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integrable_integral_eq_lem_30 (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_measurable_integral_eq_lem (s : ℝ) : Integrable (core_arithmetic_prop_lem_2 s) := by
  rw [(abs_le_lem_1736 s).1]; exact (integrable_integral_eq_lem_4 _ _).sub (integrable_integral_eq_lem_4 _ _)

private theorem abs_integral_eq_lem_2 (s : ℝ) : ∫ a, core_arithmetic_prop_lem_2 s a = s := by
  rw [(abs_le_lem_1736 s).1, integral_sub (integrable_integral_eq_lem_4 _ _) (integrable_integral_eq_lem_4 _ _), integrable_integral_eq_lem_30,
    integrable_integral_eq_lem_30, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integrable_abs_integral_eq_lem_2 (s : ℝ) : ∫ a, |core_arithmetic_prop_lem_2 s a| = |s| := by
  simp only [(abs_le_lem_1736 s).2]
  rw [integral_add (integrable_integral_eq_lem_4 _ _) (integrable_integral_eq_lem_4 _ _), integrable_integral_eq_lem_30, integrable_integral_eq_lem_30, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_eq_lem_56 (x y : FilteredRingGrading L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => core_arithmetic_prop_lem_2 q.1.1 q.2 * q.1.2) ((complex_analytic_eq_lem_698 x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => core_arithmetic_prop_lem_2 q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (integrable_measurable_integral_eq_lem p.1).mul_const p.2, ?_⟩
  refine (integrable_eq_lem_28 x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integrable_abs_integral_eq_lem_2, abs_mul]

private theorem integral_le_lem_52 (x y : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) y - (if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) = ∫ p, core_arithmetic_prop_lem_2 p.1 a * p.2 ∂complex_analytic_eq_lem_698 x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (complex_analytic_eq_lem_698 x y) := by
    refine ((integrable_eq_lem_126 x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (complex_analytic_eq_lem_698 x y) := by
    split_ifs
    exacts [integrable_eq_lem_126 x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      core_arithmetic_prop_lem_2 p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold core_arithmetic_prop_lem_2; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, integral_le_lem_42, integrable_integral_eq_lem_28 x y]
  split_ifs <;> simp

theorem integrable_le_lem_10 (x y : FilteredRingGrading L) :
    Integrable fun a => tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0 :=
  (integrable_eq_lem_56 x y).integral_prod_right.congr (ae_of_all _ fun a => (integral_le_lem_52 x y a).symm)

theorem integrable_integral_le_lem_6 (x y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y = ∫ a, (tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := by
  calc tensorLiouvilleDef_126 x y = ∫ p, p.1 * p.2 ∂complex_analytic_eq_lem_698 x y := integral_eq_lem_164 x y
    _ = ∫ p, (∫ a, core_arithmetic_prop_lem_2 p.1 a * p.2) ∂complex_analytic_eq_lem_698 x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, abs_integral_eq_lem_2]
    _ = ∫ a, ∫ p, core_arithmetic_prop_lem_2 p.1 a * p.2 ∂complex_analytic_eq_lem_698 x y := integral_integral_swap (integrable_eq_lem_56 x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (integral_le_lem_52 x y a).symm)

theorem integrable_le_lem_4 (S : L) (x : FilteredRingGrading L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm] using integrable_le_lem_10 x (propIndicator S)

theorem integral_le_lem_134 (S : L) (x : FilteredRingGrading L) :
    tensorLiouvilleDef_126 (propIndicator S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [convex_measure_eq_lem_500, integrable_integral_le_lem_6]
  simp only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm]

theorem tendsto_lt_lem_4 (S T : L) : dist (propIndicator S) (propIndicator T) ^ 2 = ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  have h := convex_measure_eq_lem_1918 S T
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126] at h
  rw [ConvexMeasureNs2062.core_arithmetic_eq_lem_2424]
  linarith [integral_eq_lem_300 S, integral_eq_lem_300 T]

private theorem convex_measure_exists_lem_446 (x : FilteredRingGrading L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := ConvexMeasureNs2062.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact convex_measure_le_lem_4022 _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((convex_measure_le_lem_2072 hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendsto_lt_lem_12 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (convex_measure_le_lem_2072 (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := convex_measure_exists_lem_446 x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (convex_measure_le_lem_2072 (x.anti hc.1.le)).trans_lt hbu

theorem tendsto_lt_lem_8 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => propIndicator (x.step b)) (𝓝[<] a) (𝓝 (propIndicator (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_lt_lem_12 x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := propIndicator (x.step b))), tendsto_lt_lem_4, ConvexMeasureNs2062.convexMeasureDef_34,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendsto_lt_lem_10 (x y : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => tensorLiouvilleDef_126 (propIndicator (x.step b)) y) (𝓝[<] a) (𝓝 (tensorLiouvilleDef_126 (propIndicator (x.step a)) y)) := by
  have h := tendsto_lt_lem_8 x a
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendsto_lt_lem_2 (S : L) (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [convex_measure_eq_lem_1918, inf_comm] using tendsto_lt_lem_10 x (propIndicator S) a

theorem convex_measure_le_of_tendsto_lem_30 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, h_eq_hyp_9392⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds h_eq_hyp_9392)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem convex_measure_eq_of_tendsto_lem_6 {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (convex_measure_le_of_tendsto_lem_30 (ae.mono fun _ h _ => h.le) hf hg)
    (convex_measure_le_of_tendsto_lem_30 (ae.mono fun _ h _ => h.ge) hg hf)

theorem convex_measure_eq_of_integrable_integral_lem_10 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem integral_le_of_integrable_lem_6 {deg : L → ℝ} {x : FilteredRingGrading L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_30 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integralDef_30, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem convex_measure_eq_lem_2104 (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator ⊤) x = x.integrable_integral_eq_of_tendsto_lem := by
  rw [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul]

theorem convex_measure_lt_lem_368 (z x : FilteredRingGrading L) : tensorLiouvilleDef_126 z x = integralDef_30 (fun S => tensorLiouvilleDef_126 (propIndicator S) x) z := by
  have h := integral_le_of_integrable_lem_6 (deg := fun S => tensorLiouvilleDef_126 (propIndicator S) x) (x := z)
    (by simpa only [convex_measure_eq_lem_2104] using integrable_le_lem_10 z x)
  simp only [convex_measure_eq_lem_2104] at h
  rw [h, integrable_integral_le_lem_6]

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
