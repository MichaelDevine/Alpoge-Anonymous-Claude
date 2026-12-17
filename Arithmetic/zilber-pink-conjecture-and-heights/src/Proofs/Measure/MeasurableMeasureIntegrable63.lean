module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private def aux_sym_23 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem aux_eq_lem_11924 (s : ℝ) :
    (aux_sym_23 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |aux_sym_23 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [aux_sym_23, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrable_indicator_lem (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integral_indicator_eq_lem_6 (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_lem_31 (s : ℝ) : Integrable (aux_sym_23 s) := by
  rw [(aux_eq_lem_11924 s).1]; exact (integrable_indicator_lem _ _).sub (integrable_indicator_lem _ _)

private theorem integral_eq_lem_36 (s : ℝ) : ∫ a, aux_sym_23 s a = s := by
  rw [(aux_eq_lem_11924 s).1, integral_sub (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6,
    integral_indicator_eq_lem_6, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_eq_lem_90 (s : ℝ) : ∫ a, |aux_sym_23 s a| = |s| := by
  simp only [(aux_eq_lem_11924 s).2]
  rw [integral_add (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6, integral_indicator_eq_lem_6, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_lem_26 (x y : aux_sym_6440 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aux_sym_23 q.1.1 q.2 * q.1.2) ((aux_decl_825 x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => aux_sym_23 q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (integrable_lem_31 p.1).mul_const p.2, ?_⟩
  refine (integrable_lem_9 x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_eq_lem_90, abs_mul]

private theorem integral_le_lem_17 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) y - (if a ≤ 0 then y.aux_sym_181 else 0) = ∫ p, aux_sym_23 p.1 a * p.2 ∂aux_decl_825 x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (aux_decl_825 x y) := by
    refine ((integrable_lem_50 x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (aux_decl_825 x y) := by
    split_ifs
    exacts [integrable_lem_50 x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      aux_sym_23 p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold aux_sym_23; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, integral_le_lem_12, integral_eq_lem_87 x y]
  split_ifs <;> simp

theorem integrable_le_lem_5 (x y : aux_sym_6440 L) :
    Integrable fun a => aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0 :=
  (integrable_lem_26 x y).integral_prod_right.congr (ae_of_all _ fun a => (integral_le_lem_17 x y a).symm)

theorem integral_lem_11 (x y : aux_sym_6440 L) :
    aux_sym_6129 x y = ∫ a, (aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0) := by
  calc aux_sym_6129 x y = ∫ p, p.1 * p.2 ∂aux_decl_825 x y := aux_sym_4277 x y
    _ = ∫ p, (∫ a, aux_sym_23 p.1 a * p.2) ∂aux_decl_825 x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, integral_eq_lem_36]
    _ = ∫ a, ∫ p, aux_sym_23 p.1 a * p.2 ∂aux_decl_825 x y := integral_integral_swap (integrable_lem_26 x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (integral_le_lem_17 x y a).symm)

theorem integrable_le_lem_2 (S : L) (x : aux_sym_6440 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm] using integrable_le_lem_5 x (aux_sym_294 S)

theorem integral_le_lem_47 (S : L) (x : aux_sym_6440 L) :
    aux_sym_6129 (aux_sym_294 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [aux_sym_876, integral_lem_11]
  simp only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm]

theorem dist_eq_lem_60 (S T : L) : dist (aux_sym_294 S) (aux_sym_294 T) ^ 2 = AuxStruct315.aux_decl_247 S T := by
  have h := aux_eq_lem_4130 S T
  simp only [aux_sym_10020.aux_sym_6129] at h
  rw [AuxStruct315.aux_eq_lem_1684]
  linarith [aux_eq_lem_10643 S, aux_eq_lem_10643 T]

private theorem aux_lt_lem_1023 (x : aux_sym_6440 L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := AuxStruct315.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact aux_sym_10201 _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((aux_sym_5520 hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendsto_nhds_lem_297 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (aux_sym_5520 (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := aux_lt_lem_1023 x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (aux_sym_5520 (x.anti hc.1.le)).trans_lt hbu

theorem tendsto_nhds_lem_208 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => aux_sym_294 (x.step b)) (𝓝[<] a) (𝓝 (aux_sym_294 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_nhds_lem_297 x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := aux_sym_294 (x.step b))), dist_eq_lem_60, AuxStruct315.aux_decl_247,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendsto_nhds_lem_294 (x y : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => aux_sym_6129 (aux_sym_294 (x.step b)) y) (𝓝[<] a) (𝓝 (aux_sym_6129 (aux_sym_294 (x.step a)) y)) := by
  have h := tendsto_nhds_lem_208 x a
  simp only [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendsto_nhds_lem_121 (S : L) (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [aux_eq_lem_4130, inf_comm] using tendsto_nhds_lem_294 x (aux_sym_294 S) a

theorem le_of_tendsto_nhds_lem_16 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, h_step_53620⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds h_step_53620)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem eq_of_measure_tendsto_lem {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_tendsto_nhds_lem_16 (ae.mono fun _ h _ => h.le) hf hg)
    (le_of_tendsto_nhds_lem_16 (ae.mono fun _ h _ => h.ge) hg hf)

theorem measure_of_integrable_integral_lem {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem integral_le_of_integrable_lem_4 {deg : L → ℝ} {x : aux_sym_6440 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_6 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integralDef_6, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem aux_eq_lem_4633 (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 ⊤) x = x.aux_sym_181 := by
  rw [aux_eq_lem_4087, aux_eq_lem_2372, one_mul]

theorem aux_eq_lem_15238 (z x : aux_sym_6440 L) : aux_sym_6129 z x = integralDef_6 (fun S => aux_sym_6129 (aux_sym_294 S) x) z := by
  have h := integral_le_of_integrable_lem_4 (deg := fun S => aux_sym_6129 (aux_sym_294 S) x) (x := z)
    (by simpa only [aux_eq_lem_4633] using integrable_le_lem_5 z x)
  simp only [aux_eq_lem_4633] at h
  rw [h, integral_lem_11]

end aux_sym_4249.aux_sym_6440.AuxNs820
