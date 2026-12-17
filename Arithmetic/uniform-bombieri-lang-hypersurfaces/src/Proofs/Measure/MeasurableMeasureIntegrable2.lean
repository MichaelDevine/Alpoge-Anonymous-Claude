module

public import Proofs.Measure.MeasurableMeasureIntegrableEq13
public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private def aux_sym_23 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem aux_eq_lem_11924 (s : ℝ) : aux_sym_23 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [aux_sym_23, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem indicator_eq_lem_6 (s a : ℝ) : |aux_sym_23 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [aux_sym_23, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_lem (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_eq_lem_6 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_lem_36 (s : ℝ) : Integrable (aux_sym_23 s) := by
  rw [aux_eq_lem_11924]; exact (integrable_indicator_lem _ _).sub (integrable_indicator_lem _ _)

private theorem integral_eq_lem_36 (s : ℝ) : ∫ a, aux_sym_23 s a = s := by
  rw [aux_eq_lem_11924, integral_sub (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6, integral_indicator_eq_lem_6, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_eq_lem_90 (s : ℝ) : ∫ a, |aux_sym_23 s a| = |s| := by
  simp only [indicator_eq_lem_6]
  rw [integral_add (integrable_indicator_lem _ _) (integrable_indicator_lem _ _), integral_indicator_eq_lem_6, integral_indicator_eq_lem_6, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_lem_26 (x y : aux_sym_6440 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aux_sym_23 q.1.1 q.2 * q.1.2) ((aux_decl_825 x y).prod volume) := by
  have aux_sym_8596 : Measurable fun q : (ℝ × ℝ) × ℝ => aux_sym_23 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff aux_sym_8596.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_lem_36 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_eq_lem_90]
  simpa only [abs_mul] using (integrable_lem_9 x y).abs

private theorem integral_le_lem_17 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) y - (if a ≤ 0 then y.aux_sym_181 else 0) = ∫ p, aux_sym_23 p.1 a * p.2 ∂aux_decl_825 x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (aux_decl_825 x y) :=
    ((integrable_lem_50 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [integral_le_lem_12, integral_eq_lem_87 x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_lem_50 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [aux_sym_23, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [aux_sym_23, h])

theorem integrable_le_lem_5 (x y : aux_sym_6440 L) :
    Integrable fun a => aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0 := by
  simp only [integral_le_lem_17]
  exact (integrable_lem_26 x y).integral_prod_right

theorem integral_lem_11 (x y : aux_sym_6440 L) : aux_sym_6129 x y = ∫ a, (aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0) := by
  simp only [integral_le_lem_17]
  rw [← integral_integral_swap (integrable_lem_26 x y), aux_sym_4277]
  simp only [integral_mul_const, integral_eq_lem_36]

theorem integrable_le_lem_2 (S : L) (x : aux_sym_6440 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm S] using integrable_le_lem_5 x (aux_sym_294 S)

theorem integral_le_lem_47 (S : L) (x : aux_sym_6440 L) :
    aux_sym_6129 (aux_sym_294 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm S, aux_sym_876 x] using integral_lem_11 x (aux_sym_294 S)

theorem dist_eq_lem_60 (S T : L) : dist (aux_sym_294 S) (aux_sym_294 T) ^ 2 = AuxStruct315.aux_decl_247 S T := by
  rw [dist_lem, aux_eq_lem_10643, aux_eq_lem_10643, aux_eq_lem_4130, AuxStruct315.aux_eq_lem_1684]

theorem tendsto_nhds_lem_297 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.aux_decl_3) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← aux_eq_lem_3850, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_nhds_lem_208 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => aux_sym_294 (x.step b)) (𝓝[<] a) (𝓝 (aux_sym_294 (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_nhds_lem_297 x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← AuxStruct315.aux_eq_lem_3923 (x.anti (le_of_lt hb)), AuxStruct315.aux_eq_lem_10867, ← dist_eq_lem_60, Real.sqrt_sq dist_nonneg]

theorem tendsto_nhds_lem_294 (x y : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => aux_sym_6129 (aux_sym_294 (x.step b)) y) (𝓝[<] a) (𝓝 (aux_sym_6129 (aux_sym_294 (x.step a)) y)) :=
  ((continuous_lem_125.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_nhds_lem_208 x a)

theorem tendsto_nhds_lem_121 (S : L) (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [aux_eq_lem_4130, inf_comm S] using tendsto_nhds_lem_294 x (aux_sym_294 S) a

theorem le_of_tendsto_nhds_lem_16 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_of_measure_tendsto_lem {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_tendsto_nhds_lem_16 (ae.mono fun _ h _ => h.le) hf hg) (le_of_tendsto_nhds_lem_16 (ae.mono fun _ h _ => h.ge) hg hf)

theorem measure_of_integrable_integral_lem {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem integral_le_of_integrable_lem_4 {deg : L → ℝ} {x : aux_sym_6440 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_6 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integralDef_6]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem aux_eq_lem_4633 (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 ⊤) x = x.aux_sym_181 := by rw [aux_eq_lem_4087, aux_eq_lem_2372, one_mul]

theorem aux_eq_lem_15238 (z x : aux_sym_6440 L) : aux_sym_6129 z x = integralDef_6 (fun S => aux_sym_6129 (aux_sym_294 S) x) z := by
  rw [integral_le_of_integrable_lem_4] <;> simp only [aux_eq_lem_4633]
  exacts [integral_lem_11 z x, integrable_le_lem_5 z x]

end aux_sym_4249.aux_sym_6440.AuxNs820
