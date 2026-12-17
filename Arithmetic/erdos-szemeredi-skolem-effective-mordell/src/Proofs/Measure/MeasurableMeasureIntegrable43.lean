module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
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

private theorem eq_zero_of_measure_tendsto_lem_3 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! aux_sym_8036
  have := measure_mono_null (s := Ioo l a) (fun b hb => aux_sym_8036 b hb) ae
  simp [hl.not_ge] at this

theorem aux_eq_lem_13481 {V y z : aux_sym_6440 L} (h : aux_sym_6129 V (y ⊞₂ z) = aux_sym_6129 V y + aux_sym_6129 V z) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (V.step a)) (y ⊞₂ z) = aux_sym_6129 (aux_sym_294 (V.step a)) y + aux_sym_6129 (aux_sym_294 (V.step a)) z := by
  obtain ⟨aux_sym_2235, h_step_35699⟩ : ∃ aux_sym_2235 : aux_sym_6440 L → ℝ → ℝ,
      ∀ w b, aux_sym_2235 w b = aux_sym_6129 (aux_sym_294 (V.step b)) w - if b ≤ 0 then w.aux_sym_181 else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (aux_sym_2235 w) := fun w => funext (h_step_35699 w) ▸ integrable_le_lem_5 V w
  have eq : ∀ w, ∫ b, aux_sym_2235 w b = aux_sym_6129 V w := fun w => by simp only [h_step_35699, ← integral_lem_11]
  have split : ∀ b, aux_sym_2235 (y ⊞₂ z) b - (aux_sym_2235 y b + aux_sym_2235 z b) =
      aux_sym_6129 (aux_sym_294 (V.step b)) (y ⊞₂ z) - (aux_sym_6129 (aux_sym_294 (V.step b)) y + aux_sym_6129 (aux_sym_294 (V.step b)) z) := fun b => by
    simp only [h_step_35699, aux_eq_lem_2289]
    split_ifs <;> ring
  have aux_sym_2670 : Integrable fun b => aux_sym_2235 y b + aux_sym_2235 z b := (int y).add (int z)
  have zero : ∫ b, (aux_sym_2235 (y ⊞₂ z) b - (aux_sym_2235 y b + aux_sym_2235 z b)) = 0 := by
    rw [integral_sub (int _) aux_sym_2670, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have h_step_46634 : Integrable fun b => aux_sym_2235 (y ⊞₂ z) b - (aux_sym_2235 y b + aux_sym_2235 z b) := (int _).sub aux_sym_2670
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (aux_lem_27896 _ y z)).trans_eq (split b).symm) h_step_46634).1 zero
  have cont : ∀ w : aux_sym_6440 L, Tendsto (fun b => aux_sym_6129 (aux_sym_294 (V.step b)) w) (𝓝[<] a) (𝓝 (aux_sym_6129 (aux_sym_294 (V.step a)) w)) :=
    fun w => ((continuous_lem_125.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_nhds_lem_208 V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (eq_zero_of_measure_tendsto_lem_3 ae ((cont _).sub ((cont y).add (cont z))))

end aux_sym_6440
end aux_sym_4249
