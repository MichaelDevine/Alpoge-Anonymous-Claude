module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private def aux_sym_23 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem aux_eq_lem_11924 (s a : ℝ) :
    aux_sym_23 s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |aux_sym_23 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [aux_sym_23, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrable_indicator_lem (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_eq_lem_36 (s : ℝ) : ∫ a, aux_sym_23 s a = s ∧ ∫ a, |aux_sym_23 s a| = |s| := by
  simp only [↓(aux_eq_lem_11924 _ _).2, (aux_eq_lem_11924 _ _).1,
    integral_sub (integrable_indicator_lem 0 s) (integrable_indicator_lem s 0),
    integral_add (integrable_indicator_lem 0 s) (integrable_indicator_lem s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_lem_26 (x y : aux_sym_6440 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aux_sym_23 q.1.1 q.2 * q.1.2) ((aux_decl_825 x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_indicator_lem 0 p.1).sub (integrable_indicator_lem p.1 0)).congr
      (.of_forall fun a => (aux_eq_lem_11924 _ a).1.symm)).mul_const p.2
  refine (integrable_lem_9 x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (integral_eq_lem_36 _).2]

private theorem integral_le_lem_17 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) y - (if a ≤ 0 then y.aux_sym_181 else 0) = ∫ p, aux_sym_23 p.1 a * p.2 ∂aux_decl_825 x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (aux_decl_825 x y) :=
    (integrable_lem_50 x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [integral_le_lem_12]
  split_ifs with h
  on_goal 1 => rw [integral_eq_lem_87 x y, ← integral_sub hi (integrable_lem_50 x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [aux_sym_23, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrable_le_lem_5 (x y : aux_sym_6440 L) :
    Integrable fun a => aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0 :=
  (integrable_lem_26 x y).integral_prod_right.congr (.of_forall fun a => (integral_le_lem_17 x y a).symm)

theorem integral_lem_11 (x y : aux_sym_6440 L) :
    aux_sym_6129 x y = ∫ a, (aux_sym_6129 (aux_sym_294 (x.step a)) y - if a ≤ 0 then y.aux_sym_181 else 0) := by
  simp only [integral_le_lem_17, aux_sym_4277 x y]
  rw [← integral_integral_swap (integrable_lem_26 x y)]
  simp only [integral_mul_const, (integral_eq_lem_36 _).1]

theorem integrable_le_lem_2 (S : L) (x : aux_sym_6440 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm] using integrable_le_lem_5 x (aux_sym_294 S)

theorem integral_le_lem_47 (S : L) (x : aux_sym_6440 L) :
    aux_sym_6129 (aux_sym_294 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [aux_sym_10020.aux_sym_876, integral_lem_11]
  simp only [aux_eq_lem_4130, aux_eq_lem_8348, inf_comm]

theorem dist_eq_lem_60 (S T : L) : dist (aux_sym_294 S) (aux_sym_294 T) ^ 2 = AuxStruct315.aux_decl_247 S T := by
  rw [aux_sym_10020.dist_lem, aux_eq_lem_10643, aux_eq_lem_10643, aux_eq_lem_4130, AuxStruct315.aux_eq_lem_1684]

theorem tendsto_nhds_lem_297 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have aux_sym_7911 := aux_sym_7861.i_inf_lem_3 (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at aux_sym_7911
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (AuxStruct315.aux_sym_5520 (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := aux_sym_7911.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (AuxStruct315.aux_sym_5520 (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_nhds_lem_208 (x : aux_sym_6440 L) (a : ℝ) :
    Tendsto (fun b => aux_sym_294 (x.step b)) (𝓝[<] a) (𝓝 (aux_sym_294 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_nhds_lem_297 x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← AuxStruct315.aux_eq_lem_3923 (x.anti hb.le), AuxStruct315.aux_eq_lem_10867, ← dist_eq_lem_60, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_measure_tendsto_lem_3 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem aux_eq_lem_13481 {V y z : aux_sym_6440 L} (h : aux_sym_6129 V (y ⊞₂ z) = aux_sym_6129 V y + aux_sym_6129 V z) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (V.step a)) (y ⊞₂ z) = aux_sym_6129 (aux_sym_294 (V.step a)) y + aux_sym_6129 (aux_sym_294 (V.step a)) z := by
  have hy := integrable_le_lem_5 V y
  have hz := integrable_le_lem_5 V z
  have hyz := integrable_le_lem_5 V (y ⊞₂ z)
  have e (b : ℝ) : (aux_sym_6129 (aux_sym_294 (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).aux_sym_181 else 0) -
      ((aux_sym_6129 (aux_sym_294 (V.step b)) y - if b ≤ 0 then y.aux_sym_181 else 0) +
        (aux_sym_6129 (aux_sym_294 (V.step b)) z - if b ≤ 0 then z.aux_sym_181 else 0)) =
      aux_sym_6129 (aux_sym_294 (V.step b)) (y ⊞₂ z) - (aux_sym_6129 (aux_sym_294 (V.step b)) y + aux_sym_6129 (aux_sym_294 (V.step b)) z) := by
    simp only [aux_eq_lem_2289]; split_ifs <;> ring
  refine sub_eq_zero.1 (eq_zero_of_measure_tendsto_lem_3 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (aux_sym_10020.aux_lem_27896 _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← integral_lem_11, ← integral_lem_11, ← integral_lem_11, h, sub_self])
  have h_step_25664 (w : aux_sym_6440 L) :
      Tendsto (fun b => aux_sym_6129 (aux_sym_294 (V.step b)) w) (𝓝[<] a) (𝓝 (aux_sym_6129 (aux_sym_294 (V.step a)) w)) := by
    simp only [aux_sym_10020.aux_sym_876 _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (aux_sym_10020.aux_le_lem_3977 w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_nhds_lem_208 V a)).const_mul (aux_sym_2804 w)
  exact (h_step_25664 _).sub ((h_step_25664 y).add (h_step_25664 z))

end aux_sym_6440
end aux_sym_4249
