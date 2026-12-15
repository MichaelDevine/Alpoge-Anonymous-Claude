module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart75
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

theorem integral_eq_zero_of_integrable_measurable_lem_2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (convex_measure_eq_lem_2568 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine FilteredRingGrading.convex_measure_eq_lem_4226 fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF convex_measure_eq_lem_2568, eq, sub_self]

namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_eq_zero_of_tendsto_lem_2 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds coeff_ne_zero_of_val_lem))
  have h_step_hyp_34084 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h_step_hyp_34084
  linarith [mem_Iio.1 hl]

theorem convex_measure_eq_zero_lem_1136 {x y : FilteredRingGrading L} (hx : x.integrable_integral_eq_of_tendsto_lem = 0)
    (h : ∀ a, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a)) x) (h0 : tensorLiouvilleDef_126 y x = 0)
    (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => tensorLiouvilleDef_126 (propIndicator (y.step b)) x
  have hg : (fun b => tensorLiouvilleDef_126 (propIndicator (y.step b)) x - if b ≤ 0 then x.integrable_integral_eq_of_tendsto_lem else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrable_le_lem_10 y x
  have hint : ∫ b, g b = 0 := by rw [← h0, integrable_integral_le_lem_6 y x, hg]
  refine convex_measure_eq_zero_of_tendsto_lem_2 ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((cont_eq_lem_206.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_lt_lem_8 y a)

theorem abs_eq_lem_1474 (c : ℝ≥0) (x : FilteredRingGrading L) : (c • x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (convex_measure_eq_lem_4284 (c • x) (μ := x.schemes_curves_eq_lem_2.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_ne_zero_lem_168]
    by_cases ha : a ≤ 0 <;> simp [ha, convex_measure_eq_lem_3834, mass_2, CoreArithmeticExtendNs4.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, convex_measure_eq_lem_1800, convex_measure_eq_lem_7182 hc]

theorem convex_measure_le_lem_822 {x y : FilteredRingGrading L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    complex_analytic_eq_lem_698 x y = x.schemes_curves_eq_lem_2.prod y.schemes_curves_eq_lem_2 := by
  refine (convex_measure_eq_lem_4326 x y (μ := x.schemes_curves_eq_lem_2.prod y.schemes_curves_eq_lem_2) fun a b => ?_)
  rw [measureReal_prod_prod, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800, h]

def IsIntegralLePred10 (x y : FilteredRingGrading L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂complex_analytic_eq_lem_698 x y

theorem convex_measure_le_lem_1948 (x y : FilteredRingGrading L) (a : ℝ) : 0 ≤ IsIntegralLePred10 x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem convex_measure_le_lem_4072 (x y : FilteredRingGrading L) (a : ℝ) : IsIntegralLePred10 x y a ≤ norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [integral_eq_lem_364, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (convex_measure_eq_lem_2558 x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem convex_measure_eq_lem_5150 {x y : FilteredRingGrading L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : IsIntegralLePred10 x y a = val (y.step a) * norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [IsIntegralLePred10, convex_measure_le_lem_822 h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, convex_measure_eq_lem_1800, integral_eq_lem_364,
    smul_eq_mul]

structure Flat (L : Type*) [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → FilteredRingGrading L → Prop
  measurable_exp_eq_of_cont_lem_2 : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  integral_eq_lem_164 : ∀ {f g x y}, Rep f x → Rep g y → tensorLiouvilleDef_126 x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.schemes_curves_eq_lem_2 = ν.map f

theorem ConvexMeasureNs1104.convex_measure_exists_lem_52 {J : Type} [Fintype J] {x x' : J → FilteredRingGrading L} (h : ConvexMeasureNs1104 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, core_arithmetic_eq_of_matrix_lem_476, iso, matrix_linear_le_lem_250, supp_deg_mem_lem, h_step_hyp_46074, h_step_hyp_28838, -⟩ := h.tensor_liouville_exists_lem_56
  have card_exists_lem_66 : core_arithmetic_eq_of_matrix_lem_476 0 = 0 := by simpa using supp_deg_mem_lem 0 0
  have h_step_hyp_3094 : ∀ F, norm_integral_eq_of_measurable_lem (core_arithmetic_eq_of_matrix_lem_476 F) = ‖F‖ := fun F => by
    rw [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← card_exists_lem_66, iso.dist_eq, dist_zero_right]
  have convex_measure_eq_lem_5704 : ∀ F G : Lp ℝ 2 ν, tensorLiouvilleDef_126 (core_arithmetic_eq_of_matrix_lem_476 F) (core_arithmetic_eq_of_matrix_lem_476 G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [CoreArithmeticNs3666.tensorLiouvilleDef_126, h_step_hyp_3094, h_step_hyp_3094, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, core_arithmetic_eq_of_matrix_lem_476 (hf.toLp f) = z
      measurable_exp_eq_of_cont_lem_2 := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun supp_coeff_eq_lem_2 hf => ⟨_, supp_coeff_eq_lem_2, hf, rfl⟩
      add := ?_
      smul := ?_
      integral_eq_lem_164 := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨supp_coeff_eq_lem_2, hf, rfl⟩ ⟨coreArithmeticDef_2634, hg, rfl⟩
    refine ⟨supp_coeff_eq_lem_2.add coreArithmeticDef_2634, hf.add hg, ?_⟩
    rw [← matrix_linear_le_lem_250, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨supp_coeff_eq_lem_2, hf, rfl⟩
    refine ⟨measurable_const.mul supp_coeff_eq_lem_2, hf.const_mul _, ?_⟩
    rw [← supp_deg_mem_lem, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [convex_measure_eq_lem_5704]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [h_step_hyp_28838]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := h_step_hyp_46074 j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end FilteredRingGrading
end PlacedTensorLiouville
