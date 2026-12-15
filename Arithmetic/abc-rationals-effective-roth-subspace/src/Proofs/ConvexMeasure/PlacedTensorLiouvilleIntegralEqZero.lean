module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart31
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

theorem integral_eq_zero_of_integrable_measurable_lem_2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (convex_measure_eq_lem_2568 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have tensor_liouville_prop_lem_162 : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [tensor_liouville_prop_lem_162 f hf F hF, tensor_liouville_prop_lem_162 (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := FilteredRingGrading.convex_measure_eq_lem_4226 fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF convex_measure_eq_lem_2568, eq, sub_self]

namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_eq_zero_of_tendsto_lem {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! coeff_ne_zero_of_val_lem
  have := measure_mono_null (s := Ioo l a) (fun b hb => coeff_ne_zero_of_val_lem b hb) ae
  simp [hl.not_ge] at this

theorem convex_measure_eq_zero_lem_1136 {x y : FilteredRingGrading L} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (h : ∀ a, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a)) x) (h0 : tensorLiouvilleDef_126 y x = 0)
    (a : ℝ) : tensorLiouvilleDef_126 (propIndicator (y.step a)) x = 0 := by
  have int := integrable_le_lem_10 y x
  rw [integrable_integral_le_lem_6] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact convex_measure_eq_zero_of_tendsto_lem ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((cont_eq_lem_206.comp (Continuous.prodMk_left x)).tendsto _).comp (tendsto_lt_lem_8 y a))

theorem abs_eq_lem_1474 (c : ℝ≥0) (x : FilteredRingGrading L) : (c • x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2.map fun t : ℝ => c * t :=
  convex_measure_eq_lem_4284 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_ne_zero_lem_168]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, convex_measure_eq_lem_3834, mass_2]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, CoreArithmeticExtendNs4.val_bot]
    · rw [convex_measure_eq_lem_7182 hc, ← convex_measure_eq_lem_1800, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem convex_measure_le_lem_822 {x y : FilteredRingGrading L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    complex_analytic_eq_lem_698 x y = x.schemes_curves_eq_lem_2.prod y.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4326 _ _ fun a b => by rw [measureReal_prod_prod, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800, h]

def IsIntegralLePred10 (x y : FilteredRingGrading L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂complex_analytic_eq_lem_698 x y

theorem convex_measure_le_lem_1948 (x y : FilteredRingGrading L) (a : ℝ) : 0 ≤ IsIntegralLePred10 x y a := integral_nonneg fun _ => sq_nonneg _

theorem convex_measure_le_lem_4072 (x y : FilteredRingGrading L) (a : ℝ) : IsIntegralLePred10 x y a ≤ norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [integral_eq_lem_364, ← convex_measure_eq_lem_5260 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (convex_measure_eq_lem_2558 x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem convex_measure_eq_lem_5150 {x y : FilteredRingGrading L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : IsIntegralLePred10 x y a = val (y.step a) * norm_integral_eq_of_measurable_lem x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.schemes_curves_eq_lem_2) (ν := y.schemes_curves_eq_lem_2) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [IsIntegralLePred10, convex_measure_le_lem_822 h, this, convex_measure_eq_lem_1800, integral_eq_lem_364, mul_comm]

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
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, core_arithmetic_eq_of_matrix_lem_476, iso, add, smul, coord, law, -⟩ := h.tensor_liouville_exists_lem_56
  have zero : core_arithmetic_eq_of_matrix_lem_476 0 = 0 := by simpa using smul 0 0
  have convex_measure_eq_lem_5704 : ∀ f g, tensorLiouvilleDef_126 (core_arithmetic_eq_of_matrix_lem_476 f) (core_arithmetic_eq_of_matrix_lem_476 g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : tensorLiouvilleDef_126 (core_arithmetic_eq_of_matrix_lem_476 f) (core_arithmetic_eq_of_matrix_lem_476 g) = inner ℝ g f := by
      rw [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ core_arithmetic_eq_of_matrix_lem_476 F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (convex_measure_eq_lem_5704 F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end FilteredRingGrading
end PlacedTensorLiouville
