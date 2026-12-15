module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.Flat
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : FilteredRingGrading L} {A B : Set Ω} {S T : L}

theorem finrank_abs_zmod_eq_lem (hx : Φ.Rep f x) : norm_integral_eq_of_measurable_lem x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← convex_measure_eq_zero_lem_266, Φ.integral_eq_lem_164 hx hx]
  simp only [sq]

theorem integral_eq_lem_174 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [abs_le_lem_16, finrank_abs_zmod_eq_lem hx, finrank_abs_zmod_eq_lem hy, Φ.integral_eq_lem_164 hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem convex_measure_mem_lem_14 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using integral_eq_lem_174 hx hy

theorem mvpoly_poly_eq_lem_20 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem integral_eq_lem_272 (Φ : Flat L ν) : ν.real univ = mass_2 L := by
  rw [← convex_measure_eq_lem_3834 0, Φ.law Φ.mvpoly_poly_eq_lem_20, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem log_card_abs_le_lem_16 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← convex_measure_eq_lem_1800, Φ.law hx, map_measureReal_apply (Φ.measurable_exp_eq_of_cont_lem_2 hx) measurableSet_Ici]

theorem integral_eq_lem_160 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.schemes_curves_eq_lem_2 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurable_exp_eq_of_cont_lem_2 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_eq_lem_170 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.schemes_curves_eq_lem_2 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.measurable_exp_eq_of_cont_lem_2 hx).aemeasurable]
  rfl

structure PolynomialRingsNs1928 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurable_exp_eq_of_cont_lem_2 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (propIndicator S)

theorem PolynomialRingsNs1928.integral_eq_lem_164 (hS : Φ.PolynomialRingsNs1928 A S) (hx : Φ.Rep f x) : tensorLiouvilleDef_126 (propIndicator S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.integral_eq_lem_164 hS.rep hx, ← integral_indicator hS.measurable_exp_eq_of_cont_lem_2]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem PolynomialRingsNs1928.convex_measure_eq_lem_106 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← convex_measure_eq_lem_1918, hS.integral_eq_lem_164 hT.rep, integral_indicator_one hT.measurable_exp_eq_of_cont_lem_2, measureReal_restrict_apply hT.measurable_exp_eq_of_cont_lem_2, inter_comm]

theorem PolynomialRingsNs1928.matrix_linear_eq_lem_226 (hS : Φ.PolynomialRingsNs1928 A S) : val S = ν.real A := by simpa using hS.convex_measure_eq_lem_106 hS

theorem PolynomialRingsNs1928.mono (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (ConvexMeasureNs2062.convex_measure_le_lem_460 inf_le_left (by rw [hS.convex_measure_eq_lem_106 hT, inter_eq_left.2 h, hS.matrix_linear_eq_lem_226]))

variable [IsFiniteMeasure ν]
theorem convex_measure_exists_of_measurable_lem_2 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.PolynomialRingsNs1928 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [convex_measure_le_lem_3596 _ h₀, eq_comm]
    refine CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_
    rw [log_card_abs_le_lem_16 hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.integral_eq_lem_272]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [convex_measure_lt_lem_182 _ h₀ h₁]
    exact ConvexMeasureNs2062.convex_measure_le_lem_460 (x.anti h₁) (by rw [log_card_abs_le_lem_16 hx, log_card_abs_le_lem_16 hx, one h₀ h₁, one one_pos le_rfl])
  · rw [convex_measure_eq_lem_5914 _ h₁, eq_comm]
    refine CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_
    rw [log_card_abs_le_lem_16 hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem PolynomialRingsNs1928.convex_measure_prop_lem_8 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : Φ.PolynomialRingsNs1928 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.convex_measure_exists_of_measurable_lem_2 (hS.measurable_exp_eq_of_cont_lem_2.inter hT.measurable_exp_eq_of_cont_lem_2)
  rwa [← ConvexMeasureNs2062.convex_measure_le_lem_460 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.convex_measure_eq_lem_106 hT, hU.matrix_linear_eq_lem_226])]

theorem PolynomialRingsNs1928.abs_eq_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : Φ.PolynomialRingsNs1928 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.convex_measure_exists_of_measurable_lem_2 (hS.measurable_exp_eq_of_cont_lem_2.union hT.measurable_exp_eq_of_cont_lem_2)
  have matrix_linear_exists_of_matrix_lem_30 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T
  rw [hS.convex_measure_eq_lem_106 hT, hS.matrix_linear_eq_lem_226, hT.matrix_linear_eq_lem_226, ← measureReal_union_add_inter hT.measurable_exp_eq_of_cont_lem_2, ← hU.matrix_linear_eq_lem_226] at matrix_linear_exists_of_matrix_lem_30
  rwa [ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem convex_measure_eq_lem_2988 (hx : Φ.Rep f x) (a : ℝ) : Φ.PolynomialRingsNs1928 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.convex_measure_exists_of_measurable_lem_2 (Φ.measurable_exp_eq_of_cont_lem_2 hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (complex_analytic_eq_lem_698 (propIndicator S) x) :=
    ((integrable_eq_lem_126 _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (complex_analytic_eq_lem_698 (propIndicator S) x) := (integrable_eq_lem_210 _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (complex_analytic_eq_lem_698 (propIndicator S) x) :=
    (integrable_eq_lem_28 _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂complex_analytic_eq_lem_698 (propIndicator S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), convex_measure_eq_lem_2862,
      integral_eq_lem_160 hx (by fun_prop), ← integral_indicator hS.measurable_exp_eq_of_cont_lem_2]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂complex_analytic_eq_lem_698 (propIndicator S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_eq_lem_28 _ _) i₂, integral_const_mul, ← FilteredRingGrading.integral_eq_lem_164, ← integral_eq_lem_418, convex_measure_eq_lem_3758,
      hS.integral_eq_lem_164 hx, hS.matrix_linear_eq_lem_226, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂complex_analytic_eq_lem_698 (propIndicator S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [convex_measure_eq_lem_5260, Φ.law hS.rep]
    refine (ae_map_iff (Φ.measurable_exp_eq_of_cont_lem_2 hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[complex_analytic_eq_lem_698 (propIndicator S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[complex_analytic_eq_lem_698 (propIndicator S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (ConvexMeasureNs2062.convex_measure_le_lem_460 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, tendsto_eq_lem_66, convex_measure_eq_lem_1912, convex_measure_eq_lem_3612] at this))
  rwa [← ConvexMeasureNs2062.convex_measure_le_lem_460 below (by rw [log_card_abs_le_lem_16 hx, hS.matrix_linear_eq_lem_226])]

theorem convex_measure_eq_lem_3596 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : complex_analytic_eq_lem_698 x y = ν.map fun ω => (f ω, g ω) :=
  convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.measurable_exp_eq_of_cont_lem_2 hx).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (convex_measure_eq_lem_2988 hx a).convex_measure_eq_lem_106 (convex_measure_eq_lem_2988 hy b)]
    rfl

theorem integral_eq_zero_of_integrable_measurable_lem (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, tensorLiouvilleDef_126 (propIndicator (y.step a)) x = 0) (h_step_hyp_21172 : ∀ b, tensorLiouvilleDef_126 (propIndicator (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (convex_measure_eq_lem_2568 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_integrable_measurable_lem_2 (Φ.measurable_exp_eq_of_cont_lem_2 hx) int ((Φ.measurable_exp_eq_of_cont_lem_2 hy).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hz)) (fun a b => ?_) hF convex_measure_eq_lem_2568
  have polynomialRingsDef_692 := convex_measure_eq_lem_2988 hy a
  have artin_galois_le_lem_2234 := convex_measure_eq_lem_2988 hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := h_step_hyp_21172 b
  rw [(polynomialRingsDef_692.convex_measure_prop_lem_8 artin_galois_le_lem_2234).integral_eq_lem_164 hx] at h₁
  rw [(polynomialRingsDef_692.abs_eq_lem_14 artin_galois_le_lem_2234).integral_eq_lem_164 hx] at h₂
  rw [polynomialRingsDef_692.integral_eq_lem_164 hx] at h₃
  rw [artin_galois_le_lem_2234.integral_eq_lem_164 hx] at h₄
  have matrix_linear_exists_of_matrix_lem_30 := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) artin_galois_le_lem_2234.measurable_exp_eq_of_cont_lem_2
  have := congrArg (fun m => ∫ ω, f ω ∂m) matrix_linear_exists_of_matrix_lem_30
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem measurable_integral_eq_lem_2 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : IsIntegralLePred10 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [IsIntegralLePred10, convex_measure_eq_lem_3596 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.measurable_exp_eq_of_cont_lem_2 hx).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem integral_eq_zero_lem_40 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : IsIntegralLePred10 (c • x) y a = c ^ 2 * IsIntegralLePred10 x y a := by
  simp only [measurable_integral_eq_lem_2 (Φ.smul c hx) hy, measurable_integral_eq_lem_2 hx hy, mul_pow, integral_const_mul]

theorem convex_measure_eq_lem_876 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : IsIntegralLePred10 (x ⊞₂ y) z a = IsIntegralLePred10 x z a + IsIntegralLePred10 y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [measurable_integral_eq_lem_2 (Φ.add hx hy) hz, measurable_integral_eq_lem_2 hx hz, measurable_integral_eq_lem_2 hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem abs_le_lem_76 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(IsIntegralLePred10 x z a) - √(IsIntegralLePred10 y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.measurable_exp_eq_of_cont_lem_2 hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(IsIntegralLePred10 x z a) = norm_integral_eq_of_measurable_lem u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.measurable_exp_eq_of_cont_lem_2 hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 u), finrank_abs_zmod_eq_lem hu, measurable_integral_eq_lem_2 hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, norm_sum_le_lem_4⟩ := cut hx
  obtain ⟨v, core_arithmetic_eq_lem_15176, ev⟩ := cut hy
  rw [norm_sum_le_lem_4, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [integral_eq_lem_174 hu core_arithmetic_eq_lem_15176, integral_eq_lem_174 hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_eq_of_integrable_measurable_lem_8 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, IsIntegralLePred10 x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_eq_zero_of_integrable_measurable_lem_2 (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.measurable_exp_eq_of_cont_lem_2 hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.measurable_exp_eq_of_cont_lem_2 hy).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← measurable_integral_eq_lem_2 hx hy, hc, setIntegral_const,
      log_card_abs_le_lem_16 hy, smul_eq_mul, sub_self]

end PlacedTensorLiouville.FilteredRingGrading.Flat
