module

public import Proofs.ConvexMeasure.ConvexMeasureOneNsOneNormAbsLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureOneNs
universe u
open CoreArithmeticNs3666 FilteredRingGrading

section One
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem measurable_integral_eq_of_cont_lem (x : FilteredRingGrading L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.schemes_curves_eq_lem_2 = ∫ p, f p.1 ∂complex_analytic_eq_lem_698 x x := by
  rw [← FilteredRingGrading.convex_measure_eq_lem_5260 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) : ConvexMeasureNs412 fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem convex_measure_le_lem_2480 (A : ℝ≥0) : ConvexMeasureNs412 fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem integral_eq_lem_456 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x y : FilteredRingGrading L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := FilteredRingGrading.convex_measure_eq_lem_5052 φ id h convex_measure_eq_lem_3378 x y
  simp only [FilteredRingGrading.convex_measure_eq_lem_92, id_eq] at e
  rw [FilteredRingGrading.integral_eq_lem_174, e, integral_map (by fun_prop) (by fun_prop)]

theorem abs_le_lem_644 (x : FilteredRingGrading L) (c d : ℝ) :
    dist (x.convex_measure_eq_lem_126 c) (x.convex_measure_eq_lem_126 d) ≤ |c - d| * √(mass_2 L) := by
  refine FilteredRingGrading.convex_measure_le_lem_1622 (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem convex_measure_eq_lem_436 (x y : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = tensorLiouvilleDef_126 (x ⊞₂ y) x + tensorLiouvilleDef_126 (x ⊞₂ y) y := by
  have h1 := abs_le_lem_16 x (x ⊞₂ y)
  have h2 := abs_le_lem_16 y (y ⊞₂ x)
  rw [convex_measure_le_lem_3588] at h1 h2
  rw [convex_measure_eq_lem_5090] at h2
  linarith [convex_measure_eq_lem_500 (x ⊞₂ y) x, convex_measure_eq_lem_500 (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  {U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N} {x y : ∀ i, FilteredRingGrading (L i)} {z w : FilteredRingGrading N}

namespace TensorLiouvilleNs88

theorem tendsto_integral_eq_of_cont_abs_lem_4 (hx : TensorLiouvilleNs88 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).schemes_curves_eq_lem_2) 𝒰 (𝓝 (∫ a, f a ∂z.schemes_curves_eq_lem_2)) := by
  simp only [measurable_integral_eq_of_cont_lem _ hf]
  exact hx.tendsto_integral_eq_of_cont_abs_lem hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem tendsto_eq_lem_540 (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) :
    Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 z w)) := by
  simp only [FilteredRingGrading.integral_eq_lem_164]
  exact hx.tendsto_integral_eq_of_cont_abs_lem hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendsto_eq_lem_524 (hx : TensorLiouvilleNs88 U x z) : Tendsto (fun i => norm_integral_eq_of_measurable_lem (x i)) 𝒰 (𝓝 (norm_integral_eq_of_measurable_lem z)) := by
  simpa only [convex_measure_eq_zero_lem_266, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)] using (hx.tendsto_eq_lem_540 hx).sqrt

theorem tendsto_eq_lem_554 (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← abs_le_lem_16, Real.sqrt_sq dist_nonneg] using (((hx.tendsto_eq_lem_524.pow 2).add
    (hy.tendsto_eq_lem_524.pow 2)).sub ((hx.tendsto_eq_lem_540 hy).const_mul 2)).sqrt

theorem tendsto_eventually_lem_26 (hx : TensorLiouvilleNs88 U x z) : Tendsto (fun i => (x i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 z.integrable_integral_eq_of_tendsto_lem) := by
  simp only [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem]
  exact hx.tendsto_integral_eq_of_cont_abs_lem_4 (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : TensorLiouvilleNs88 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : TensorLiouvilleNs88 U y z := by
  have hc : IsConvexMeasureEqPred14 U x = IsConvexMeasureEqPred14 U y :=
    funext fun b => U.core_arithmetic_eq_lem_25524 (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.tensor_liouville_eq_lem_620.congr h, fun a => by rw [hx.step a, IsConvexMeasureMemPred, IsConvexMeasureMemPred, hc]⟩

theorem core_arithmetic_eq_lem_22936 (hx : TensorLiouvilleNs82 𝒰 x) (h : ∀ a, IsConvexMeasureEqPred14 U x a = z.step a) : TensorLiouvilleNs88 U x z :=
  ⟨hx, fun a => by rw [z.left a, IsConvexMeasureMemPred]; simp only [h]⟩

theorem convex_measure_prop_lem_1040 (hx : TensorLiouvilleNs88 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    TensorLiouvilleNs88 U y z := by
  have hy : TensorLiouvilleNs82 𝒰 y := TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε =>
    ⟨x, hx.tensor_liouville_eq_lem_620, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_228 U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.tendsto_eq_lem_554 core_arithmetic_eq_lem_15176) h
  rwa [dist_eq_zero.1 e]

theorem propIndicator (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) (S : ∀ i, L i) :
    TensorLiouvilleNs88 U (fun i => propIndicator (S i)) (propIndicator (U.cls S)) := by
  refine core_arithmetic_eq_lem_22936 (TensorLiouvilleNs82.convex_measure_le_lem_4340 (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine convex_measure_eq_lem_5804 ?_ ?_ <;> intro a <;> simp only [FilteredRingGrading.convex_measure_le_lem_3048, FilteredRingGrading.convex_measure_le_lem_1502] <;>
      split_ifs <;> simp <;> linarith
  simp only [IsConvexMeasureEqPred14, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> first | exact U.tensor_liouville_eq_lem_266 | exact U.tensor_liouville_exists_lem_110 | rfl

theorem const (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) (c : ℝ) : TensorLiouvilleNs88 U (fun _ => const c) (const c) := by
  refine core_arithmetic_eq_lem_22936 (TensorLiouvilleNs82.convex_measure_le_lem_4340 (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine convex_measure_eq_lem_5804 ?_ ?_ <;> intro a <;> simp only [FilteredRingGrading.convex_measure_le_lem_3048] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [IsConvexMeasureEqPred14, FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs <;> first | exact U.tensor_liouville_eq_lem_266 | exact U.tensor_liouville_exists_lem_110

theorem box (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) : TensorLiouvilleNs88 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_228 U (hx.tensor_liouville_eq_lem_620.box hy.tensor_liouville_eq_lem_620)
  have e1 : norm_integral_eq_of_measurable_lem v ^ 2 = norm_integral_eq_of_measurable_lem (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (core_arithmetic_eq_lem_15176.tendsto_eq_lem_524.pow 2) (by
    simpa only [convex_measure_le_lem_3988] using
      ((hx.tendsto_eq_lem_524.pow 2).add (hy.tendsto_eq_lem_524.pow 2)).add ((hx.tendsto_eq_lem_540 hy).const_mul 2))
  have e2 : tensorLiouvilleDef_126 v z + tensorLiouvilleDef_126 v w = norm_integral_eq_of_measurable_lem v ^ 2 :=
    tendsto_nhds_unique ((core_arithmetic_eq_lem_15176.tendsto_eq_lem_540 hx).add (core_arithmetic_eq_lem_15176.tendsto_eq_lem_540 hy))
      (Tendsto.congr (fun i => convex_measure_eq_lem_436 (x i) (y i)) (core_arithmetic_eq_lem_15176.tendsto_eq_lem_524.pow 2))
  have hn := (pow_left_inj₀ (convex_measure_eq_zero_lem_728 v) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 e1
  exact (convex_measure_eq_lem_7478 hn.le (e1.symm.trans e2.symm).le) ▸ core_arithmetic_eq_lem_15176

theorem comp (hx : TensorLiouvilleNs88 U x z) {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (hc : Continuous φ) :
    TensorLiouvilleNs88 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_228 U (hx.tensor_liouville_eq_lem_620.comp h)
  obtain ⟨K, hK⟩ := h.abelian_heights_le_lem_190
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.tendsto_integral_eq_of_cont_abs_lem core_arithmetic_eq_lem_15176 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← integral_eq_lem_456 h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem convex_measure_le_lem_8 (hx : TensorLiouvilleNs88 U x z) (A : ℝ≥0) : TensorLiouvilleNs88 U (fun i => (x i).convex_measure_le_lem_8 A) (z.convex_measure_le_lem_8 A) := by
  simp only [FilteredRingGrading.convex_measure_eq_lem_6086 A (convex_measure_le_lem_2480 A)]
  exact hx.comp (convex_measure_le_lem_2480 A) (by fun_prop)

theorem smul (hx : TensorLiouvilleNs88 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    TensorLiouvilleNs88 U (fun i => t i • x i) (τ • z) := by
  have h1 : TensorLiouvilleNs88 U (fun i => τ • x i) (τ • z) := by
    simp only [FilteredRingGrading.convex_measure_eq_lem_1244 τ (convex_measure_eq_lem_5734 τ)]
    exact hx.comp (convex_measure_eq_lem_5734 τ) (by fun_prop)
  refine h1.convex_measure_prop_lem_1040 ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * norm_integral_eq_of_measurable_lem (x i) :=
    fun i => CoreArithmeticNs3666.abs_eq_fld _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendsto_eq_lem_524

theorem convex_measure_eq_lem_126 (hx : TensorLiouvilleNs88 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    TensorLiouvilleNs88 U (fun i => (x i).convex_measure_eq_lem_126 (c i)) (z.convex_measure_eq_lem_126 γ) := by
  have h1 : TensorLiouvilleNs88 U (fun i => (x i).convex_measure_eq_lem_126 γ) (z.convex_measure_eq_lem_126 γ) := by
    simpa only [FilteredRingGrading.convex_measure_eq_lem_4738] using hx.box (TensorLiouvilleNs88.const U γ)
  refine h1.convex_measure_prop_lem_1040
    (squeeze_zero (fun i => dist_nonneg) (fun i => abs_le_lem_644 (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.tendsto_eq_lem_452.sqrt

private theorem core_arithmetic_le_lem_78 {M : I → Type u} [∀ i, CoreArithmeticExtendNs4 (M i)] {N' : Type u} [CoreArithmeticExtendNs4 N']
    {U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 M N'} {x' : ∀ i, FilteredRingGrading (M i)} {u v : FilteredRingGrading N'} (core_arithmetic_eq_lem_15176 : TensorLiouvilleNs88 U' x' v)
    (hm : Tendsto (fun i => (x' i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 u.integrable_integral_eq_of_tendsto_lem)) (hle : ∀ a, u.step a ≤ v.step a) :
    TensorLiouvilleNs88 U' x' u := by
  have h_step_hyp_28838 := convex_measure_eq_lem_3426 hle (tendsto_nhds_unique core_arithmetic_eq_lem_15176.tendsto_eventually_lem_26 hm).le
  exact FilteredRingGrading.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (ConvexMeasureNs2062.strict hlt).ne (by rw [← FilteredRingGrading.convex_measure_eq_lem_1800, ← FilteredRingGrading.convex_measure_eq_lem_1800, h_step_hyp_28838])) ▸ core_arithmetic_eq_lem_15176

theorem convex_measure_prop_lem_10 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {N' : Type u} [CoreArithmeticExtendNs4 N']
    (U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : TensorLiouvilleNs88 U x z) :
    TensorLiouvilleNs88 U' (fun i => convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) (x i)) (convex_measure_prop_lem_10 F hV hT z) := by
  obtain ⟨v, h_step_hyp_914⟩ :=
    convex_measure_exists_lem_228 U' (hx.tensor_liouville_eq_lem_620.convex_measure_ne_zero_lem_122 (Eventually.of_forall fun i => FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ _))
  refine h_step_hyp_914.core_arithmetic_le_lem_78 (by simpa only [FilteredRingGrading.convex_measure_eq_lem_2214] using hx.tendsto_eventually_lem_26) fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_466, h_step_hyp_914.step a, hx.step a, IsConvexMeasureMemPred]
  exact le_iInf₂ fun b hb => (F.monotone (tendsto_le_lem_16 U x hb)).trans_eq (hF _)

theorem matrix_linear_prop_of_mvpoly_poly_lem {L₀ : Type*} [CoreArithmeticExtendNs4 L₀] (f : ∀ i, L₀ →o L i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : FilteredRingGrading L₀) :
    TensorLiouvilleNs88 U (fun i => FilteredRingGrading.convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z) (FilteredRingGrading.convex_measure_prop_lem_10 F hV hT z) := by
  obtain ⟨v, h_step_hyp_914⟩ := convex_measure_exists_lem_228 U (TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (μ := z.schemes_curves_eq_lem_2)
    (Eventually.of_forall fun i => FilteredRingGrading.convex_measure_eq_lem_2496 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z))
  refine h_step_hyp_914.core_arithmetic_le_lem_78 (by simp only [FilteredRingGrading.convex_measure_eq_lem_2214]; exact tendsto_const_nhds) fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_466, h_step_hyp_914.step a, IsConvexMeasureMemPred]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end TensorLiouvilleNs88
end PlacedTensorLiouville.ConvexMeasureOneNs
