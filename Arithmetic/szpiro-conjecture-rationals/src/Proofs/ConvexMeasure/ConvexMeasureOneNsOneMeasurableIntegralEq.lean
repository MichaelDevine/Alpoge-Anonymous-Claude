module

public import Proofs.ConvexMeasure.ConvexMeasureOneNsOneNormAbsLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureOneNs
universe u
open CoreArithmeticNs3666 FilteredRingGrading

section One
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem measurable_integral_eq_of_cont_lem (x : FilteredRingGrading L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.schemes_curves_eq_lem_2 = ∫ p, f p.1 ∂complex_analytic_eq_lem_698 x x := by
  rw [← convex_measure_eq_lem_5260 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem convex_measure_eq_lem_3378 : ConvexMeasureNs412 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem convex_measure_eq_lem_5734 (t : ℝ≥0) : ConvexMeasureNs412 fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem convex_measure_le_lem_2480 (A : ℝ≥0) : ConvexMeasureNs412 fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem integral_eq_lem_456 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x y : FilteredRingGrading L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← convex_measure_eq_lem_92 convex_measure_eq_lem_3378 y]
  rw [integral_eq_lem_174, convex_measure_eq_lem_5052, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem abs_le_lem_644 (x : FilteredRingGrading L) (c d : ℝ) : dist (x.convex_measure_eq_lem_126 c) (x.convex_measure_eq_lem_126 d) ≤ |c - d| * √(mass_2 L) :=
  convex_measure_le_lem_1622 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem convex_measure_eq_lem_436 (x y : FilteredRingGrading L) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = tensorLiouvilleDef_126 (x ⊞₂ y) x + tensorLiouvilleDef_126 (x ⊞₂ y) y := by
  have h₁ := convex_measure_le_lem_3588 x y
  have h₂ := convex_measure_le_lem_3588 y x
  rw [convex_measure_eq_lem_5090 y x] at h₂
  rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  {U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N} {x y : ∀ i, FilteredRingGrading (L i)} {z w : FilteredRingGrading N}

namespace TensorLiouvilleNs88

theorem tendsto_integral_eq_of_cont_abs_lem_4 (hx : TensorLiouvilleNs88 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).schemes_curves_eq_lem_2) 𝒰 (𝓝 (∫ a, f a ∂z.schemes_curves_eq_lem_2)) := by
  have val_fld_5594 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [measurable_integral_eq_of_cont_lem _ hf]
  exact hx.tendsto_integral_eq_of_cont_abs_lem hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) val_fld_5594)

theorem tendsto_eq_lem_540 (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) : Tendsto (fun i => tensorLiouvilleDef_126 (x i) (y i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 z w)) := by
  simp only [integral_eq_lem_164]
  refine hx.tendsto_integral_eq_of_cont_abs_lem hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_eq_lem_524 (hx : TensorLiouvilleNs88 U x z) : Tendsto (fun i => norm_integral_eq_of_measurable_lem (x i)) 𝒰 (𝓝 (norm_integral_eq_of_measurable_lem z)) := by
  simpa only [convex_measure_eq_zero_lem_266, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)] using (hx.tendsto_eq_lem_540 hx).sqrt

theorem tendsto_eq_lem_554 (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [convex_measure_eq_zero_lem_266, ← abs_le_lem_16, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_eq_lem_540 hx).add (hy.tendsto_eq_lem_540 hy)).sub ((hx.tendsto_eq_lem_540 hy).const_mul 2)).sqrt

theorem tendsto_eventually_lem_26 (hx : TensorLiouvilleNs88 U x z) : Tendsto (fun i => (x i).integrable_integral_eq_of_tendsto_lem) 𝒰 (𝓝 z.integrable_integral_eq_of_tendsto_lem) :=
  hx.tendsto_integral_eq_of_cont_abs_lem_4 continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : TensorLiouvilleNs88 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : TensorLiouvilleNs88 U y z :=
  ⟨hx.tensor_liouville_eq_lem_620.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.core_arithmetic_eq_lem_25524 (h.mono fun i hi => by rw [hi])⟩

theorem core_arithmetic_eq_lem_22936 (hx : TensorLiouvilleNs82 𝒰 x) (h : ∀ a, IsConvexMeasureEqPred14 U x a = z.step a) : TensorLiouvilleNs88 U x z :=
  ⟨hx, fun a => by simp only [IsConvexMeasureMemPred, h, ← z.left]⟩

theorem convex_measure_prop_lem_1040 (hx : TensorLiouvilleNs88 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : TensorLiouvilleNs88 U y z := by
  obtain ⟨w, hy⟩ := convex_measure_exists_lem_228 U (x := y) <| TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε =>
    ⟨x, hx.tensor_liouville_eq_lem_620, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_eq_lem_554 hy) h)]

theorem propIndicator (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) (S : ∀ i, L i) : TensorLiouvilleNs88 U (fun i => propIndicator (S i)) (propIndicator (U.cls S)) := by
  refine core_arithmetic_eq_lem_22936 (TensorLiouvilleNs82.convex_measure_le_lem_4340 (R := 1) (.of_forall fun i => ⟨fun a ha => convex_measure_le_lem_3596 _ (by linarith),
    fun a ha => convex_measure_eq_lem_5914 _ ha⟩)) fun a => ?_
  simp only [IsConvexMeasureEqPred14, convex_measure_le_lem_1502]
  split_ifs
  exacts [U.tensor_liouville_eq_lem_266, rfl, U.tensor_liouville_exists_lem_110]

theorem const (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) (c : ℝ) : TensorLiouvilleNs88 U (fun _ => const c) (const c) := by
  refine core_arithmetic_eq_lem_22936 (TensorLiouvilleNs82.convex_measure_le_lem_4340 (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => convex_measure_lt_lem_302 (ha.trans (neg_abs_le c)),
      fun a ha => convex_measure_le_lem_886 ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [IsConvexMeasureEqPred14, convex_measure_le_lem_3048]
  split_ifs
  exacts [U.tensor_liouville_eq_lem_266, U.tensor_liouville_exists_lem_110]

theorem box (hx : TensorLiouvilleNs88 U x z) (hy : TensorLiouvilleNs88 U y w) : TensorLiouvilleNs88 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_228 U (hx.tensor_liouville_eq_lem_620.box hy.tensor_liouville_eq_lem_620)
  have norm : norm_integral_eq_of_measurable_lem v ^ 2 = norm_integral_eq_of_measurable_lem (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (core_arithmetic_eq_lem_15176.tendsto_eq_lem_524.pow 2) ?_
    simp only [convex_measure_le_lem_3988]
    exact ((hx.tendsto_eq_lem_524.pow 2).add (hy.tendsto_eq_lem_524.pow 2)).add ((hx.tendsto_eq_lem_540 hy).const_mul 2)
  have prod : norm_integral_eq_of_measurable_lem v ^ 2 = tensorLiouvilleDef_126 v z + tensorLiouvilleDef_126 v w := by
    refine tendsto_nhds_unique (core_arithmetic_eq_lem_15176.tendsto_eq_lem_524.pow 2) ?_
    simp only [convex_measure_eq_lem_436]
    exact (core_arithmetic_eq_lem_15176.tendsto_eq_lem_540 hx).add (core_arithmetic_eq_lem_15176.tendsto_eq_lem_540 hy)
  rwa [← convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : TensorLiouvilleNs88 U x z) {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (hc : Continuous φ) :
    TensorLiouvilleNs88 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := convex_measure_exists_lem_228 U (hx.tensor_liouville_eq_lem_620.comp h)
  obtain ⟨C, hC⟩ := h.abelian_heights_le_lem_190
  have lim := hx.tendsto_integral_eq_of_cont_abs_lem core_arithmetic_eq_lem_15176 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← integral_eq_lem_456 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem convex_measure_le_lem_8 (hx : TensorLiouvilleNs88 U x z) (A : ℝ≥0) : TensorLiouvilleNs88 U (fun i => (x i).convex_measure_le_lem_8 A) (z.convex_measure_le_lem_8 A) := by
  simpa only [convex_measure_eq_lem_6086 A (convex_measure_le_lem_2480 A)] using hx.comp (convex_measure_le_lem_2480 A) (by fun_prop)

theorem smul (hx : TensorLiouvilleNs88 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    TensorLiouvilleNs88 U (fun i => t i • x i) (τ • z) := by
  have fixed : TensorLiouvilleNs88 U (fun i => τ • x i) (τ • z) := by
    simpa only [convex_measure_eq_lem_1244 τ (convex_measure_eq_lem_5734 τ)] using hx.comp (convex_measure_eq_lem_5734 τ) (by fun_prop)
  refine fixed.convex_measure_prop_lem_1040 ?_
  simpa only [CoreArithmeticNs3666.abs_eq_fld, sub_self, abs_zero, zero_mul, norm_integral_eq_of_measurable_lem] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_eq_lem_524

theorem convex_measure_eq_lem_126 (hx : TensorLiouvilleNs88 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    TensorLiouvilleNs88 U (fun i => (x i).convex_measure_eq_lem_126 (c i)) (z.convex_measure_eq_lem_126 γ) := by
  have fixed : TensorLiouvilleNs88 U (fun i => (x i).convex_measure_eq_lem_126 γ) (z.convex_measure_eq_lem_126 γ) := by
    simpa only [convex_measure_eq_lem_4738] using hx.box (const U γ)
  refine fixed.convex_measure_prop_lem_1040 (squeeze_zero (fun _ => dist_nonneg) (fun i => abs_le_lem_644 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_eq_lem_452.sqrt

theorem convex_measure_prop_lem_10 {L' : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L' i)] {N' : Type u} [CoreArithmeticExtendNs4 N'] (U' : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : TensorLiouvilleNs88 U x z) : TensorLiouvilleNs88 U' (fun i => convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) (x i)) (convex_measure_prop_lem_10 F hV hT z) := by
  refine ⟨hx.tensor_liouville_eq_lem_620.convex_measure_ne_zero_lem_122 (.of_forall fun i => convex_measure_eq_lem_2496 _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => IsConvexMeasureEqPred14 U x b :=
    Antitone.directed_ge fun _ _ h => convex_measure_eq_lem_2884 U x h
  rw [convex_measure_eq_lem_466, hx.step, IsConvexMeasureMemPred, IsConvexMeasureMemPred, iInf_subtype', iInf_subtype',
    CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_6 F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem matrix_linear_prop_of_mvpoly_poly_lem {L₀ : Type*} [CoreArithmeticExtendNs4 L₀] (f : ∀ i, L₀ →o L i) (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : FilteredRingGrading L₀) :
    TensorLiouvilleNs88 U (fun i => FilteredRingGrading.convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z) (FilteredRingGrading.convex_measure_prop_lem_10 F hV hT z) :=
  core_arithmetic_eq_lem_22936 (TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (.of_forall fun _ => convex_measure_eq_lem_2496 _ _ _ _)) fun _ => (hF _).symm

end TensorLiouvilleNs88
end PlacedTensorLiouville.ConvexMeasureOneNs
