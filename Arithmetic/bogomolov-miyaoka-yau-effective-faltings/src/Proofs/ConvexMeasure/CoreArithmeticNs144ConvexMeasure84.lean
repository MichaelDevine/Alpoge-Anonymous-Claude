import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs2236

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def convexMeasureDef_84 (θ : Space2 n → ℂ) (j k : Fin n) (z : Space2 n) : Space2 n :=
  conj (derivDef_32 θ z (convexMeasureDef_898 j)) • convexMeasureDef_898 k - conj (derivDef_32 θ z (convexMeasureDef_898 k)) • convexMeasureDef_898 j

lemma convex_measure_eq_lem_4550 (w : Space2 n) (θ : Space2 n → ℂ) (j k : Fin n) (z : Space2 n) :
    mvpoly_poly_eq_lem_28 w (convexMeasureDef_84 θ j k z) = w k * derivDef_32 θ z (convexMeasureDef_898 j) - w j * derivDef_32 θ z (convexMeasureDef_898 k) := by
  simp [mvpoly_poly_eq_lem_28, convexMeasureDef_84, convexMeasureDef_898, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def polynomial_rings_eq_lem_3136 (C : CoreArithmeticNs1474 Y n) : Set (Y → Space2 n) :=
  {t | ∃ (O : Set (Space2 n)) (σ : Space2 n → Y) (θ : Space2 n → ℂ) (j k : Fin n),
    C.IsDiffOnDiffMemPred O σ ∧ IsSuppSubsetPred4 O θ ∧ t = C.lift O σ (convexMeasureDef_84 θ j k)}

lemma integral_eq_lem_44 (C : CoreArithmeticNs1474 Y n) (hG : C.CoreArithmeticNs3170) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) {O : Set (Space2 n)}
    {σ : Space2 n → Y} (hs : C.IsDiffOnDiffMemPred O σ) (f : Space2 n → Space2 n) (w : Y → Space2 n) :
    ∫ x, mvpoly_poly_eq_lem_28 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, mvpoly_poly_eq_lem_28 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.deriv_sum_eq_of_analytic_lem O σ hs).1.measurableSet
  have h_eq_hyp_9734 : (fun x => mvpoly_poly_eq_lem_28 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => mvpoly_poly_eq_lem_28 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [CoreArithmeticNs1474.lift, Set.indicator_of_mem hx]
    · simp [CoreArithmeticNs1474.lift, Set.indicator_of_notMem hx, mvpoly_poly_eq_lem_28]
  rw [h_eq_hyp_9734, integral_indicator hmeas, (hm.deriv_sum_eq_of_analytic_lem ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma integral_eq_lem_442 (C : CoreArithmeticNs1474 Y n) (hG : C.CoreArithmeticNs3170) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) {O : Set (Space2 n)}
    {σ : Space2 n → Y} (hs : C.IsDiffOnDiffMemPred O σ) (θ : Space2 n → ℂ) (j k : Fin n) (w : Y → Space2 n) :
    ∫ x, mvpoly_poly_eq_lem_28 (w x) (C.lift O σ (convexMeasureDef_84 θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * derivDef_32 θ y (convexMeasureDef_898 j) - w (σ y) j * derivDef_32 θ y (convexMeasureDef_898 k)) := by
  rw [integral_eq_lem_44 C hG hm hg hs]
  simp only [convex_measure_eq_lem_4550]

lemma integral_eq_zero_lem_38 (C : CoreArithmeticNs1474 Y n) (hG : C.CoreArithmeticNs3170) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) {v : Y → Space2 n}
    (core_arithmetic_eq_lem_15176 : C.Closed2 v) : ∀ t ∈ polynomial_rings_eq_lem_3136 C, ∫ x, mvpoly_poly_eq_lem_28 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_eq_lem_442 C hG hm hg hs]
  have h := core_arithmetic_eq_lem_15176 O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma convex_measure_prop_of_integral_lem_4 (C : CoreArithmeticNs1474 Y n) (hG : C.CoreArithmeticNs3170) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) {α : Y → Space2 n}
    (hα : ∀ t ∈ polynomial_rings_eq_lem_3136 C, ∫ x, mvpoly_poly_eq_lem_28 (α x) (t x) ∂C.μ = 0) : C.Closed2 α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_eq_lem_442 C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma supp_subset_lem_48 (h_step_hyp_7254 : PolynomialRingsNs544) {O : Set (Space2 n)} (hO : IsOpen O) {θ : Space2 n → ℂ}
    (hθ : IsSuppSubsetPred4 O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (convexMeasureDef_84 θ j k) ∧ HasCompactSupport (convexMeasureDef_84 θ j k) ∧
      tsupport (convexMeasureDef_84 θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, IsSuppSubsetPred4 O (fun z => conj (derivDef_32 θ z (convexMeasureDef_898 i))) := fun i =>
    (h_step_hyp_7254.parts n O (fun _ => 1) (fun z => derivDef_32 θ z (convexMeasureDef_898 i)) 0 hO contDiffOn_const
      (h_step_hyp_7254.parts n O (fun _ => 1) θ (convexMeasureDef_898 i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => convexMeasureDef_898 k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => convexMeasureDef_898 j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma convex_measure_mem_lem_474 (C : CoreArithmeticNs1474 Y n) (h_step_hyp_7254 : PolynomialRingsNs544) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) :
    ∀ t ∈ polynomial_rings_eq_lem_3136 C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := supp_subset_lem_48 h_step_hyp_7254 hs.1 hθ j k
  have hl := hg.lift (Space2 n) O σ (convexMeasureDef_84 θ j k) hs h1 h2 h3
  exact (hm.cont (Space2 n) _ (hg.smooth (Space2 n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma deriv_eq_lem_782 {g g' : Space2 n → ℂ} {y : Space2 n} (h : g =ᶠ[𝓝 y] g') : deriv_sum_eq_lem_42 g y = deriv_sum_eq_lem_42 g' y := by
  funext j
  simp only [deriv_sum_eq_lem_42, derivDef_32, h.fderiv_eq]

lemma convex_measure_eq_lem_4984 (h_step_hyp_7254 : PolynomialRingsNs544) {O : Set (Space2 n)} (hO : IsOpen O) {θ : Space2 n → ℂ}
    (hθ : IsSuppSubsetPred4 O θ) : IsSuppSubsetPred4 O (fun z => conj (θ z)) :=
  (h_step_hyp_7254.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma convex_measure_eq_lem_7014 (C : CoreArithmeticNs1474 Y n) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) (sumDef_264 : C.WittSubspaceWeightsNs4) (h_step_hyp_7254 : PolynomialRingsNs544)
    {O : Set (Space2 n)} {σ : Space2 n → Y} (hs : C.IsDiffOnDiffMemPred O σ) {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 O θ) :
    MemLp (C.convexMeasureDef_422 (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.Closed2 (C.convexMeasureDef_422 (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := convex_measure_eq_lem_4984 h_step_hyp_7254 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := sumDef_264.convexMeasureDef_422 _ hl.1
  have hex := sumDef_264.exact _ hf.1
  exact ⟨(hm.cont (Space2 n) _ (hg.smooth (Space2 n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma sum_integral_eq_lem_10 (C : CoreArithmeticNs1474 Y n) (hG : C.CoreArithmeticNs3170) (hm : C.ContCompactStruct) (hg : C.ConvexMeasureStruct48) (h_step_hyp_7254 : PolynomialRingsNs544)
    (h_eq_hyp_6100 : DiffSumStruct) {O : Set (Space2 n)} {σ : Space2 n → Y} (hs : C.IsDiffOnDiffMemPred O σ)
    {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 O θ) (w : Y → Space2 n) :
    ∫ x, mvpoly_poly_eq_lem_28 (C.convexMeasureDef_422 (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * derivDef_8 θ y (convexMeasureDef_898 j)) := by
  have := hG.borel
  have hc := convex_measure_eq_lem_4984 h_step_hyp_7254 hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.deriv_sum_eq_of_analytic_lem O σ hs).1.measurableSet
  have hae : (fun x => mvpoly_poly_eq_lem_28 (C.convexMeasureDef_422 (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => mvpoly_poly_eq_lem_28 (deriv_sum_eq_lem_42 (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.prop_fld_1678] with x hx
    by_cases h_eq_hyp_5250 : x ∈ σ '' O
    · rw [Set.indicator_of_mem h_eq_hyp_5250, CoreArithmeticNs1474.convexMeasureDef_422, deriv_eq_lem_782 ((hl.2.2 x hx).1 h_eq_hyp_5250)]
    · rw [Set.indicator_of_notMem h_eq_hyp_5250, CoreArithmeticNs1474.convexMeasureDef_422, deriv_eq_lem_782 ((hl.2.2 x hx).2 h_eq_hyp_5250)]
      simp [deriv_sum_eq_lem_42, derivDef_32, mvpoly_poly_eq_lem_28]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.deriv_sum_eq_of_analytic_lem ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, derivDef_32 (fun z => conj (θ z)) y v = conj (derivDef_8 θ y v) :=
    fun v => (h_eq_hyp_6100.star n θ y v).2
  simp only [hs.2.2.2 y hy, mvpoly_poly_eq_lem_28, deriv_sum_eq_lem_42, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end ConvexMeasureNs2236

theorem ConvexMeasureNs2236 : IsCoreArithmeticEqPred130 := by
  intro matrix_linear_eq_lem_7804 project n Y _ _ C ψ c a v b hG hψ h_step_hyp_23174 ha log_height_le_lem_26 core_arithmetic_eq_lem_15176 hvc
  have hg : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ n Y C hG
  have hm : C.ContCompactStruct := matrix_linear_eq_lem_7804.mass n Y C hG
  have sumDef_264 : C.WittSubspaceWeightsNs4 := matrix_linear_eq_lem_7804.form n Y C hG
  obtain ⟨α, h_step_hyp_9590, h_mem_hyp_3982, h_le_hyp_7408, h_step_hyp_4492⟩ := project n Y C.μ ψ c (ConvexMeasureNs2236.polynomial_rings_eq_lem_3136 C)
    a (hm.cont ℝ ψ hψ).1 (hm.prop_fld_1678.mono fun x hx => h_step_hyp_23174 x hx)
    (ConvexMeasureNs2236.convex_measure_mem_lem_474 C matrix_linear_eq_lem_7804.second hm hg) ha
  refine ⟨α, h_step_hyp_9590, ConvexMeasureNs2236.convex_measure_prop_of_integral_lem_4 C hG hm hg h_mem_hyp_3982, ?_, h_le_hyp_7408,
    h_step_hyp_4492 v core_arithmetic_eq_lem_15176 (ConvexMeasureNs2236.integral_eq_zero_lem_38 C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, polynomial_rings_eq_lem_148⟩ := ConvexMeasureNs2236.convex_measure_eq_lem_7014 C hm hg sumDef_264 matrix_linear_eq_lem_7804.second hs hθ
  have key := h_step_hyp_4492 _ hL (ConvexMeasureNs2236.integral_eq_zero_lem_38 C hG hm hg polynomial_rings_eq_lem_148)
  rw [ConvexMeasureNs2236.sum_integral_eq_lem_10 C hG hm hg matrix_linear_eq_lem_7804.second matrix_linear_eq_lem_7804.first hs hθ,
    ConvexMeasureNs2236.sum_integral_eq_lem_10 C hG hm hg matrix_linear_eq_lem_7804.second matrix_linear_eq_lem_7804.first hs hθ] at key
  have artin_galois_eq_lem_4406 := (starRingEnd ℂ).injective key
  rw [log_height_le_lem_26 O σ hs θ hθ]
  simp only [Function.comp_apply] at artin_galois_eq_lem_4406 ⊢
  rw [artin_galois_eq_lem_4406]

end Arithmetic2.MilnorWood.CoreArithmeticNs144
