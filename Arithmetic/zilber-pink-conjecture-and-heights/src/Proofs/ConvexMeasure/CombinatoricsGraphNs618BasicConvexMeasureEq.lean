module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneMeasurableIntegralEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part4
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ConvexMeasureBasicNs2
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem convex_measure_eq_lem_1214 : mass_2 (h.W.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass

theorem convex_measure_eq_lem_2374 : h.W.ConvexMeasureNs104 (⊤ : h.W.M.Sub Unit) := CoreArithmeticNs170.ConvexMeasureNs104.gen h.W.convex_measure_mem_lem_316

theorem convex_measure_exists_lem_242 : h.W.ConvexMeasureNs104 (⊥ : h.W.M.Sub Unit) := CoreArithmeticNs170.ConvexMeasureNs104.bot Unit

theorem convex_measure_prop_lem_1726 (hy : h.ConvexMeasureReductionNs2 y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.ConvexMeasureReductionNs2 w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact convex_measure_eq_lem_2374 h
    · rw [e]; exact convex_measure_exists_lem_242 h
    · rw [← e]; exact hy.2 b

theorem polynomial_rings_exists_of_prime_lem_8 : h.ConvexMeasureReductionNs2 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs
    · exact convex_measure_eq_lem_2374 h
    · exact convex_measure_exists_lem_242 h

theorem integrable_le_lem_2 (hy : h.ConvexMeasureReductionNs2 y) : Integrable fun a => h.sumDef_304 (y.step a) := by
  exact FilteredRingGrading.integrable_eq_lem_136 hy.1 (fun S => h.sumDef_304 S) h.sum_eq_zero_lem_260 h.artin_galois_eq_zero_lem_414

theorem sum_le_lem_770 (hy : h.ConvexMeasureReductionNs2 y) : 0 ≤ h.height_2 y := by
  unfold Ext.height_2
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.artin_galois_le_lem_2254 _ (hy.2 a)

theorem log_height_eq_zero_lem_44 : h.height_2 0 = 0 := by
  have e : ∀ a, h.sumDef_304 ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs
    · exact h.artin_galois_eq_zero_lem_414
    · exact h.sum_eq_zero_lem_260
  simp [Ext.height_2, e]

theorem convex_measure_eq_lem_6412 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : h.ConvexMeasureReductionNs2 y) : h.height_2 (h.W.matrix_linear_eq_lem_120 g y) = h.height_2 y := by
  unfold Ext.height_2
  congr 2
  funext a
  rw [h.W.convex_measure_eq_lem_2926]
  exact h.artin_galois_eq_lem_8458 g _ (hy.2 a)

theorem convex_measure_exists_lem_176 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.height_2 ((ξ • y).convex_measure_eq_lem_126 c) = ξ * h.height_2 y := by
  unfold Ext.height_2
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.sumDef_304 ((((0 : ℝ≥0) • y).convex_measure_eq_lem_126 c).step a) = 0 := fun a => by
      rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, ← FilteredRingGrading.convex_measure_eq_lem_136, FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs
      · exact h.artin_galois_eq_zero_lem_414
      · exact h.sum_eq_zero_lem_260
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.sumDef_304 (((ξ • y).convex_measure_eq_lem_126 c).step a) = h.sumDef_304 (y.step ((a - c) / ξ)) := fun a => by
      rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.sumDef_304 (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.sumDef_304 (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem convex_measure_eq_lem_7216 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (h.W.matrix_linear_eq_lem_120 g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.convex_measure_eq_lem_2926 g y a).symm⟩
  · rw [h.W.convex_measure_eq_lem_2926]; exact (hy.2 a).arithmeticAction g

theorem convex_measure_lt_lem_70 (ξ : ℝ≥0) (c : ℝ) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 ((ξ • y).convex_measure_eq_lem_126 c) := by
  refine convex_measure_prop_lem_1726 h hy fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, ← FilteredRingGrading.convex_measure_eq_lem_136, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem convex_measure_eq_lem_5512 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (y.convex_measure_prop_lem δ θ hδ) := by
  refine convex_measure_prop_lem_1726 h hy fun a => ?_
  rw [FilteredRingGrading.convex_measure_eq_lem_5548]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem convex_measure_eq_lem_4956 (a : ℝ≥0) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 a) := by
  refine convex_measure_prop_lem_1726 h hy fun b => ?_
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem abs_le_lem_2318 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) : h.ConvexMeasureReductionNs2 (y ⊞₂ z) := by
  exact ⟨FilteredRingGrading.convex_measure_finite_lem_4 hy.1 hz.1, FilteredRingGrading.convex_measure_mem_lem_302 (𝒟 := {U | h.W.ConvexMeasureNs104 U})
    (fun s hs hsub => ConvexMeasureNs826.abs_mem_lem_34 hs hsub) (fun s hs hsub => ConvexMeasureNs826.abs_eq_lem_496 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem convex_measure_le_lem_2430 (hy : h.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : h.height_2 (y.convex_measure_le_lem_8 a) ≤ h.height_2 y := by
  unfold Ext.height_2
  rw [neg_le_neg_iff]
  refine integral_mono (integrable_le_lem_2 h hy) (integrable_le_lem_2 h (convex_measure_eq_lem_4956 h a hy)) fun b => ?_
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · rw [h.artin_galois_eq_zero_lem_414]; exact h.artin_galois_le_lem_2254 _ (hy.2 b)
  · exact le_rfl
  · rw [h.sum_eq_zero_lem_260]; exact h.artin_galois_le_lem_2254 _ (hy.2 b)

theorem convex_measure_exists_lem_156 (hy : h.ConvexMeasureReductionNs2 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.height_2 (y.convex_measure_prop_lem δ θ hδ) ≤ h.height_2 y := by
  obtain ⟨θ, hθ, hle⟩ := FilteredRingGrading.integral_exists_lem_4 hy.1 hδ (fun S => -h.sumDef_304 S) (by simp [h.sum_eq_zero_lem_260])
    (by simp [h.artin_galois_eq_zero_lem_414]) (fun a => neg_nonneg.2 (h.artin_galois_le_lem_2254 _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.height_2, integral_neg, neg_le_neg_iff] using hle

theorem convex_measure_eq_lem_6692 (c : ℝ) (y : h.W.M.F) : h.height_2 (y.convex_measure_eq_lem_126 c) = h.height_2 y := by
  simpa using convex_measure_exists_lem_176 h 1 c y

theorem convex_measure_eq_lem_2058 (c : ℝ) (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (y.convex_measure_eq_lem_126 c) := by
  simpa using convex_measure_lt_lem_70 h 1 c hy

theorem galois_le_lem_8 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {R : ℝ} (hy : ConvexMeasureExactNs y R) : ConvexMeasureExactNs (h.W.matrix_linear_eq_lem_120 g y) R := by
  refine ⟨by rw [h.W.convex_measure_eq_lem_2926, hy.1]; simp, fun a ha => by rw [h.W.convex_measure_eq_lem_2926, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem mvpoly_poly_eq_lem_20 : h.IsRat 0 0 0 := by
  refine ⟨polynomial_rings_exists_of_prime_lem_8 h, FilteredRingGrading.convex_measure_eq_zero_lem_854, ⟨by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168], fun a ha => ?_⟩, (log_height_eq_zero_lem_44 h).le⟩
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg (not_le.2 ha)]

theorem matrix_linear_eq_lem_120 (hr : h.IsRat y R B) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : h.IsRat (h.W.matrix_linear_eq_lem_120 g y) R B := by
  refine ⟨convex_measure_eq_lem_7216 h g hr.fin, ?_, galois_le_lem_8 h g hr.range, ?_⟩
  · rw [h.W.convex_measure_eq_lem_6816]; exact hr.mean
  · rw [convex_measure_eq_lem_6412 h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using convex_measure_lt_lem_70 h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [FilteredRingGrading.integral_le_lem_12, hr.mean, mul_zero]
  · have e := convex_measure_exists_lem_176 h c 0 y
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem matrix_linear_eq_lem_3254 (hy : h.ConvexMeasureReductionNs2 y) (hR : ConvexMeasureExactNs y R) : h.IsRat y.matrix_linear_eq_lem_3254 (R + |y.integrable_integral_eq_of_tendsto_lem|) (h.height_2 y) := by
  have hr := hR.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)
  rw [abs_neg] at hr
  exact ⟨convex_measure_eq_lem_2058 h _ hy, FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_1214 h) y, hr, (convex_measure_eq_lem_6692 h _ y).le⟩

theorem convex_measure_le_lem_8 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (a + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem|) B := by
  exact mono (matrix_linear_eq_lem_3254 (convex_measure_eq_lem_4956 h a hr.fin) (convex_measure_eq_lem_1712 a y)) le_rfl ((convex_measure_le_lem_2430 h hr.fin a).trans hr.ht)

theorem convex_measure_prop_lem (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w δ R' ∧ h.height_2 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := convex_measure_exists_lem_156 h hr.fin hδ
  have hm := convex_measure_eq_lem_1214 h
  have hW : y.ConvexMeasureNs78 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := FilteredRingGrading.convex_measure_prop_lem_984 hδ hW hθ
  set r := y.convex_measure_prop_lem δ θ hδ
  refine ⟨r.convex_measure_eq_lem_126 (-θ), convex_measure_eq_lem_2058 h _ (convex_measure_eq_lem_5512 h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact ConvexMeasureExactNs.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [convex_measure_eq_lem_6692]; exact hle.trans hr.ht
  · have d1 := ConvexMeasureOneNs.abs_le_lem_644 r (-θ) 0
    have d2 := FilteredRingGrading.convex_measure_le_lem_3330 hδ y (θ := θ)
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.convex_measure_eq_lem_126 (-θ)) r y
    rw [dist_comm r y] at this
    have h_step_hyp_27092 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := ConvexMeasureOneNs.abs_le_lem_644 r (-θ) 0
    have d2 := FilteredRingGrading.convex_measure_le_lem_3330 hδ y (θ := θ)
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.convex_measure_eq_lem_126 (-θ)) r y
    rw [dist_comm r y] at this
    have h_step_hyp_27092 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := FilteredRingGrading.abs_le_lem_2170 hm (r.convex_measure_eq_lem_126 (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end AnalyticZeroFree.Field.ConvexMeasureBasicNs2
