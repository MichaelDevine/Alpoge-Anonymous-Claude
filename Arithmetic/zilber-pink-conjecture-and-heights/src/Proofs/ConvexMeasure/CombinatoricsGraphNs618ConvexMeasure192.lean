module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem convex_measure_prop_lem_192 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R S : ℝ} (h : ConvexMeasureNs1194 y δ R) (hRS : R ≤ S) :
    ConvexMeasureNs1194 y δ S := by
  unfold ConvexMeasureNs1194 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem convex_measure_iff_lem_334 {L : Type} [CoreArithmeticExtendNs4 L] {δ : ℝ} (hδ : 0 < δ) : ConvexMeasureNs1194 (0 : FilteredRingGrading L) δ 0 := by
  unfold ConvexMeasureNs1194
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_pos (by norm_num)]
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg (not_le.2 ha)]

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.abs_le_lem_1328 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.ConvexMeasureNs14 x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_eq_hyp_8354⟩ := hy₀.convex_measure_prop_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_eq_hyp_8354⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold ConvexMeasureNs1194
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem CombinatoricsGraphNs232.artin_galois_le_of_log_sum_lem_2 {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (polynomial_rings_eq_lem_7266 : w.A.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : w.A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ S) (hz : ConvexMeasureNs1194 z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.suppSumDef P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) ^ 2 ≤ 8 * S * w.A.suppSumDef P y z := by
  refine ⟨?_, ?_, fun P => (ConvexMeasureNs62.convex_measure_le_of_prime_lem_20 w.d hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz P).1⟩
  · have h := ConvexMeasureNs62.log_le_lem_1104 w.d (MatrixLinearNs110.ConvexMeasureNs.triv w.A) w.witt_subspace_eq_of_mvpoly_poly_lem_350.box hδ hS polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
    simpa only [ConvexMeasureNs62.convex_measure_eq_zero_lem_158] using h
  · intro s
    have prod_prop_lem := w.witt_subspace_eq_of_mvpoly_poly_lem_350.box y z δ S hδ hS polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
    have hsum := ConvexMeasureNs62.log_prime_eq_lem_8 w.d hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
    have hD := ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16)
    have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.suppSumDef P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.suppSumDef P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (diff_on_diff_exists_lem_8 P) (MatrixLinearNs110.matrix_linear_le_lem_1636 P y z))
    have h2 : ∑ P ∈ s, w.A.suppSumDef P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.suppSumDef P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold ConvexMeasureNs62.logPrimeSumDef_4 at prod_prop_lem
    linarith

end AnalyticZeroFree
