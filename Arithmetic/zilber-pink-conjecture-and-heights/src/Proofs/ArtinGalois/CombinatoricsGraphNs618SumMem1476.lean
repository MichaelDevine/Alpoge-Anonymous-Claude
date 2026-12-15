module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_mem_lem_1476 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {p : L × L} (hp : p ≠ 0) :
    h.height_2 (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -h.sumDef_304 ((E.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (E.PolynomialRingsNs1248 - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E.toData2 hp
  set y := E.matrixLinearDef_38.convex_measure_eq_lem_120 p with hy
  set R := E.PolynomialRingsNs1248 with hR
  have h0 : h.sumDef_304 (⊤ : h.W.M.Sub Unit) = 0 := Ext.artin_galois_eq_zero_lem_414 h.toExt
  have h1 : h.sumDef_304 (⊥ : h.W.M.Sub Unit) = 0 := Ext.sum_eq_zero_lem_260 h.toExt
  have h_step_hyp_6472 : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.sumDef_304 (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.sumDef_304 (y.step n) := by
    rw [← h_step_hyp_6472, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have matrix_linear_exists_lem_288 : ∀ a : ℝ, h.sumDef_304 (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.sumDef_304 (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.sumDef_304 (y.step n)) a =
        if ⌈a⌉ = n then h.sumDef_304 (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨h_eq_hyp_8490, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.sumDef_304 (y.step a))]
    by_cases core_arithmetic_prop_lem_2620 : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos core_arithmetic_prop_lem_2620]
    · rw [if_neg core_arithmetic_prop_lem_2620]
      rw [Finset.mem_Ioc] at core_arithmetic_prop_lem_2620
      rcases not_and_or.1 core_arithmetic_prop_lem_2620 with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have IsSumExistsPred28 : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti IsSumExistsPred28)
        rw [this, h1]
  rw [show h.height_2 y = -∫ a, h.sumDef_304 (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall matrix_linear_exists_lem_288)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end AnalyticZeroFree.Field.ArtinGaloisNs2278
