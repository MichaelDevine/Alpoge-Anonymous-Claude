module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs1074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z z' : M.F} {R : ℕ}

theorem sum_mem_lem_880 (hz : ConvexMeasureNs836 z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem convex_measure_mem_lem_326 (hz : ConvexMeasureNs836 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem convex_measure_lt_lem_272 (hz : ConvexMeasureNs836 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem convex_measure_eq_zero_lem_174 (hz : ConvexMeasureNs836 z R) (m : ℤ) : z.schemes_curves_eq_lem_2 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      FilteredRingGrading.convex_measure_eq_lem_1800, FilteredRingGrading.convex_measure_eq_lem_1800, step, sub_self]

variable (h : FilteredRingGrading.ConvexMeasureShiftNs z z') (hz : ConvexMeasureNs836 z R)
include h hz

theorem convex_measure_eq_lem_2758 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  convex_measure_lt_lem_272 hz a ▸ h.symm.convex_measure_mem_lem_280 a

theorem convex_measure_eq_lem_2800 : ConvexMeasureNs836 z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := ConvexMeasureNs826.tendsto_eventually_lem_20 (convex_measure_eq_lem_2758 h hz a)
    have h₂ := ConvexMeasureNs826.tendsto_eventually_lem_20 (convex_measure_eq_lem_2758 h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (ConvexMeasureNs2062.convex_measure_le_lem_460 (z'.anti (Int.le_ceil a)) (by rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]; linarith)).symm
  · have := convex_measure_eq_lem_2758 h hz (-R : ℤ)
    rw [Int.ceil_intCast, convex_measure_mem_lem_326 hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := convex_measure_eq_lem_2758 h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, sum_mem_lem_880 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem convex_measure_eq_lem_5318 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := convex_measure_eq_lem_2758 h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure ConvexMeasureNs98 (z z' : M.F) (R : ℕ) (e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs z z'
  int : ConvexMeasureNs836 z R
  idem : ∀ m, e m * e m = e m
  IsAbsExistsPred156 : ∀ m : ℤ, matrixLinearDef_58 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, matrixLinearDef_58 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem convex_measure_exists_lem_208 : ∃ e, ConvexMeasureNs98 z z' R e := by
  choose e idem IsAbsExistsPred156 ker using fun m => matrix_linear_eq_lem_374 (convex_measure_eq_lem_5318 h hz m)
  exact ⟨e, h, hz, idem, IsAbsExistsPred156, ker⟩

omit h hz
def abelianHeightsDef_4 (e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (m : ℤ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := e m - e (m + 1)

namespace ConvexMeasureNs98
variable {e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282} (c : ConvexMeasureNs98 z z' R e)
include c

theorem convex_measure_eq_lem_4422 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem convex_measure_le_lem_598 (m : ℤ) : matrixLinearDef_58 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem convex_measure_le_lem_102 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (core_arithmetic_iff_lem_878 (c.idem l)).1 (by rw [c.IsAbsExistsPred156, c.IsAbsExistsPred156]; exact z.anti (Int.cast_le.2 hl))

theorem convex_measure_eq_lem_2450 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (core_arithmetic_iff_lem_878 (f := 1 - e l) (c.convex_measure_eq_lem_4422 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem polynomial_rings_eq_zero_lem_8 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  core_arithmetic_iff_lem_976.1 ((c.IsAbsExistsPred156 m).trans (convex_measure_mem_lem_326 c.int hm))

theorem schemes_curves_eq_of_matrix_lem {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (core_arithmetic_iff_lem_976.1 ((c.ker m).trans (convex_measure_mem_lem_326 (convex_measure_eq_lem_2800 c.matrix_linear_eq_lem_3368 c.int) (by omega))))).symm

theorem convex_measure_eq_zero_lem_218 {l m : ℤ} (hl : l ≤ m) : e l * abelianHeightsDef_4 e m = abelianHeightsDef_4 e m := by
  rw [abelianHeightsDef_4, mul_sub, c.convex_measure_le_lem_102 hl, c.convex_measure_le_lem_102 (by omega)]

theorem convex_measure_eq_zero_lem_1126 {l m : ℤ} (hl : m < l) : e l * abelianHeightsDef_4 e m = 0 := by
  rw [abelianHeightsDef_4, mul_sub, c.convex_measure_eq_lem_2450 hl.le, c.convex_measure_eq_lem_2450 (by omega), sub_self]

theorem convex_measure_eq_zero_lem_1008 {l m : ℤ} (hl : l ≤ m) : abelianHeightsDef_4 e m * e l = abelianHeightsDef_4 e m := by
  rw [abelianHeightsDef_4, sub_mul, c.convex_measure_eq_lem_2450 hl, c.convex_measure_eq_lem_2450 (by omega)]

theorem convex_measure_eq_zero_lem_740 {l m : ℤ} (hl : m < l) : abelianHeightsDef_4 e m * e l = 0 := by
  rw [abelianHeightsDef_4, sub_mul, c.convex_measure_le_lem_102 hl.le, c.convex_measure_le_lem_102 (by omega), sub_self]

theorem convex_measure_eq_zero_lem_588 (m : ℤ) : abelianHeightsDef_4 e m * abelianHeightsDef_4 e m = abelianHeightsDef_4 e m := by
  rw [abelianHeightsDef_4.eq_1 e m, sub_mul, ← abelianHeightsDef_4, c.convex_measure_eq_zero_lem_218 le_rfl, c.convex_measure_eq_zero_lem_1126 (by omega), sub_zero]

theorem abs_sum_eq_zero_lem_16 {l m : ℤ} (hl : l ≠ m) : abelianHeightsDef_4 e l * abelianHeightsDef_4 e m = 0 := by
  rw [abelianHeightsDef_4.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.convex_measure_eq_zero_lem_218 hl.le, c.convex_measure_eq_zero_lem_218 (by omega), sub_self]
  · rw [c.convex_measure_eq_zero_lem_1126 hl, c.convex_measure_eq_zero_lem_1126 (by omega), sub_self]

theorem sum_le_lem_734 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, abelianHeightsDef_4 e m = 1 := by
  have matrix_linear_mem_lem_122 : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, abelianHeightsDef_4 e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.schemes_curves_eq_of_matrix_lem (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, abelianHeightsDef_4]
      abel
  rw [matrix_linear_mem_lem_122 R (by omega), c.polynomial_rings_eq_zero_lem_8 (by omega), sub_zero]

theorem convex_measure_eq_lem_4258 (m : ℤ) : matrixLinearDef_58 (abelianHeightsDef_4 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have core_arithmetic_eq_lem_18070 : e m * (1 - e (m + 1)) = abelianHeightsDef_4 e m := by rw [mul_sub, mul_one, c.convex_measure_le_lem_102 (by omega), abelianHeightsDef_4]
  rw [← c.IsAbsExistsPred156, ← c.convex_measure_le_lem_598, core_arithmetic_eq_lem_3276 (c.idem m) (c.convex_measure_eq_lem_4422 _), core_arithmetic_eq_lem_18070]
  rw [core_arithmetic_eq_lem_18070, sub_mul, one_mul, c.convex_measure_eq_lem_2450 (by omega), abelianHeightsDef_4]

theorem convex_measure_prop_lem_1716 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → abelianHeightsDef_4 e i * f = 0) :
    matrixLinearDef_58 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_le_lem_734, Finset.sum_mul]
  refine sum_le_lem_1514 fun i _ => ?_
  by_cases hi : p i
  · exact (core_arithmetic_iff_lem_656 _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, matrix_linear_le_lem_1668]
    exact bot_le

theorem convex_measure_le_lem_3308 (m : ℤ) : z.step m = ⨆ i ≥ m, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.IsAbsExistsPred156]
    exact c.convex_measure_prop_lem_1716 fun i hi => c.convex_measure_eq_zero_lem_740 (not_le.1 hi)
  · rw [c.convex_measure_eq_lem_4258]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem convex_measure_iff_lem_142 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.convex_measure_le_lem_598]
    exact c.convex_measure_prop_lem_1716 fun i hi => by rw [mul_sub, mul_one, c.convex_measure_eq_zero_lem_1008 (by omega), sub_self]
  · rw [c.convex_measure_eq_lem_4258]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem convex_measure_iff_lem_116 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S ↔ ∀ m, S.matrixLinearDef_58 (e m) ≤ S := by
  simp only [c.matrix_linear_eq_lem_3368.convex_measure_iff_lem_22, matrix_linear_iff_lem_518 (c.idem _), c.IsAbsExistsPred156, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (convex_measure_eq_zero_lem_174 c.int m).1
    have det_eq_lem_278 := (convex_measure_eq_zero_lem_174 (convex_measure_eq_lem_2800 c.matrix_linear_eq_lem_3368 c.int) (1 - m)).2
    rwa [(convex_measure_eq_zero_lem_174 c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, det_eq_lem_278] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem convex_measure_iff_lem_22 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S ↔ ∀ m, S.matrixLinearDef_58 (abelianHeightsDef_4 e m) ≤ S := by
  rw [c.convex_measure_iff_lem_116]
  refine ⟨fun hS m => (matrix_linear_le_lem_1798 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_le_lem_734, Finset.mul_sum]
  refine sum_le_lem_1514 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.convex_measure_eq_zero_lem_218 hi]
    exact hS i
  · rw [c.convex_measure_eq_zero_lem_1126 hi, matrix_linear_le_lem_1668]
    exact bot_le
end ConvexMeasureNs98

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville
