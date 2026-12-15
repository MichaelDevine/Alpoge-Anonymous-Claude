module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs1074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z z' : M.F} {R : ℕ}

theorem sum_mem_lem_880 (hz : ConvexMeasureNs836 z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem convex_measure_mem_lem_326 (hz : ConvexMeasureNs836 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem convex_measure_lt_lem_272 (hz : ConvexMeasureNs836 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem convex_measure_eq_zero_lem_174 (hz : ConvexMeasureNs836 z R) (m : ℤ) : z.schemes_curves_eq_lem_2 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.schemes_curves_eq_lem_2.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      FilteredRingGrading.convex_measure_eq_lem_1800, FilteredRingGrading.convex_measure_eq_lem_1800, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem convex_measure_eq_lem_6934 {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x c
  have w := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (ConvexMeasureNs2062.strict hlt).ne (by linarith)

variable (h : FilteredRingGrading.ConvexMeasureShiftNs z z') (hz : ConvexMeasureNs836 z R)
include h hz

theorem convex_measure_eq_lem_2758 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← convex_measure_lt_lem_272 hz a]; exact h.symm.convex_measure_mem_lem_280 a

theorem convex_measure_eq_lem_5318 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := convex_measure_eq_lem_2758 h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem convex_measure_eq_lem_2800 : ConvexMeasureNs836 z' R := by
  refine ⟨fun a => (convex_measure_eq_lem_6934 (z'.anti (Int.le_ceil a))
    (by simpa using convex_measure_eq_lem_2758 h hz (⌈a⌉ : ℤ)) (convex_measure_eq_lem_2758 h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (convex_measure_eq_lem_5318 h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (convex_measure_eq_lem_5318 h hz (-R)).inf_eq_bot

omit h hz in
structure ConvexMeasureNs98 (z z' : M.F) (R : ℕ) (e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs z z'
  int : ConvexMeasureNs836 z R
  idem : ∀ m, e m * e m = e m
  IsAbsExistsPred156 : ∀ m : ℤ, matrixLinearDef_58 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, matrixLinearDef_58 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem convex_measure_exists_lem_208 : ∃ e, ConvexMeasureNs98 z z' R e := by
  choose e he using fun m : ℤ => CoreArithmeticNs170.matrix_linear_eq_lem_374 (convex_measure_eq_lem_5318 h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def abelianHeightsDef_4 (e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (m : ℤ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := e m - e (m + 1)

private theorem convex_measure_eq_of_abs_sum_lem (e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), abelianHeightsDef_4 e m = e a - e (a + n + 1)
  | 0 => by simp [abelianHeightsDef_4]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), convex_measure_eq_of_abs_sum_lem e a n, abelianHeightsDef_4]
    abel

namespace ConvexMeasureNs98
variable {e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282} (c : ConvexMeasureNs98 z z' R e)
include c

theorem convex_measure_eq_lem_4422 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem convex_measure_le_lem_598 (m : ℤ) : matrixLinearDef_58 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem convex_measure_le_lem_102 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_878 (c.idem l)).1 (by rw [c.IsAbsExistsPred156, c.IsAbsExistsPred156]; exact z.anti (Int.cast_le.2 hl))

theorem convex_measure_eq_lem_2450 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_878 (f := 1 - e l) (c.convex_measure_eq_lem_4422 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem polynomial_rings_eq_zero_lem_8 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_976.1 (by rw [c.IsAbsExistsPred156]; exact convex_measure_mem_lem_326 c.int hm)

theorem schemes_curves_eq_of_matrix_lem {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_976.1
    (by rw [c.ker]; exact convex_measure_mem_lem_326 (convex_measure_eq_lem_2800 c.matrix_linear_eq_lem_3368 c.int) (by omega)))).symm

theorem convex_measure_eq_zero_lem_218 {l m : ℤ} (hl : l ≤ m) : e l * abelianHeightsDef_4 e m = abelianHeightsDef_4 e m := by
  rw [abelianHeightsDef_4, mul_sub, c.convex_measure_le_lem_102 hl, c.convex_measure_le_lem_102 (by omega : l ≤ m + 1)]

theorem convex_measure_eq_zero_lem_1126 {l m : ℤ} (hl : m < l) : e l * abelianHeightsDef_4 e m = 0 := by
  rw [abelianHeightsDef_4, mul_sub, c.convex_measure_eq_lem_2450 hl.le, c.convex_measure_eq_lem_2450 (by omega : m + 1 ≤ l), sub_self]

theorem convex_measure_eq_zero_lem_1008 {l m : ℤ} (hl : l ≤ m) : abelianHeightsDef_4 e m * e l = abelianHeightsDef_4 e m := by
  rw [abelianHeightsDef_4, sub_mul, c.convex_measure_eq_lem_2450 hl, c.convex_measure_eq_lem_2450 (by omega : l ≤ m + 1)]

theorem convex_measure_eq_zero_lem_740 {l m : ℤ} (hl : m < l) : abelianHeightsDef_4 e m * e l = 0 := by
  rw [abelianHeightsDef_4, sub_mul, c.convex_measure_le_lem_102 hl.le, c.convex_measure_le_lem_102 (by omega : m + 1 ≤ l), sub_self]

theorem convex_measure_eq_zero_lem_588 (m : ℤ) : abelianHeightsDef_4 e m * abelianHeightsDef_4 e m = abelianHeightsDef_4 e m := by
  nth_rw 1 [abelianHeightsDef_4]
  rw [sub_mul, c.convex_measure_eq_zero_lem_218 le_rfl, c.convex_measure_eq_zero_lem_1126 (lt_add_one m), sub_zero]

theorem abs_sum_eq_zero_lem_16 {l m : ℤ} (hl : l ≠ m) : abelianHeightsDef_4 e l * abelianHeightsDef_4 e m = 0 := by
  rw [abelianHeightsDef_4, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.convex_measure_eq_zero_lem_218 hl.le, c.convex_measure_eq_zero_lem_218 (by omega), sub_self]
  · rw [c.convex_measure_eq_zero_lem_1126 hl, c.convex_measure_eq_zero_lem_1126 (by omega), sub_zero]

theorem sum_le_lem_734 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, abelianHeightsDef_4 e m = 1 := by
  have := convex_measure_eq_of_abs_sum_lem e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.schemes_curves_eq_of_matrix_lem le_rfl, c.polynomial_rings_eq_zero_lem_8 (by omega), sub_zero]

theorem convex_measure_eq_lem_4258 (m : ℤ) : matrixLinearDef_58 (abelianHeightsDef_4 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : abelianHeightsDef_4 e m = e m * (1 - e (m + 1)) := by
    rw [abelianHeightsDef_4, mul_sub, mul_one, c.convex_measure_le_lem_102 (by omega)]
  rw [← c.IsAbsExistsPred156 m, ← c.convex_measure_le_lem_598 m, CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_3276 (c.idem m) (c.convex_measure_eq_lem_4422 (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.convex_measure_le_lem_102 (by omega : m ≤ m + 1), c.convex_measure_eq_lem_2450 (by omega : m ≤ m + 1)]

theorem convex_measure_prop_lem_1716 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → abelianHeightsDef_4 e i * f = 0) :
    matrixLinearDef_58 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_le_lem_734, Finset.sum_mul]
  refine CoreArithmeticNs170.Sub.sum_le_lem_1514 fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_656 _ _)
  · rw [hf i hp, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668]; exact bot_le

theorem convex_measure_le_lem_3308 (m : ℤ) : z.step m = ⨆ i ≥ m, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.IsAbsExistsPred156 m]; exact c.convex_measure_prop_lem_1716 fun i hi => c.convex_measure_eq_zero_lem_740 (not_le.1 hi)
  · rw [c.convex_measure_eq_lem_4258]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem convex_measure_iff_lem_142 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (matrixLinearDef_58 (abelianHeightsDef_4 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.convex_measure_le_lem_598 m]
    exact c.convex_measure_prop_lem_1716 fun i hi => by rw [mul_sub, mul_one, c.convex_measure_eq_zero_lem_1008 (by omega), sub_self]
  · rw [c.convex_measure_eq_lem_4258]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem convex_measure_iff_lem_116 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S ↔ ∀ m, S.matrixLinearDef_58 (e m) ≤ S := by
  have h' := convex_measure_eq_lem_2800 c.matrix_linear_eq_lem_3368 c.int
  have key : ∀ m : ℤ, S.matrixLinearDef_58 (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [CoreArithmeticNs170.matrix_linear_iff_lem_518 (c.idem m), c.IsAbsExistsPred156, c.ker]
  simp only [key, c.matrix_linear_eq_lem_3368.convex_measure_iff_lem_22]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := convex_measure_eq_zero_lem_174 c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem convex_measure_iff_lem_22 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S ↔ ∀ m, S.matrixLinearDef_58 (abelianHeightsDef_4 e m) ≤ S := by
  rw [c.convex_measure_iff_lem_116]
  refine ⟨fun H m => (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1798 (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.sum_le_lem_734, Finset.mul_sum]
  refine CoreArithmeticNs170.Sub.sum_le_lem_1514 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.convex_measure_eq_zero_lem_218 hi]; exact H i
  · rw [c.convex_measure_eq_zero_lem_1126 hi, CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668]; exact bot_le
end ConvexMeasureNs98

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville
