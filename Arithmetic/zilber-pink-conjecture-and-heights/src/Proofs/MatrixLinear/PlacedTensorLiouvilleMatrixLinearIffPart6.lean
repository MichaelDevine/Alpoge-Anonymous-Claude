module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCardExistsPart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : MatrixLinearNs1896 M}

theorem matrix_linear_iff_lem_748 {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.abelianHeightsDef_4 g z R j).linearRecurrenceDef ↔ ∃ x ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (matrix_linear_le_lem_32 z (R - i + if i < j then 1 else 0)).linearRecurrenceDef) ∧
        w - x j ∈ (matrix_linear_le_lem_32 z (R - j + 1)).linearRecurrenceDef := by
  unfold MatrixLinearNs1896.abelianHeightsDef_4
  simp only [matrix_linear_iff_lem_932, matrix_linear_iff_of_matrix_lem_50, matrix_linear_iff_lem_16, matrix_linear_iff_lem_502, matrix_linear_iff_lem_936, matrix_eq_lem_434, matrix_linear_le_lem_32, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem matrix_linear_le_of_matrix_lem_96 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    matrix_linear_le_lem_32 z (R - j + 1) ≤ 𝔟.abelianHeightsDef_4 g z R j := by
  unfold MatrixLinearNs1896.abelianHeightsDef_4
  simp only [matrix_linear_le_lem_32, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem convex_measure_le_of_measurable_lem_16 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.abelianHeightsDef_4 g z R j ≤ matrix_linear_le_lem_32 z (R - j) := by
  refine matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := matrix_linear_iff_lem_748.1 hw
  have h := add_mem (by simpa using hx j)
      (matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem matrix_linear_prop_of_matrix_lem_80 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j)) := by
  unfold MatrixLinearNs1896.convexMeasureDef_436
  congr 1
  funext j
  rw [matrix_linear_le_lem_32]
  congr 2
  push_cast
  ring

variable {c : ConvexMeasureNs20 M}

theorem sum_iff_lem_32 {w : M.W} : w ∈ (abs_le_lem_6 𝔟 g c).linearRecurrenceDef ↔ ∃ x ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (matrix_linear_le_lem_32 c.z (c.R - i)).linearRecurrenceDef) ∧ sumDef_336 c _ c.R x = w := by
  unfold abs_le_lem_6
  rw [matrix_linear_iff_lem_970 (det_iff_lem_12 𝔟 (matrix_linear_le_lem_32 c.z))]
  simp only [coeffSumDef_2, matrix_linear_iff_lem_16, matrix_linear_mem_lem_464]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem matrix_linear_le_lem_726 (j : Fin (2 * c.R + 1)) :
    𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j)) ≤ (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) := by
  rw [matrix_linear_prop_lem_1554]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (matrix_linear_iff_lem_1138 fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := matrix_linear_iff_lem_482.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := matrix_linear_iff_lem_748.1 hwc
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i : Fin (2 * c.R + 1), x i ∈ (matrix_linear_le_lem_32 c.z (c.R - i)).linearRecurrenceDef := fun i =>
    matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 c.z (by split_ifs <;> omega)) (hi i)
  have core_arithmetic_eq_lem_15176 : sumDef_336 c _ c.R x ∈ (matrix_linear_le_lem_32 c.z' (-(c.R - j))).linearRecurrenceDef := by
    unfold sumDef_336
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (matrix_linear_le_lem_32 c.z (c.R - i + 1)).linearRecurrenceDef := by simpa [hij] using hi i
      rw [matrix_linear_iff_lem_430.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 c.z' (by omega)) (matrix_linear_ne_lem_130 c _ _)
  have h_step_hyp_45388 : card_abs_prod_le_lem c (c.R - j) (sumDef_336 c _ c.R x) = w := by
    have h := matrix_linear_iff_lem_430.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [matrix_linear_le_lem_1234, ← h, submodule_iff_lem_200 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hwc) hw']
  have hd : w - sumDef_336 c _ c.R x ∈ (matrix_linear_le_lem_32 c.z' (-((c.R : ℤ) - j - 1))).linearRecurrenceDef := by
    have h := neg_mem (abs_mem_lem_136 core_arithmetic_eq_lem_15176)
    rwa [h_step_hyp_45388, neg_sub (sumDef_336 c _ c.R x)] at h
  refine matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_932.2 ⟨_, matrix_linear_iff_lem_482.2 ⟨sum_iff_lem_32.2 ⟨x, hx, polynomial_rings_le_of_mvpoly_poly_lem_152, rfl⟩, core_arithmetic_eq_lem_15176⟩, ?_⟩, ?_⟩
  · show _ ∈ (matrix_linear_le_lem_32 c.z' _).linearRecurrenceDef
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (matrix_linear_le_lem_32 c.z _).linearRecurrenceDef
    rw [neg_neg]
    exact matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hwc

private theorem abs_exists_lem_356 : (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) ≤ 𝔟.convexMeasureDef_436 g c := by
  rw [matrix_linear_prop_lem_1554, matrix_linear_prop_of_matrix_lem_80]
  refine iSup_le fun m => ?_
  show ((abs_le_lem_6 𝔟 g c ⊓ matrix_linear_le_lem_32 c.z' m) ⊔ matrix_linear_le_lem_32 c.z' (m + 1)) ⊓ matrix_linear_le_lem_32 c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [matrix_linear_eq_lem_12420 c.convex_measure_eq_lem_2568 hm, matrix_linear_eq_lem_12420 c.convex_measure_eq_lem_2568 (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [matrix_linear_eq_lem_12420 c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (matrix_linear_iff_lem_1138 fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := matrix_linear_iff_lem_482.1 hw
  obtain ⟨v, core_arithmetic_eq_lem_15176, hwv⟩ := matrix_linear_iff_lem_932.1 hw
  obtain ⟨h_step_hyp_31844, h_step_hyp_30824⟩ := matrix_linear_iff_lem_482.1 core_arithmetic_eq_lem_15176
  obtain ⟨x, hx, polynomial_rings_le_of_mvpoly_poly_lem_152, rfl⟩ := sum_iff_lem_32.1 h_step_hyp_31844
  have h_mem_hyp_1270 : sumDef_336 c _ c.R x ∈ (matrix_linear_le_lem_32 c.z' (-(c.R - j))).linearRecurrenceDef := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_748.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : card_abs_prod_le_lem c (c.R - i) (x i) = 0 := by
        rw [← matrix_linear_le_lem_1234 (c := c) (N := c.R) x i]
        exact matrix_linear_iff_lem_1048.1 h_mem_hyp_1270 _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using abs_mem_lem_306 (polynomial_rings_le_of_mvpoly_poly_lem_152 i)
    · simpa using polynomial_rings_le_of_mvpoly_poly_lem_152 i
  · refine matrix_linear_iff_lem_430.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [matrix_linear_iff_lem_430.1 hwz l (by omega), matrix_linear_iff_lem_430.1 (polynomial_rings_le_of_mvpoly_poly_lem_152 j) l hl]
    · have h1 := matrix_linear_iff_lem_1048.1 (show w - sumDef_336 c _ c.R x ∈ (matrix_linear_le_lem_32 c.z' (-((c.R : ℤ) - j - 1))).linearRecurrenceDef by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, matrix_linear_le_lem_1234] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem h_step_hyp_30824 (matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem matrix_linear_mem_lem_1254 (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.convexMeasureDef_436 g c).linearRecurrenceDef) :
    card_abs_prod_le_lem c (c.R - j) w ∈ (𝔟.abelianHeightsDef_4 g c.z c.R j).linearRecurrenceDef := by
  rw [matrix_linear_prop_of_matrix_lem_80] at hw
  refine matrix_linear_le_lem_818 ?_ (matrix_linear_iff_lem_1132.2 ⟨w, hw, matrix_linear_eq_lem_1944 c _ w⟩)
  refine (Sub.submodule_eq_lem_330 _).l_le (iSup_le fun i => (Sub.submodule_eq_lem_330 _).le_u (matrix_linear_iff_lem_1138 fun u hu => ?_))
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_lem_1132.1 hu
  obtain ⟨hvc, hv'⟩ := matrix_linear_iff_lem_482.1 core_arithmetic_eq_lem_15176
  have ideal_mem_lem_130 := submodule_iff_lem_200 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z i) hvc) hv'
  rw [matrix_linear_eq_lem_1944]
  by_cases hij : i = j
  · subst hij
    rwa [ideal_mem_lem_130]
  · rw [← ideal_mem_lem_130, sum_eq_zero_lem_208 c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem matrix_linear_eq_of_matrix_lem_126 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c = (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) :=
  le_antisymm (by rw [matrix_linear_prop_of_matrix_lem_80]; exact iSup_le matrix_linear_le_lem_726) abs_exists_lem_356

theorem matrix_eq_of_det_lem_4 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convexMeasureDef_436 g c) = 𝔟.artinGaloisDef_56 := by
  rw [matrix_linear_eq_of_matrix_lem_126, ConvexMeasureNs20.convex_measure_eq_lem_7348, matrix_linear_eq_lem_5562 𝔟 hg]

theorem convex_measure_eq_zero_lem_156 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (𝔟.convexMeasureDef_436 g c) := by
  rw [matrix_linear_eq_of_matrix_lem_126]
  exact matrix_linear_iff_lem_330.1 ((swap c).convex_measure_eq_lem_4312 _)

theorem matrix_linear_eq_of_matrix_lem_578 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.convexMeasureDef_436 g c ⊓ matrix_linear_le_lem_32 c.z (c.R - j)) ⊔ matrix_linear_le_lem_32 c.z (c.R - j + 1) = 𝔟.abelianHeightsDef_4 g c.z c.R j := by
  refine le_antisymm (sup_le (matrix_linear_iff_lem_1138 fun w hw => ?_) (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j))
      (matrix_linear_iff_lem_1138 fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := matrix_linear_iff_lem_482.1 hw
    have h := add_mem (matrix_linear_mem_lem_1254 j hw) (matrix_linear_le_lem_818 (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j) (abs_mem_lem_306 hwz))
    rwa [add_sub_cancel] at h
  · have hs := abs_mem_lem_306 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hw)
    refine matrix_linear_iff_lem_932.2 ⟨card_abs_prod_le_lem c (c.R - j) w, matrix_linear_iff_lem_482.2 ⟨?_, matrix_linear_mem_lem_2062 c _ w⟩, hs⟩
    rw [matrix_linear_prop_of_matrix_lem_80]
    refine matrix_linear_le_lem_818 (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.abelianHeightsDef_4 g c.z c.R i ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - i)))
        j) (matrix_linear_iff_lem_482.2 ⟨?_, matrix_linear_ne_lem_130 c _ w⟩)
    have h := sub_mem hw (matrix_linear_le_lem_818 (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
