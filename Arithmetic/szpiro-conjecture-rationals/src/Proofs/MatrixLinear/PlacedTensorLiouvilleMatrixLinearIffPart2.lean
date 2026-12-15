module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCardExists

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
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      matrix_linear_le_lem_32 z (R - i + if i < j then 1 else 0) := fun i => matrix_linear_le_lem_1516 z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [MatrixLinearNs1896.abelianHeightsDef_4, matrix_linear_le_lem_1516 z (m := R - j + 1) (by simp), matrix_linear_iff_lem_932]
  simp only [e, matrix_linear_iff_of_matrix_lem_50, matrix_eq_lem_434]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (matrix_linear_iff_lem_502 _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (matrix_linear_iff_lem_502 _ x).2 hx'⟩, rfl⟩, h⟩

theorem matrix_linear_le_of_matrix_lem_96 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    matrix_linear_le_lem_32 z (R - j + 1) ≤ 𝔟.abelianHeightsDef_4 g z R j := (matrix_linear_le_lem_1516 z (by simp)).ge.trans le_sup_right

theorem convex_measure_le_of_measurable_lem_16 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.abelianHeightsDef_4 g z R j ≤ matrix_linear_le_lem_32 z (R - j) := matrix_linear_iff_lem_1138 fun w hw => by
  obtain ⟨x, -, hx, h⟩ := matrix_linear_iff_lem_748.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 z (by omega)) h) (by simpa using hx j)

theorem matrix_linear_prop_of_matrix_lem_80 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [matrix_linear_le_lem_1516 c.z' (m := -(c.R - j)) (by simp)]

variable {c : ConvexMeasureNs20 M}

theorem sum_iff_lem_32 {w : M.W} : w ∈ (abs_le_lem_6 𝔟 g c).linearRecurrenceDef ↔ ∃ x ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (matrix_linear_le_lem_32 c.z (c.R - i)).linearRecurrenceDef) ∧ sumDef_336 c _ c.R x = w :=
  (matrix_linear_iff_lem_970 (det_iff_lem_12 _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, matrix_linear_mem_lem_464.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, matrix_linear_mem_lem_464.2 hx'⟩, e⟩⟩

private theorem matrix_linear_le_lem_2456 (j : Fin (2 * c.R + 1)) :
    𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j)) ≤ (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) := by
  rw [matrix_linear_prop_lem_1554]
  refine le_iSup_of_le (-(c.R - j)) (matrix_linear_iff_lem_1138 fun w hw => ?_)
  have hw₀ : w ∈ (matrix_linear_le_lem_32 c.z (c.R - j)).linearRecurrenceDef := matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := matrix_linear_iff_lem_748.1 hw.1
  have ht : sumDef_336 c _ c.R x ∈ (matrix_linear_le_lem_32 c.z' (-(c.R - j))).linearRecurrenceDef := matrix_linear_iff_lem_1048.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact matrix_linear_eq_zero_lem_990 hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [matrix_linear_le_lem_1234]
      exact matrix_linear_iff_lem_430.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : card_abs_prod_le_lem c (c.R - j) (sumDef_336 c _ c.R x) = w := by
    rw [matrix_linear_le_lem_1234, ← submodule_iff_lem_200 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact matrix_linear_iff_lem_430.1 h _ (by omega)
  refine matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_932.2 ⟨_, matrix_linear_iff_lem_482.2 ⟨sum_iff_lem_32.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact abs_mem_lem_136 ht
  · rwa [neg_neg]

private theorem matrix_linear_le_lem_1872 : (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) ≤ 𝔟.convexMeasureDef_436 g c := by
  rw [matrix_linear_prop_lem_1554, matrix_linear_prop_of_matrix_lem_80]
  refine iSup_le fun m => matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := matrix_linear_iff_lem_932.1 hw.1
  have hw₀ : w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef := ht.2
  replace h : w - t ∈ (matrix_linear_le_lem_32 c.z' (-(m - 1))).linearRecurrenceDef := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← submodule_iff_lem_200 hw₀ hw₁, hm.elim (matrix_linear_eq_zero_lem_1370 · w) (matrix_linear_eq_zero_lem_990 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := sum_iff_lem_32.1 ht.1
  refine matrix_linear_le_lem_818 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j))) j)
    (matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_748.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := abs_mem_lem_306 (hx' i)
      rwa [← matrix_linear_le_lem_1234, matrix_linear_iff_lem_1048.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : card_abs_prod_le_lem c (c.R - j) (x j) = w := by
      rw [← matrix_linear_le_lem_1234, ← submodule_iff_lem_200 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact matrix_linear_iff_lem_1048.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact abs_mem_lem_306 (hx' j)

theorem matrix_linear_eq_of_matrix_lem_126 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c = (swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c) :=
  le_antisymm ((matrix_linear_prop_of_matrix_lem_80 𝔟 g c).trans_le (iSup_le matrix_linear_le_lem_2456)) matrix_linear_le_lem_1872

theorem matrix_eq_of_det_lem_4 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convexMeasureDef_436 g c) = 𝔟.artinGaloisDef_56 := by
  rw [matrix_linear_eq_of_matrix_lem_126, ConvexMeasureNs20.convex_measure_eq_lem_7348, matrix_linear_eq_lem_5562 𝔟 hg]

theorem convex_measure_eq_zero_lem_156 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (𝔟.convexMeasureDef_436 g c) := by
  rw [matrix_linear_eq_of_matrix_lem_126]
  exact matrix_linear_iff_lem_330.1 ((swap c).convex_measure_eq_lem_4312 _)

theorem matrix_linear_eq_of_matrix_lem_578 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) (j : Fin (2 * c.R + 1)) :
    (𝔟.convexMeasureDef_436 g c ⊓ matrix_linear_le_lem_32 c.z (c.R - j)) ⊔ matrix_linear_le_lem_32 c.z (c.R - j + 1) = 𝔟.abelianHeightsDef_4 g c.z c.R j := by
  have part : 𝔟.convexMeasureDef_436 g c ≤ (𝔟.abelianHeightsDef_4 g c.z c.R j).IsMatrixLinearIffPred130 (finrank_submodule_matrix_exists_lem c (c.R - j)) := by
    rw [matrix_linear_prop_of_matrix_lem_80]
    refine iSup_le fun i => matrix_linear_iff_lem_1138 fun w hw => matrix_linear_iff_lem_640.2 ?_
    rw [matrix_linear_eq_lem_1944, ← submodule_iff_lem_200 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [matrix_linear_eq_zero_lem_208, submodule_iff_lem_200 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [sum_eq_zero_lem_208 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (matrix_linear_iff_lem_1138 fun w hw => ?_) (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j)) (matrix_linear_iff_lem_1138 fun w hw => ?_)
  · rw [← sub_add_cancel w (card_abs_prod_le_lem c (c.R - j) w)]
    exact Submodule.add_mem _ (matrix_linear_le_lem_818 (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j) (abs_mem_lem_306 hw.2)) (matrix_linear_le_lem_818 part hw.1)
  · have h := abs_mem_lem_306 (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 𝔟 g c.z j) hw)
    refine matrix_linear_iff_lem_932.2 ⟨_, matrix_linear_iff_lem_482.2 ⟨?_, matrix_linear_mem_lem_2062 c _ w⟩, h⟩
    rw [matrix_linear_prop_of_matrix_lem_80]
    refine matrix_linear_le_lem_818 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j))) j)
      (matrix_linear_iff_lem_482.2 ⟨?_, matrix_linear_ne_lem_130 c _ w⟩)
    rw [← sub_sub_cancel w (card_abs_prod_le_lem c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (matrix_linear_le_lem_818 (matrix_linear_le_of_matrix_lem_96 𝔟 g c.z c.R j) h)

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
