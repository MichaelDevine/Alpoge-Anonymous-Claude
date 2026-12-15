module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleLinearRecurrence

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def matrix_linear_le_lem_32 (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem matrix_linear_eq_lem_5722 (z : M.F) : Antitone (matrix_linear_le_lem_32 z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem matrix_linear_le_lem_1516 (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = matrix_linear_le_lem_32 z m := by rw [h, matrix_linear_le_lem_32]

theorem matrix_linear_lt_lem_64 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) {m : ℤ} (hm : m ≤ -R) : matrix_linear_le_lem_32 z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem matrix_linear_eq_lem_12420 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) {m : ℤ} (hm : (R : ℤ) < m) : matrix_linear_le_lem_32 z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : ConvexMeasureNs20 M)

def swap : ConvexMeasureNs20 M := ⟨c.z', c.z, c.R, (convex_measure_eq_lem_5090 _ _).trans c.matrix_linear_eq_lem_3368, c.convex_measure_eq_lem_2568⟩

def finrank_submodule_matrix_exists_lem (m : ℤ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := c.convex_measure_eq_lem_58.choose m

def card_abs_prod_le_lem (m : ℤ) : M.W →ₗ[K] M.W := (finrank_submodule_matrix_exists_lem c m).1

theorem matrix_linear_eq_lem_1944 (m : ℤ) (w : M.W) : (finrank_submodule_matrix_exists_lem c m).1 w = card_abs_prod_le_lem c m w := rfl

theorem matrix_linear_eq_zero_lem_208 (m : ℤ) (w : M.W) : card_abs_prod_le_lem c m (card_abs_prod_le_lem c m w) = card_abs_prod_le_lem c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.convex_measure_eq_lem_58.choose_spec.1 m)) w

theorem sum_eq_zero_lem_208 {l m : ℤ} (h : l ≠ m) (w : M.W) : card_abs_prod_le_lem c l (card_abs_prod_le_lem c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.convex_measure_eq_lem_58.choose_spec.2.1 l m h)) w

theorem sum_mem_lem_1544 (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, card_abs_prod_le_lem c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.convex_measure_eq_lem_58.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem matrix_linear_mem_lem_2360 (m : ℤ) (w : M.W) : card_abs_prod_le_lem c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).linearRecurrenceDef := by
  rw [← c.convex_measure_eq_lem_58.choose_spec.2.2.2.1 m]
  exact matrix_linear_iff_lem_1132.2 ⟨w, matrix_linear_iff_lem_564 w, rfl⟩

theorem matrix_linear_mem_lem_2062 (m : ℤ) (w : M.W) : card_abs_prod_le_lem c m w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef := (matrix_linear_mem_lem_2360 c m w).1

theorem matrix_linear_ne_lem_130 (m : ℤ) (w : M.W) : card_abs_prod_le_lem c m w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef := by
  rw [← matrix_linear_le_lem_1516 _ (Int.cast_neg m).symm]
  exact (matrix_linear_mem_lem_2360 c m w).2

private theorem matrix_linear_le_lem_60 {l m : ℤ} (h : l ≠ m) :
    Sub.matrixLinearDef_58 (c.convex_measure_eq_lem_58.choose m) (⊤ : M.Sub Unit) ≤ Sub.IsMatrixLinearIffPred130 (finrank_submodule_matrix_exists_lem c l) ⊥ := matrix_linear_iff_lem_1138 fun _ hw => by
  obtain ⟨v, -, rfl⟩ := matrix_linear_iff_lem_1132.1 hw
  exact matrix_linear_iff_lem_640.2 (matrix_iff_lem_126.2 (sum_eq_zero_lem_208 c h v))

variable {c} {m : ℤ} {w : M.W}

theorem matrix_linear_iff_lem_430 : w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef ↔ ∀ l < m, card_abs_prod_le_lem c l w = 0 := by
  constructor
  · intro hw l hl
    have : matrix_linear_le_lem_32 c.z m ≤ Sub.IsMatrixLinearIffPred130 (finrank_submodule_matrix_exists_lem c l) ⊥ :=
      (c.convex_measure_eq_lem_58.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => matrix_linear_le_lem_60 c (hl.trans_le hi).ne)
    exact matrix_iff_lem_126.1 (matrix_linear_iff_lem_640.1 (matrix_linear_le_lem_818 this hw))
  · intro h
    rw [← sum_mem_lem_1544 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 _ hl) (matrix_linear_mem_lem_2062 c l w)

theorem matrix_linear_iff_lem_1048 : w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef ↔ ∀ l > m, card_abs_prod_le_lem c l w = 0 := by
  constructor
  · intro hw l hl
    have : matrix_linear_le_lem_32 c.z' (-m) ≤ Sub.IsMatrixLinearIffPred130 (finrank_submodule_matrix_exists_lem c l) ⊥ :=
      (matrix_linear_le_lem_1516 _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.convex_measure_eq_lem_58.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => matrix_linear_le_lem_60 c (hi.trans_lt hl).ne')
    exact matrix_iff_lem_126.1 (matrix_linear_iff_lem_640.1 (matrix_linear_le_lem_818 this hw))
  · intro h
    rw [← sum_mem_lem_1544 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 _ (neg_le_neg hl)) (matrix_linear_ne_lem_130 c l w)

theorem matrix_linear_eq_zero_lem_1592 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → card_abs_prod_le_lem c l w = card_abs_prod_le_lem c l w') : w = w' := by
  rw [← sum_mem_lem_1544 c w, ← sum_mem_lem_1544 c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem matrix_linear_eq_zero_lem_990 (h : (c.R : ℤ) < m) (w : M.W) : card_abs_prod_le_lem c m w = 0 := by
  simpa only [matrix_linear_eq_lem_12420 c.int h, matrix_iff_lem_126] using matrix_linear_mem_lem_2062 c m w

theorem matrix_linear_eq_zero_lem_1370 (h : m < -(c.R : ℤ)) (w : M.W) : card_abs_prod_le_lem c m w = 0 := by
  simpa only [matrix_linear_eq_lem_12420 c.convex_measure_eq_lem_2568 (lt_neg_of_lt_neg h), matrix_iff_lem_126] using matrix_linear_ne_lem_130 c m w

theorem core_arithmetic_eq_zero_lem_170 (h : w ∈ (matrix_linear_le_lem_32 c.z (m + 1)).linearRecurrenceDef) (h' : w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef) : w = 0 :=
  matrix_linear_eq_zero_lem_1592 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (matrix_linear_iff_lem_1048.1 h' l) fun hl => matrix_linear_iff_lem_430.1 h l (by omega)

theorem abs_mem_lem_306 (h : w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef) : w - card_abs_prod_le_lem c m w ∈ (matrix_linear_le_lem_32 c.z (m + 1)).linearRecurrenceDef :=
  matrix_linear_iff_lem_430.2 fun l hl => by
    rcases eq_or_ne l m with rfl | coeff_ne_zero_of_val_lem
    · rw [map_sub, matrix_linear_eq_zero_lem_208, sub_self]
    · rw [map_sub, sum_eq_zero_lem_208 c coeff_ne_zero_of_val_lem, matrix_linear_iff_lem_430.1 h l (by omega), sub_self]

theorem abs_mem_lem_136 (h : w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef) : w - card_abs_prod_le_lem c m w ∈ (matrix_linear_le_lem_32 c.z' (-(m - 1))).linearRecurrenceDef :=
  matrix_linear_iff_lem_1048.2 fun l hl => by
    rcases eq_or_ne l m with rfl | coeff_ne_zero_of_val_lem
    · rw [map_sub, matrix_linear_eq_zero_lem_208, sub_self]
    · rw [map_sub, sum_eq_zero_lem_208 c coeff_ne_zero_of_val_lem, matrix_linear_iff_lem_1048.1 h l (by omega), sub_self]

theorem submodule_iff_lem_200 (h : w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef) (h' : w ∈ (matrix_linear_le_lem_32 c.z' (-m)).linearRecurrenceDef) : card_abs_prod_le_lem c m w = w :=
  (sub_eq_zero.1 (core_arithmetic_eq_zero_lem_170 (abs_mem_lem_306 h) (Submodule.sub_mem _ h' (matrix_linear_ne_lem_130 c m w)))).symm

theorem matrix_linear_iff_lem_330 {S : M.Sub Unit} : FilteredRingGrading.ConvexMeasureShiftNs2 (swap c).z (swap c).z' S ↔ FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, FilteredRingGrading.ConvexMeasureShiftNs2, add_comm]; rfl

theorem matrix_linear_prop_lem_1554 (c : ConvexMeasureNs20 M) (S : M.Sub Unit) :
    c.convexMeasureDef_810 Unit S = ⨆ m : ℤ, ((S ⊓ matrix_linear_le_lem_32 c.z m) ⊔ matrix_linear_le_lem_32 c.z (m + 1)) ⊓ matrix_linear_le_lem_32 c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (sum_eq_of_has_deriv_lem fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [ConvexMeasureNs20.convexMeasureDef_810, one, matrix_linear_le_lem_32, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem submodule_mem_lem_436 {S : M.Sub Unit} (h : w ∈ S.linearRecurrenceDef) (h' : w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef) : card_abs_prod_le_lem c m w ∈ (c.convexMeasureDef_810 Unit S).linearRecurrenceDef := by
  rw [matrix_linear_prop_lem_1554]
  refine matrix_linear_le_lem_818 (le_iSup (fun m => ((S ⊓ matrix_linear_le_lem_32 c.z m) ⊔ matrix_linear_le_lem_32 c.z (m + 1)) ⊓ matrix_linear_le_lem_32 c.z' (-m)) m)
    (matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_932.2 ⟨w, matrix_linear_iff_lem_482.2 ⟨h, h'⟩, ?_⟩, matrix_linear_ne_lem_130 c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (abs_mem_lem_306 h')

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
