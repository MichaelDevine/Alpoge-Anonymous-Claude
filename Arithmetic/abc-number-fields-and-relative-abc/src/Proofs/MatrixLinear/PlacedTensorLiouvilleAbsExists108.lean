module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem880

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs1074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def abs_exists_lem_108 (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) ⊔ sum_eq_of_has_deriv_lem fun _ => z.step (m + 1)) ⊓ sum_eq_of_has_deriv_lem fun _ => z'.step (-m)
def matrixLinearDef_1292 (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, abs_exists_lem_108 z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem matrix_linear_mem_of_mvpoly_poly_lem_184 : Monotone (matrixLinearDef_1292 z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem matrix_linear_le_lem_260 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m S ≤ matrixLinearDef_1292 z z' S := le_iSup (fun m => abs_exists_lem_108 z z' m S) m

theorem matrix_linear_eq_lem_11104 (U : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : Unit => U) = U :=
  Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_eq_lem_144 {f g k : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem matrix_linear_iff_lem_1002 (m : ℤ) (w : M.W) : (abelianHeightsDef_4 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace ConvexMeasureNs98
variable (c : ConvexMeasureNs98 z z' R e)
include c

theorem submodule_iff_lem_6 {m : ℤ} {x : ι → M.W} : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [matrix_linear_iff_lem_502, ← c.IsAbsExistsPred156, core_arithmetic_iff_lem_362 (c.idem m), forall_const]

theorem matrix_linear_iff_lem_104 {m : ℤ} {x : ι → M.W} :
    x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.submodule_iff_lem_6, Int.cast_add, Int.cast_one]

theorem sum_iff_lem_26 {m : ℤ} {x : ι → M.W} : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [matrix_linear_iff_lem_502, ← c.convex_measure_le_lem_598, core_arithmetic_iff_lem_362 (c.convex_measure_eq_lem_4422 _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem sum_mem_lem_1180 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (abelianHeightsDef_4 e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_le_lem_734) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem matrix_linear_eq_lem_12658 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m S = (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m).matrixLinearDef_58 (abelianHeightsDef_4 e m) := by
  refine le_antisymm ?_ (core_arithmetic_iff_lem_532.2 fun s hs => ⟨submodule_matrix_iff_lem.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := submodule_matrix_iff_lem.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.sum_iff_lem_26.1 hx' i
    rw [Pi.add_apply, map_add, c.matrix_linear_iff_lem_104.1 ht i] at this
    change (abelianHeightsDef_4 e m).1 (s i) = s i + t i
    rw [matrix_linear_iff_lem_1002, c.submodule_iff_lem_6.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.matrix_linear_iff_lem_104.2 fun i => by rw [map_neg, matrix_linear_eq_lem_144 (c.idem _)]
  · funext i
    rw [Pi.add_apply, matrix_linear_iff_lem_1002, c.submodule_iff_lem_6.1 hs.2 i, sub_eq_add_neg]
  · exact c.sum_iff_lem_26.2 fun i => matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_1126 (by omega)) _

theorem matrix_linear_iff_lem_1208 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (abs_exists_lem_108 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (abelianHeightsDef_4 e m).1 (s i)) = x := by
  rw [c.matrix_linear_eq_lem_12658, matrix_linear_iff_lem_84]
  simp only [matrix_linear_iff_lem_16, c.submodule_iff_lem_6, and_assoc]

theorem matrix_linear_iff_lem_474 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (matrixLinearDef_1292 z z' S).1 ↔ ∀ m, (fun i => (abelianHeightsDef_4 e m).1 (x i)) ∈ (abs_exists_lem_108 z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : matrixLinearDef_1292 z z' S ≤ (abs_exists_lem_108 z z' m S).IsMatrixLinearIffPred130 (abelianHeightsDef_4 e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.matrix_linear_iff_lem_1208.1 hy
      rw [matrix_linear_iff_lem_148]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_588 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => matrix_linear_eq_lem_144 (c.abs_sum_eq_zero_lem_16 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.sum_mem_lem_1180 x]
    exact Submodule.sum_mem _ fun m _ => matrix_linear_le_lem_260 m S (hx m)

theorem matrix_linear_eq_lem_8270 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m (matrixLinearDef_1292 z z' S) = abs_exists_lem_108 z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.matrix_linear_iff_lem_1208.1 hx
    exact c.matrix_linear_iff_lem_474.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.matrix_linear_iff_lem_1208.1 hx
    exact c.matrix_linear_iff_lem_1208.2 ⟨_, matrix_linear_le_lem_260 m S hx, fun i => matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_218 le_rfl) _,
      funext fun i => matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_588 m) _⟩

theorem core_arithmetic_eq_lem_8102 (m : ℤ) (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) =
    ConvexMeasureNs826.matrixLinearDef_900 (abs_exists_lem_108 z z' m S) + ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step (m + 1 : ℤ)) := by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1664 (abelianHeightsDef_4 e m), c.matrix_linear_eq_lem_12658]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_148, submodule_iff_lem_2, c.submodule_iff_lem_6, funext_iff, Pi.zero_apply, matrix_linear_iff_lem_1002, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, matrix_linear_eq_lem_144 (c.convex_measure_le_lem_102 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem matrix_linear_prop_lem_1336 (m : ℤ) (S : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrixLinearDef_1292 z z' S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrixLinearDef_1292 z z' S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step l) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step l) :=
    fun l hl => by rw [convex_measure_mem_lem_326 c.int hl, matrix_linear_eq_lem_10586, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.core_arithmetic_eq_lem_8102, c.core_arithmetic_eq_lem_8102 (m - 1) S, c.matrix_linear_eq_lem_8270, sub_add_cancel, ih]
  · exact high m (by omega)

theorem matrix_linear_eq_lem_8036 (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (matrixLinearDef_1292 z z' S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have := c.matrix_linear_prop_lem_1336 (-R) S
  rwa [sum_mem_lem_880 c.int le_rfl, convex_measure_eq_lem_6178, inf_top_eq, inf_top_eq] at this

theorem convex_measure_eq_lem_4392 : matrixLinearDef_1292 z z' (⊤ : M.Sub ι) = ⊤ := ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (c.matrix_linear_eq_lem_8036 ⊤).ge

theorem matrix_eq_lem_420 : matrixLinearDef_1292 z z' (⊥ : M.Sub ι) = ⊥ := (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (c.matrix_linear_eq_lem_8036 ⊥).le).symm

theorem matrix_linear_le_of_matrix_lem_62 (t : Matrix κ ι K) (A : M.Sub ι) : (matrixLinearDef_1292 z z' A).map t ≤ matrixLinearDef_1292 z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.matrix_linear_iff_lem_474.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.matrix_linear_iff_lem_1208.1 (c.matrix_linear_iff_lem_474.1 hx m)
  refine c.matrix_linear_iff_lem_1208.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (matrix_linear_eq_of_matrix_lem_794 (e m).1 t s) k, funext fix]
  · rw [← matrix_linear_eq_of_matrix_lem_794, ← matrix_linear_eq_of_matrix_lem_794, eq]

theorem matrix_linear_le_of_matrix_lem_34 (t : Matrix κ ι K) (B : M.Sub κ) : matrixLinearDef_1292 z z' (B.tensorLiouvilleDef_10 t) ≤ (matrixLinearDef_1292 z z' B).tensorLiouvilleDef_10 t :=
  matrix_iff_lem_18.1 ((c.matrix_linear_le_of_matrix_lem_62 t _).trans (matrix_linear_mem_of_mvpoly_poly_lem_184 (matrix_iff_lem_18.2 le_rfl)))

theorem core_arithmetic_eq_lem_7628 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    abs_exists_lem_108 z z' m (A.convex_measure_eq_lem_4092 B) = (abs_exists_lem_108 z z' m A).convex_measure_eq_lem_4092 (abs_exists_lem_108 z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [matrix_linear_iff_lem_678, c.matrix_linear_iff_lem_1208]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem matrix_linear_eq_lem_10316 (A : M.Sub ι) (B : M.Sub κ) : matrixLinearDef_1292 z z' (A.convex_measure_eq_lem_4092 B) = (matrixLinearDef_1292 z z' A).convex_measure_eq_lem_4092 (matrixLinearDef_1292 z z' B) :=
  Sub.ext fun x => by simp only [matrix_linear_iff_lem_678, c.matrix_linear_iff_lem_474, c.core_arithmetic_eq_lem_7628, forall_and]

theorem matrix_linear_eq_lem_6690 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' (matrixLinearDef_1292 z z' S) :=
  (c.convex_measure_iff_lem_22 _).2 fun m => core_arithmetic_iff_lem_532.2 fun _ hx => matrix_linear_le_lem_260 m S (c.matrix_linear_iff_lem_474.1 hx m)

theorem matrix_linear_eq_lem_11024 {S : M.Sub Unit} (h : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S) : matrixLinearDef_1292 z z' S = S := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup_le fun m => ?_) (c.matrix_linear_eq_lem_8036 S).ge
  rw [c.matrix_linear_eq_lem_12658]
  exact (core_arithmetic_le_lem_2282 _ inf_le_left).trans ((c.convex_measure_iff_lem_22 S).1 h m)

theorem matrix_linear_prop_lem_1470 (S : M.Sub Unit) (b : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrixLinearDef_1292 z z' S ⊓ z.step b) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step b) := by
  simpa only [matrix_linear_eq_lem_11104, ← c.int.1 b] using c.matrix_linear_prop_lem_1336 ⌈b⌉ S
end ConvexMeasureNs98

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville
