module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem880Part2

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

theorem matrix_linear_le_lem_260 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m S ≤ matrixLinearDef_1292 z z' S := le_iSup (abs_exists_lem_108 z z' · S) m

theorem matrix_linear_eq_lem_11104 (U : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : Unit => U) = U :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_eq_lem_144 {f g k : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem matrix_linear_iff_lem_1002 (m : ℤ) (w : M.W) : (abelianHeightsDef_4 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace ConvexMeasureNs98
variable (c : ConvexMeasureNs98 z z' R e)
include c

theorem submodule_iff_lem_6 {m : ℤ} {x : ι → M.W} : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [matrix_linear_iff_lem_502, ← c.IsAbsExistsPred156 m, core_arithmetic_iff_lem_362 (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_iff_lem_104 {m : ℤ} {x : ι → M.W} :
    x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.submodule_iff_lem_6 (m := m + 1)

theorem sum_iff_lem_26 {m : ℤ} {x : ι → M.W} : x ∈ (sum_eq_of_has_deriv_lem fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [matrix_linear_iff_lem_502, ← c.convex_measure_le_lem_598 m, core_arithmetic_iff_lem_362 (c.convex_measure_eq_lem_4422 (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem matrix_linear_eq_lem_4232 (m : ℤ) : (sum_eq_of_has_deriv_lem fun _ : ι => z.step m) = (⊤ : M.Sub ι).matrixLinearDef_58 (e m) :=
  CoreArithmeticNs170.Sub.ext fun _ => c.submodule_iff_lem_6.trans (core_arithmetic_iff_lem_362 (c.idem m)).symm

omit [Fintype ι] in
theorem sum_mem_lem_1180 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (abelianHeightsDef_4 e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_le_lem_734]
  rfl

theorem matrix_linear_iff_lem_1208 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (abs_exists_lem_108 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (abelianHeightsDef_4 e m).1 (s i)) = x := by
  have idem := matrix_linear_eq_lem_144 (c.idem (m + 1))
  simp only [abs_exists_lem_108, matrix_linear_iff_lem_16, submodule_matrix_iff_lem, c.submodule_iff_lem_6, c.matrix_linear_iff_lem_104, c.sum_iff_lem_26]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [matrix_linear_iff_lem_1002, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [matrix_linear_iff_lem_1002, fix, sub_eq_add_neg]⟩, fun i => by simp [matrix_linear_iff_lem_1002, fix, idem]⟩

theorem matrix_linear_eq_lem_12658 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m S = (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m).matrixLinearDef_58 (abelianHeightsDef_4 e m) :=
  CoreArithmeticNs170.Sub.ext fun _ => c.matrix_linear_iff_lem_1208.trans (by simp only [Sub.matrix_linear_iff_lem_84, matrix_linear_iff_lem_16, c.submodule_iff_lem_6, and_assoc])

theorem matrix_linear_iff_lem_474 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (matrixLinearDef_1292 z z' S).1 ↔ ∀ m, (fun i => (abelianHeightsDef_4 e m).1 (x i)) ∈ (abs_exists_lem_108 z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : matrixLinearDef_1292 z z' S ≤ (abs_exists_lem_108 z z' m S).IsMatrixLinearIffPred130 (abelianHeightsDef_4 e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.matrix_linear_iff_lem_1208.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.matrix_linear_iff_lem_1208.2 ⟨s, hs, fix, funext fun i => (matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_588 l) _).symm⟩
    · simp only [Sub.matrix_linear_iff_lem_148, matrix_linear_eq_lem_144 (c.abs_sum_eq_zero_lem_16 hl.symm)]
      exact zero_mem _
  · rw [← c.sum_mem_lem_1180 x]
    exact (matrixLinearDef_1292 z z' S).1.sum_mem fun m _ => matrix_linear_le_lem_260 m S (h m)

theorem matrix_linear_eq_lem_8270 (m : ℤ) (S : M.Sub ι) : abs_exists_lem_108 z z' m (matrixLinearDef_1292 z z' S) = abs_exists_lem_108 z z' m S := by
  refine CoreArithmeticNs170.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.matrix_linear_iff_lem_1208.1 hx
  · exact c.matrix_linear_iff_lem_474.1 hs m
  · exact c.matrix_linear_iff_lem_1208.2 ⟨_, matrix_linear_le_lem_260 m S hx, fun i => matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_218 le_rfl) _,
      funext fun i => matrix_linear_eq_lem_144 (c.convex_measure_eq_zero_lem_588 m) _⟩

theorem core_arithmetic_eq_lem_8102 (m : ℤ) (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) =
    ConvexMeasureNs826.matrixLinearDef_900 (abs_exists_lem_108 z z' m S) + ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) ⊓ Sub.IsMatrixLinearIffPred130 (abelianHeightsDef_4 e m) ⊥ = S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step (m + 1 : ℤ) := by
    refine CoreArithmeticNs170.Sub.ext fun x => ?_
    simp only [matrix_linear_iff_lem_16, Sub.matrix_linear_iff_lem_148, submodule_iff_lem_2, c.submodule_iff_lem_6, funext_iff, Pi.zero_apply, matrix_linear_iff_lem_1002, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, matrix_linear_eq_lem_144 (c.convex_measure_le_lem_102 (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.matrix_linear_eq_lem_12658, ← ker]
  exact ConvexMeasureNs826.convex_measure_eq_lem_1664 _ _

theorem matrix_linear_prop_lem_1336 (m : ℤ) (S : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrixLinearDef_1292 z z' S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ sum_eq_of_has_deriv_lem fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → ConvexMeasureNs826.matrixLinearDef_900 (M := M) (T ⊓ sum_eq_of_has_deriv_lem fun _ => z.step n) = 0 :=
    fun T n h => by rw [convex_measure_mem_lem_326 c.int h, matrix_linear_eq_lem_10586, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.core_arithmetic_eq_lem_8102 _ (matrixLinearDef_1292 z z' S), c.core_arithmetic_eq_lem_8102 _ S, c.matrix_linear_eq_lem_8270, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.core_arithmetic_eq_lem_8102 _ (matrixLinearDef_1292 z z' S), c.core_arithmetic_eq_lem_8102 _ S, c.matrix_linear_eq_lem_8270, sub_add_cancel, ih]

theorem matrix_linear_eq_lem_8036 (S : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (matrixLinearDef_1292 z z' S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have := c.matrix_linear_prop_lem_1336 (-R) S
  rwa [sum_mem_lem_880 c.int le_rfl, convex_measure_eq_lem_6178, inf_top_eq, inf_top_eq] at this

theorem convex_measure_eq_lem_4392 : matrixLinearDef_1292 z z' (⊤ : M.Sub ι) = ⊤ := ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (c.matrix_linear_eq_lem_8036 ⊤).ge

theorem matrix_eq_lem_420 : matrixLinearDef_1292 z z' (⊥ : M.Sub ι) = ⊥ := (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (c.matrix_linear_eq_lem_8036 ⊥).le).symm

theorem matrix_linear_le_of_matrix_lem_62 (t : Matrix κ ι K) (A : M.Sub ι) : (matrixLinearDef_1292 z z' A).map t ≤ matrixLinearDef_1292 z z' (A.map t) := by
  rw [matrixLinearDef_1292, matrixLinearDef_1292, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_mono fun m => ?_
  rw [c.matrix_linear_eq_lem_12658, c.matrix_linear_eq_lem_12658, ← Sub.matrix_linear_eq_of_matrix_lem_478]
  refine Sub.core_arithmetic_le_lem_2282 _ ((matrix_le_lem _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.matrix_linear_eq_lem_4232, c.matrix_linear_eq_lem_4232, ← Sub.matrix_linear_eq_of_matrix_lem_478]
  exact Sub.core_arithmetic_le_lem_2282 _ le_top

theorem matrix_linear_le_of_matrix_lem_34 (t : Matrix κ ι K) (B : M.Sub κ) : matrixLinearDef_1292 z z' (B.tensorLiouvilleDef_10 t) ≤ (matrixLinearDef_1292 z z' B).tensorLiouvilleDef_10 t :=
  matrix_iff_lem_18.1 ((c.matrix_linear_le_of_matrix_lem_62 t _).trans (matrix_linear_mem_of_mvpoly_poly_lem_184 (matrix_iff_lem_18.2 le_rfl)))

theorem core_arithmetic_eq_lem_7628 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    abs_exists_lem_108 z z' m (A.convex_measure_eq_lem_4092 B) = (abs_exists_lem_108 z z' m A).convex_measure_eq_lem_4092 (abs_exists_lem_108 z z' m B) := by
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  simp only [c.matrix_linear_iff_lem_1208, Sub.matrix_linear_iff_lem_678]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, matrix_linear_eq_lem_13958⟩, b, hb, fb, artin_galois_le_lem_2990⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun matrix_linear_eq_lem_13958 i, congrFun artin_galois_le_lem_2990 k]

theorem matrix_linear_eq_lem_10316 (A : M.Sub ι) (B : M.Sub κ) : matrixLinearDef_1292 z z' (A.convex_measure_eq_lem_4092 B) = (matrixLinearDef_1292 z z' A).convex_measure_eq_lem_4092 (matrixLinearDef_1292 z z' B) :=
  CoreArithmeticNs170.Sub.ext fun _ => by simp only [c.matrix_linear_iff_lem_474, c.core_arithmetic_eq_lem_7628, Sub.matrix_linear_iff_lem_678, forall_and]

theorem matrix_linear_eq_lem_6690 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' (matrixLinearDef_1292 z z' S) :=
  (c.convex_measure_iff_lem_22 _).2 fun m => Sub.core_arithmetic_iff_lem_532.2 fun _ hx => matrix_linear_le_lem_260 m S (c.matrix_linear_iff_lem_474.1 hx m)

theorem matrix_linear_eq_lem_11024 {S : M.Sub Unit} (h : FilteredRingGrading.ConvexMeasureShiftNs2 z z' S) : matrixLinearDef_1292 z z' S = S := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup_le fun m => ?_) (c.matrix_linear_eq_lem_8036 S).ge
  rw [c.matrix_linear_eq_lem_12658]
  exact (Sub.core_arithmetic_le_lem_2282 _ inf_le_left).trans ((c.convex_measure_iff_lem_22 S).1 h m)

theorem matrix_linear_prop_lem_1470 (S : M.Sub Unit) (b : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrixLinearDef_1292 z z' S ⊓ z.step b) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step b) := by
  have := c.matrix_linear_prop_lem_1336 ⌈b⌉ S
  rwa [matrix_linear_eq_lem_11104, ← c.int.1 b] at this
end ConvexMeasureNs98

end ConvexMeasureNs2026.ConvexMeasureNs1074
end PlacedTensorLiouville
