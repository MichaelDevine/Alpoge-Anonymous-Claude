module
public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2
public import Proofs.MatrixLinear.MatrixLinearNs344LinearRecurrencePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (G : CoreArithmeticNs506 M)

private theorem matrix_linear_mem_lem_2806 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {A : M.Sub Unit} {w : M.W} (hw : w ∈ linearRecurrenceDef A) :
    f.1 w ∈ linearRecurrenceDef (A.matrixLinearDef_58 f) :=
  CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨fun _ => w, hw, rfl⟩

theorem matrix_linear_mem_lem_320 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, IsSubmoduleAbsExistsPred2 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ linearRecurrenceDef (G.suppSumProdDef i)) : f.1 w ∈ linearRecurrenceDef S :=
  matrix_linear_le_lem_818 ((G.convex_measure_lt_lem_160 f i).trans_le (iSup₂_le h)) (matrix_linear_mem_lem_2806 hw)

theorem matrix_linear_mem_lem_1814 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, IsSubmoduleAbsExistsPred2 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ linearRecurrenceDef (G.core_arithmetic_le_lem_36 i)) : f.1 w ∈ linearRecurrenceDef S :=
  matrix_linear_le_lem_818 ((G.convex_measure_iff_lem_298 f i).trans_le (iSup₂_le h)) (matrix_linear_mem_lem_2806 hw)

theorem matrix_linear_le_lem_802 (S : M.Sub Unit) : IsSubmoduleAbsExistsPred2 (0 : M.toCoreArithmeticNs170.matrixLinearDef_1282) ≤ S :=
  (convex_measure_iff_lem_114.2 rfl).trans_le bot_le

theorem matrix_linear_le_lem_1224 {i l : ℤ} (h : i ≤ l) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.suppSumProdDef i := G.convex_measure_le_lem_3404 h
theorem matrix_linear_le_lem_1752 {i l : ℤ} (h : l < i) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.core_arithmetic_le_lem_36 i := G.convex_measure_le_lem_3292 h

theorem matrix_linear_mem_lem_2280 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ linearRecurrenceDef (G.suppSumProdDef i) :=
  matrix_linear_le_lem_818 (G.convex_measure_le_lem_3404 le_rfl) (matrix_linear_mem_lem_2806 trivial)

theorem matrix_linear_le_lem_120 {i : ℤ} {w : M.W} (hw : w ∈ linearRecurrenceDef (G.suppSumProdDef (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ linearRecurrenceDef S :=
  matrix_linear_mem_lem_320 G (fun l hl => by rw [G.matrix_linear_eq_zero_lem_1342 i l (by omega)]; exact matrix_linear_le_lem_802 S) hw

theorem matrix_linear_mem_lem_2642 {i : ℤ} {S : M.Sub Unit} (h₁ : G.core_arithmetic_le_lem_36 i ≤ S) (h₂ : S ≤ G.core_arithmetic_le_lem_36 (i + 1))
    {w : M.W} (hw : w ∈ linearRecurrenceDef S) : (G.π i).1 w ∈ linearRecurrenceDef S := by
  have IsCombinatoricsGraphLtPred14 : (1 - G.π i).1 w ∈ linearRecurrenceDef S := by
    refine matrix_linear_le_lem_818 h₁ (matrix_linear_mem_lem_1814 G (i := i + 1) (fun l hl => ?_) (matrix_linear_le_lem_818 h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.matrix_linear_eq_zero_lem_1342 i l hl.ne', sub_zero]
      exact G.convex_measure_le_lem_3292 hl
    · rw [G.idem, sub_self]
      exact matrix_linear_le_lem_802 _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw IsCombinatoricsGraphLtPred14

theorem sum_mem_lem_1082 (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.sum_mem_lem_870]

theorem sum_mem_lem_1758 (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ linearRecurrenceDef (G.suppSumProdDef T ⊔ G.core_arithmetic_le_lem_36 (-T)) := by
  refine matrix_linear_le_lem_818 (A := IsSubmoduleAbsExistsPred2 _) ?_ (matrix_linear_mem_lem_2806 trivial)
  rw [G.convex_measure_eq_lem_2832]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sum_mem_lem_1082 G]
  split_ifs with hl
  · rw [sub_self]
    exact matrix_linear_le_lem_802 _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.convex_measure_le_lem_3292 h).trans le_sup_right
    · exact (G.convex_measure_le_lem_3404 (by simp_all)).trans le_sup_left

def ArtinGaloisNs2700 (CoreArithmeticNs3500 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.suppSumProdDef T ⊔ G.core_arithmetic_le_lem_36 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i

variable {CoreArithmeticNs3500 : ℤ → M.Sub Unit} {T : ℤ}

theorem sum_mem_lem_1566 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ linearRecurrenceDef (CoreArithmeticNs3500 i)) :
    w ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (matrix_linear_le_lem_818 le_sup_left (sum_mem_lem_1758 G T w))
    (matrix_linear_le_lem_818 le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact matrix_linear_le_lem_818 (Finset.le_sup (f := fun i => G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i) hi) ⟨matrix_linear_mem_lem_2280 G i w, h i hi⟩

theorem sum_mem_lem_668 (h₁ : ∀ i, G.core_arithmetic_le_lem_36 i ≤ CoreArithmeticNs3500 i) (h₂ : ∀ i, CoreArithmeticNs3500 i ≤ G.core_arithmetic_le_lem_36 (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ linearRecurrenceDef (G.suppSumProdDef (i + 1)) ∨ f j ∈ linearRecurrenceDef (CoreArithmeticNs3500 i) ∨ b j = c i) :
    (G.polynomial_rings_eq_lem_74 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := by
  refine sum_mem_lem_1566 G fun i hi => ?_
  have hπ : (G.π i).1 ((G.polynomial_rings_eq_lem_74 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.toCoreArithmeticNs170.matrixLinearDef_1282 => g.1 (∑ j, f j)) (G.convex_measure_eq_lem_3544 c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (matrix_linear_le_lem_120 G hj _)
  · exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_2642 G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem card_le_lem_286 {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    matrixLinearDef_900 (s.sup A) ≤ ∑ j ∈ s, matrixLinearDef_900 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_lem_754]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (core_arithmetic_le_lem_4348 _ _).trans (by gcongr)

theorem sum_le_lem_1234 :
    matrixLinearDef_900 (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) ≤
      matrixLinearDef_900 (G.suppSumProdDef T) + matrixLinearDef_900 (G.core_arithmetic_le_lem_36 (-T)) + ∑ i ∈ Finset.Ico (-T) T, matrixLinearDef_900 (G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i) :=
  (core_arithmetic_le_lem_4348 _ _).trans (add_le_add (core_arithmetic_le_lem_4348 _ _) (card_le_lem_286 _ _))

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
