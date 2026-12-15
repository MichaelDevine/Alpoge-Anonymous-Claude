module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExists
public import Proofs.MatrixLinear.MatrixLinearNs344LinearRecurrence
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (G : CoreArithmeticNs506 M)

theorem matrix_linear_mem_lem_320 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, IsSubmoduleAbsExistsPred2 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ linearRecurrenceDef (G.suppSumProdDef i)) : f.1 w ∈ linearRecurrenceDef S :=
  (G.convex_measure_lt_lem_160 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem matrix_linear_mem_lem_1814 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, IsSubmoduleAbsExistsPred2 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ linearRecurrenceDef (G.core_arithmetic_le_lem_36 i)) : f.1 w ∈ linearRecurrenceDef S :=
  (G.convex_measure_iff_lem_298 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem matrix_linear_le_lem_802 (S : M.Sub Unit) : IsSubmoduleAbsExistsPred2 (0 : M.toCoreArithmeticNs170.matrixLinearDef_1282) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem matrix_linear_le_lem_1224 {i l : ℤ} (h : i ≤ l) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.suppSumProdDef i := le_iSup₂ (f := fun l (_ : l ≥ i) => IsSubmoduleAbsExistsPred2 (G.π l)) l h
theorem matrix_linear_le_lem_1752 {i l : ℤ} (h : l < i) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.core_arithmetic_le_lem_36 i := le_iSup₂ (f := fun l (_ : l < i) => IsSubmoduleAbsExistsPred2 (G.π l)) l h

theorem matrix_linear_mem_lem_2280 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ linearRecurrenceDef (G.suppSumProdDef i) := matrix_linear_le_lem_1224 G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem matrix_linear_le_lem_120 {i : ℤ} {w : M.W} (hw : w ∈ linearRecurrenceDef (G.suppSumProdDef (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ linearRecurrenceDef S :=
  matrix_linear_mem_lem_320 G (fun l hl => by rw [G.matrix_linear_eq_zero_lem_1342 i l (by omega)]; exact matrix_linear_le_lem_802 S) hw

theorem matrix_linear_mem_lem_2642 {i : ℤ} {S : M.Sub Unit} (h₁ : G.core_arithmetic_le_lem_36 i ≤ S) (h₂ : S ≤ G.core_arithmetic_le_lem_36 (i + 1)) {w : M.W}
    (hw : w ∈ linearRecurrenceDef S) : (G.π i).1 w ∈ linearRecurrenceDef S := by
  have : (1 - G.π i).1 w ∈ linearRecurrenceDef S := matrix_linear_mem_lem_1814 G (fun l hl => by
    rcases eq_or_ne i l with rfl | coeff_ne_zero_of_val_lem
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact matrix_linear_le_lem_802 S
    · rw [sub_mul, one_mul, G.matrix_linear_eq_zero_lem_1342 i l coeff_ne_zero_of_val_lem, sub_zero]; exact (matrix_linear_le_lem_1752 G (by omega)).trans h₁) (matrix_linear_le_lem_818 h₂ hw)
  simpa using sub_mem hw this

theorem sum_mem_lem_1082 (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.matrix_linear_eq_zero_lem_1342 i l h

theorem sum_mem_lem_1758 (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ linearRecurrenceDef (G.suppSumProdDef T ⊔ G.core_arithmetic_le_lem_36 (-T)) := by
  have : (fun _ => w) ∈ (G.suppSumProdDef T ⊔ G.core_arithmetic_le_lem_36 T).1 := by rw [(G.convex_measure_prop_lem_14 T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, h⟩ := CoreArithmeticNs170.Sub.submodule_matrix_iff_lem.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (matrix_linear_mem_lem_320 G (fun l hl => ?_) (matrix_linear_iff_lem_936.1 hu))
    (matrix_linear_mem_lem_1814 G (fun l hl => ?_) (matrix_linear_iff_lem_936.1 core_arithmetic_eq_lem_15176))
  · rw [sub_mul, one_mul, sum_mem_lem_1082, ite_eq_right (by simp; omega), sub_zero]
    exact (matrix_linear_le_lem_1224 G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_mem_lem_1082]
    split_ifs with h
    · rw [sub_self]; exact matrix_linear_le_lem_802 _
    · rw [sub_zero]
      exact (matrix_linear_le_lem_1752 G (by simp at h; omega)).trans le_sup_right

def ArtinGaloisNs2700 (CoreArithmeticNs3500 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.suppSumProdDef T ⊔ G.core_arithmetic_le_lem_36 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i

variable {CoreArithmeticNs3500 : ℤ → M.Sub Unit} {T : ℤ}

theorem sum_mem_lem_1566 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ linearRecurrenceDef (CoreArithmeticNs3500 i)) : w ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := matrix_linear_le_lem_818 le_sup_left (sum_mem_lem_1758 G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := sum_mem fun i hi =>
    matrix_linear_le_lem_818 ((Finset.le_sup (f := fun i => G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i) hi).trans le_sup_right) ⟨matrix_linear_mem_lem_2280 G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem sum_mem_lem_668 (h₁ : ∀ i, G.core_arithmetic_le_lem_36 i ≤ CoreArithmeticNs3500 i) (h₂ : ∀ i, CoreArithmeticNs3500 i ≤ G.core_arithmetic_le_lem_36 (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ linearRecurrenceDef (G.suppSumProdDef (i + 1)) ∨ f j ∈ linearRecurrenceDef (CoreArithmeticNs3500 i) ∨ b j = c i) :
    (G.polynomial_rings_eq_lem_74 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ linearRecurrenceDef (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) := by
  refine sum_mem_lem_1566 G fun i hi => ?_
  have e : (G.π i).1 ((G.polynomial_rings_eq_lem_74 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.convex_measure_eq_lem_3544 c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (matrix_linear_le_lem_120 G hj _)
  · exact Submodule.smul_mem _ _ (matrix_linear_mem_lem_2642 G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem card_le_lem_286 {J : Type} (s : Finset J) (A : J → M.Sub Unit) : matrixLinearDef_900 (s.sup A) ≤ ∑ j ∈ s, matrixLinearDef_900 (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact convex_measure_eq_zero_lem_754.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (core_arithmetic_le_lem_4348 _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_1234 : matrixLinearDef_900 (ArtinGaloisNs2700 G CoreArithmeticNs3500 T) ≤ matrixLinearDef_900 (G.suppSumProdDef T) + matrixLinearDef_900 (G.core_arithmetic_le_lem_36 (-T)) + ∑ i ∈ Finset.Ico (-T) T, matrixLinearDef_900 (G.suppSumProdDef i ⊓ CoreArithmeticNs3500 i) :=
  (core_arithmetic_le_lem_4348 _ _).trans (add_le_add (core_arithmetic_le_lem_4348 _ _) (card_le_lem_286 _ _))

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
