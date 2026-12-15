module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section PP
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_le_lem_164 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).suppSumDef (fun j => v j i) ≤ submodule_abs_le_of_matrix_lem v U := by
  exact Finset.le_sup (f := fun i => (U i).suppSumDef fun j => v j i) (Finset.mem_univ i)
theorem matrix_linear_le_lem {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).suppSumDef (fun j => v j i) ≤ B) : submodule_abs_le_of_matrix_lem v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem matrix_linear_le_lem_10 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    submodule_abs_le_of_matrix_lem v U ≤ submodule_abs_le_of_matrix_lem v V := by
  exact matrix_linear_le_lem fun i => (abs_le_lem_1920 _ (h i)).trans (matrix_le_lem_164 v V i)
theorem matrix_eq_lem_180 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ submodule_abs_le_of_matrix_lem v' fun i => U (.inr i) := by
  refine le_antisymm (matrix_linear_le_lem ?_)
    (sup_le (matrix_linear_le_lem fun i => matrix_le_lem_164 (Matrix.fromCols v v') U (.inl i))
      (matrix_linear_le_lem fun i => matrix_le_lem_164 (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (matrix_le_lem_164 v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (matrix_le_lem_164 v' (fun i => U (.inr i)) i)
theorem matrix_le_lem_28 (v : ρ → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
  exact CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun i => U.1.smul_mem (v i) hw
theorem matrix_iff_lem_140 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem matrix_eq_lem_1622 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = submodule_abs_le_of_matrix_lem 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_iff_lem_140, CoreArithmeticNs170.Sub.submodule_iff_lem_6]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem matrix_mem_lem_40 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : IsMatrixMatrixExistsPred18 v) : CoreArithmeticEvalNs v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem matrix_sum_le_lem_8 (A A' B : M.toCoreArithmeticNs170.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.convex_measure_le_lem_2974 _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.convex_measure_le_lem_2880 A B A') (by simpa [sup_comm] using M.convex_measure_le_lem_2880 A' B B)
theorem sum_le_of_matrix_lem_18 (v : Matrix ρ κ R) (U : κ → M.toCoreArithmeticNs170.Sub Unit) (B : M.toCoreArithmeticNs170.Sub ρ) :
    M.rel (submodule_abs_le_of_matrix_lem v U) B ≤ ∑ i, M.rel ((U i).suppSumDef fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).suppSumDef fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).suppSumDef fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.convex_measure_eq_zero_lem_766 (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (matrix_sum_le_lem_8 M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_mem_of_mono_lem_6 {A : ℕ → M.toCoreArithmeticNs170.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.convex_measure_eq_zero_lem_766 le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ρ : Type} [Fintype ρ]

theorem matrix_eq_lem_296 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => matrix_iff_lem_140.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 ((iInf_le _ j : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ?_
    convert (matrix_iff_lem_140.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem matrix_linear_le_lem_1252 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    ConvexMeasureNs826.matrixLinearDef_900 (B ⊔ C) - ConvexMeasureNs826.matrixLinearDef_900 B ≤ ConvexMeasureNs826.matrixLinearDef_900 (A ⊔ C) - ConvexMeasureNs826.matrixLinearDef_900 A := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_lem_6674 B C
  have h2 := ConvexMeasureNs826.convex_measure_eq_lem_6674 A C
  have h3 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_right C h)
  linarith
theorem matrix_linear_le_lem_1156 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.suppSumDef v ≤ B) :
    ConvexMeasureNs826.matrixLinearDef_900 (B ⊔ U'.suppSumDef v) - ConvexMeasureNs826.matrixLinearDef_900 B ≤ ConvexMeasureNs826.matrixLinearDef_900 U' - ConvexMeasureNs826.matrixLinearDef_900 U := by
  have h1 := matrix_linear_le_lem_1252 hB (U'.suppSumDef v)
  rw [sup_eq_right.2 (abs_le_lem_1920 v h)] at h1
  have h2 : ConvexMeasureNs826.matrixLinearDef_900 U = ConvexMeasureNs826.matrixLinearDef_900 (U.suppSumDef v) +
      ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun i (_ : Unit) => v i) ⊥) := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 _ U
  have h3 : ConvexMeasureNs826.matrixLinearDef_900 U' = ConvexMeasureNs826.matrixLinearDef_900 (U'.suppSumDef v) +
      ConvexMeasureNs826.matrixLinearDef_900 (U' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun i (_ : Unit) => v i) ⊥) := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 _ U'
  have h4 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone
    (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem matrix_linear_prop_lem_628 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
  have e : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U =
      (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92 1 U
  have hp : (submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 U := by
    rw [e]
    refine (CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _).trans ?_
    convert CoreArithmeticNs170.Sub.matrix_eq_lem (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← ConvexMeasureNs826.card_sum_eq_lem_26 U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact ConvexMeasureNs826.matrix_le_lem_96 _ _
  · rw [← hp]
    exact ConvexMeasureNs826.matrix_le_lem_96 _ _
end ConvexMeasureNs826

end ConvexMeasureNs786
end PlacedTensorLiouville
