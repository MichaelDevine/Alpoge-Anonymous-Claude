module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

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
    (U i).suppSumDef (fun j => v j i) ≤ submodule_abs_le_of_matrix_lem v U :=
  Finset.le_sup (f := fun i => (U i).suppSumDef fun j => v j i) (Finset.mem_univ i)

theorem matrix_linear_le_lem {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).suppSumDef (fun j => v j i) ≤ B) : submodule_abs_le_of_matrix_lem v U ≤ B := Finset.sup_le fun i _ => h i

theorem matrix_linear_le_lem_10 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : submodule_abs_le_of_matrix_lem v U ≤ submodule_abs_le_of_matrix_lem v V :=
  matrix_linear_le_lem fun i => (abs_le_lem_1920 _ (h i)).trans (matrix_le_lem_164 v V i)

theorem matrix_eq_lem_180 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') U = submodule_abs_le_of_matrix_lem v (fun i => U (.inl i)) ⊔ submodule_abs_le_of_matrix_lem v' fun i => U (.inr i) := by
  refine le_antisymm (matrix_linear_le_lem ?_) (sup_le (matrix_linear_le_lem fun i => ?_) (matrix_linear_le_lem fun i => ?_))
  · rintro (i | i)
    · exact (matrix_le_lem_164 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (matrix_le_lem_164 v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact matrix_le_lem_164 (Matrix.fromCols v v') U (.inl i)
  · exact matrix_le_lem_164 (Matrix.fromCols v v') U (.inr i)

theorem matrix_le_lem_28 (v : ρ → R) (U : M.Sub Unit) : U.suppSumDef v ≤ U.pow ρ := by
  have h := sum_le_of_matrix_lem_28 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [matrix_mem_lem_262] at h

theorem matrix_iff_lem_140 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) U ≤ (U j).tensorLiouvilleDef_10 (matrixDef_76 R fun _ => j) := matrix_linear_le_lem fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := matrix_linear_iff_lem_1240.1 hy
      rw [core_arithmetic_iff_lem_32]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact core_arithmetic_iff_lem_32.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => matrix_le_lem_164 1 U i (matrix_linear_iff_lem_1240.2 ⟨x i, h i, rfl⟩)

theorem matrix_eq_lem_1622 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = submodule_abs_le_of_matrix_lem 1 fun j => V ⊓ U j :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_16, matrix_iff_lem_140, submodule_iff_lem_6]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem matrix_mem_lem_40 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : IsMatrixMatrixExistsPred18 v) : CoreArithmeticEvalNs v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem matrix_sum_le_lem_8 (A A' B : M.toCoreArithmeticNs170.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.core_arithmetic_le_lem_324 A A' B)

theorem sum_le_of_matrix_lem_18 (v : Matrix ρ κ R) (U : κ → M.toCoreArithmeticNs170.Sub Unit) (B : M.toCoreArithmeticNs170.Sub ρ) :
    M.rel (submodule_abs_le_of_matrix_lem v U) B ≤ ∑ i, M.rel ((U i).suppSumDef fun j => v j i) B := by
  classical
  unfold submodule_abs_le_of_matrix_lem
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.convex_measure_eq_zero_lem_766 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (matrix_sum_le_lem_8 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_mem_of_mono_lem_6 {A : ℕ → M.toCoreArithmeticNs170.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.matrix_linear_eq_zero_lem_1078]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ρ : Type} [Fintype ρ]

theorem matrix_eq_lem_296 [DecidableEq ρ] (U : ρ → M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U := by
  have e : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = ⨅ j, (U j).tensorLiouvilleDef_10 (matrixDef_76 K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => matrix_iff_lem_140.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact core_arithmetic_iff_lem_32.1 (iInf_le (fun j => (U j).tensorLiouvilleDef_10 (matrixDef_76 K fun _ : Unit => j)) j hx)
  · exact core_arithmetic_iff_lem_32.2 (matrix_iff_lem_140.1 hx j)

theorem matrix_linear_le_lem_1252 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    ConvexMeasureNs826.matrixLinearDef_900 (B ⊔ C) - ConvexMeasureNs826.matrixLinearDef_900 B ≤ ConvexMeasureNs826.matrixLinearDef_900 (A ⊔ C) - ConvexMeasureNs826.matrixLinearDef_900 A := by
  have h₁ := ConvexMeasureNs2062.convex_measure_le_lem_3936 C h
  rwa [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, sup_comm C, sup_comm C] at h₁

theorem matrix_linear_le_lem_1156 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.suppSumDef v ≤ B) :
    ConvexMeasureNs826.matrixLinearDef_900 (B ⊔ U'.suppSumDef v) - ConvexMeasureNs826.matrixLinearDef_900 B ≤ ConvexMeasureNs826.matrixLinearDef_900 U' - ConvexMeasureNs826.matrixLinearDef_900 U := by
  refine (matrix_linear_le_lem_1252 hB _).trans ?_
  rw [sup_eq_right.2 (abs_le_lem_1920 v h), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (abs_le_lem_1920 v h), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 h]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (M.toCoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _)

theorem matrix_linear_prop_lem_628 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ K) U) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
  unfold submodule_abs_le_of_matrix_lem
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  | insert i s hi ih =>
    have hcol : ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((U i).suppSumDef fun j => (1 : Matrix ρ ρ K) j i) = ConvexMeasureNs826.matrixLinearDef_900 (U i) := by
      have hs : matrixDef_76 K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [core_arithmetic_eq_of_matrix_lem_92]
      have := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [core_arithmetic_eq_of_matrix_lem_10 hs, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at this
      exact this.symm
    have det_exists_lem_30 : (s.sup fun k => (U k).suppSumDef fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).tensorLiouvilleDef_10 (matrixDef_76 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := matrix_linear_iff_lem_1240.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine core_arithmetic_iff_lem_32.2 (Sub.submodule_iff_lem_2.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).suppSumDef fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).suppSumDef fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := matrix_linear_iff_lem_1240.1 hy.1
      have h₀ := congrFun (Sub.submodule_iff_lem_2.1 (core_arithmetic_iff_lem_32.1 (det_exists_lem_30 hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.submodule_iff_lem_2.2 ?_
      funext
      simp [h₀]
    have absDef_164 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (M := M) ((U i).suppSumDef fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).suppSumDef fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero, hcol, ih] at absDef_164
    rw [Finset.sup_insert, Finset.sum_insert hi, absDef_164]
end ConvexMeasureNs826

end ConvexMeasureNs786
end PlacedTensorLiouville
