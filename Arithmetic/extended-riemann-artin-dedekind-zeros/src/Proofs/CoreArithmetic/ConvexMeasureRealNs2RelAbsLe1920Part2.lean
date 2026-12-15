module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLePart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section det_ne_zero_of_lin_indep_lem
variable {M : CoreArithmeticNs170.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem abs_le_lem_1920 (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : suppSumDef v U ≤ suppSumDef v U' :=
  matrix_le_lem_6 _ h

theorem matrix_le_lem_26 (v : σ → ℚ) (U U' : M.Sub Unit) : suppSumDef v (U ⊔ U') = suppSumDef v U ⊔ suppSumDef v U' :=
  Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _

theorem matrix_le_lem_28 (v : σ → ℚ) (U : M.Sub Unit) : suppSumDef v U ≤ pow σ U := by
  have h := sum_le_of_matrix_lem_28 (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rw [matrix_mem_lem_262] at h
  exact h

theorem core_arithmetic_le_lem_5802 (U : M.Sub Unit) : suppSumDef (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| submodule_matrix_iff_lem_4.2 <| le_top.trans (matrix_abs_lt_lem (ι := Unit) (⊥ : M.Sub σ)).ge

theorem matrix_linear_le_lem_1692 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.submodule_iff_lem_6.2 fun i => h (Sub.submodule_iff_lem_6.1 hx i)

theorem core_arithmetic_le_of_matrix_lem_44 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    suppSumDef (fun m => q m i) (U i) ≤ det_ne_zero_of_lin_indep_lem q U :=
  le_sup (f := fun i => suppSumDef (fun m => q m i) (U i)) (mem_univ i)

theorem matrix_le_lem_130 (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    det_ne_zero_of_lin_indep_lem q U ≤ det_ne_zero_of_lin_indep_lem q U' :=
  sup_mono_fun fun i _ => abs_le_lem_1920 _ (h i)

theorem matrix_linear_le_of_matrix_lem_52 (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    det_ne_zero_of_lin_indep_lem q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (h i))

theorem matrix_le_lem_54 (v : σ → ℚ) (U K : M.Sub Unit) : suppSumDef v (U ⊔ K) ≤ suppSumDef v U ⊔ pow σ K :=
  (matrix_le_lem_26 v U K).le.trans (sup_le_sup_left (matrix_le_lem_28 v K) _)

theorem core_arithmetic_eq_of_matrix_lem_640 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, suppSumDef (fun m => q m i) (U i) ⊔ T = suppSumDef (fun m => q' m i) (U' i) ⊔ T) :
    det_ne_zero_of_lin_indep_lem q U ⊔ T = det_ne_zero_of_lin_indep_lem q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (core_arithmetic_le_of_matrix_lem_44 _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (core_arithmetic_le_of_matrix_lem_44 _ _ i) _))

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    (U' : κ → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' := by
  rw [det_ne_zero_of_lin_indep_lem, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

theorem matrix_eq_lem_2984 (K : M.Sub Unit) : polynomial_rings_eq_lem_4394 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine submodule_iff_lem_212 fun x => ?_
  rw [polynomial_rings_eq_lem_4394, core_arithmetic_iff_lem_1006, Sub.submodule_iff_lem_6]
  refine forall_congr' fun k => ?_
  simp only [mem_univ, true_implies]
  have e := matrix_linear_eq_of_matrix_lem_370 (W := M.W) (fun _ : Unit => k) (Matrix.of fun _ m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ i hi => Matrix.one_apply_ne hi.symm) x
  exact matrix_linear_iff_of_matrix_lem.trans (e ▸ Iff.rfl)

theorem matrix_eq_lem_2734 (U : M.Sub Unit) : det_ne_zero_of_lin_indep_lem (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (matrix_linear_le_of_matrix_lem_52 _ fun _ => le_rfl) ?_
  rw [← matrix_eq_lem_2984, polynomial_rings_eq_lem_4394]
  refine core_arithmetic_le_of_matrix_sum_lem (A := fun _ => U) (B := det_ne_zero_of_lin_indep_lem (1 : Matrix σ σ ℚ) fun _ => U)
    (fun j => Matrix.of fun _ m => (1 : Matrix σ σ ℚ) j m)
    (fun j => Matrix.of fun m _ => (1 : Matrix σ σ ℚ) m j) ?_
    fun j => core_arithmetic_le_of_matrix_lem_44 (1 : Matrix σ σ ℚ) (fun _ => U) j
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem submodule_eq_lem_430 (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (matrix_linear_le_lem_1692 le_sup_left) (matrix_linear_le_lem_1692 le_sup_right))
  rw [← matrix_eq_lem_2734, ← matrix_eq_lem_2734 (U := U)]
  exact Finset.sup_le fun i _ => (matrix_le_lem_54 (fun m => (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (core_arithmetic_le_of_matrix_lem_44 (1 : Matrix σ σ ℚ) (fun _ => U) i) _)
end det_ne_zero_of_lin_indep_lem

section rel
variable (M : CoreArithmeticNs3730.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem matrix_sum_le_lem_8 (A B C : M.toCoreArithmeticNs170.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.convex_measure_le_lem_2974 _ (C ⊔ B) _).trans (add_le_add (M.convex_measure_le_lem_2880 A C B) (M.core_arithmetic_eq_lem_5254 B C).le)

theorem sum_le_lem_422 {J : Type} (s : Finset J) (A : J → M.toCoreArithmeticNs170.Sub σ) (C : M.toCoreArithmeticNs170.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.convex_measure_eq_zero_lem_766 bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (matrix_sum_le_lem_8 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_of_matrix_lem_42 (q : Matrix σ ι ℚ) (U X : ι → M.toCoreArithmeticNs170.Sub Unit) {T : M.toCoreArithmeticNs170.Sub σ}
    (h : ∀ i, suppSumDef (fun m => q m i) (X i) ≤ T) : M.rel (det_ne_zero_of_lin_indep_lem q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (sum_le_lem_422 M _ _ _).trans <| sum_le_sum fun i _ =>
    (M.convex_measure_le_lem_3936 _ (h i)).trans (M.convex_measure_le_of_mono_lem _ _ _)
end rel

section contNormDef
variable {M : CoreArithmeticNs3872.{0} ℚ} {A B : M.toCoreArithmeticNs170.Sub Unit} (W : CoreArithmeticNs106 M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem core_arithmetic_eq_of_matrix_lem_300 (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toCoreArithmeticNs170.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i => suppSumDef (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => suppSumDef (fun m => q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.prop_fld_1866]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.prop_fld_2222 _ _ _ le_sup_right
      (sup_le ((matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (hA j))) (matrix_linear_le_lem_1692 hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ => (matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (hA i))) (matrix_linear_le_lem_1692 hBA)),
      ih]
    congr 1
    exact W.matrix_le_fld_4 _ (U j) (by rw [matrix_mem_lem_262]; exact hB j) (by rw [matrix_mem_lem_262]; exact hA j)

theorem core_arithmetic_eq_of_matrix_lem_668 (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toCoreArithmeticNs170.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => W.read Unit (U i)) =
      (M.rel (det_ne_zero_of_lin_indep_lem (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.convex_measure_eq_lem_5094 σ _ _ le_sup_right (sup_le (matrix_linear_le_of_matrix_lem_52 _ hA) (matrix_linear_le_lem_1692 hBA)) le_rfl
      (matrix_linear_le_lem_1692 hBA),
    W.prop_fld_1866, det_ne_zero_of_lin_indep_lem, core_arithmetic_eq_of_matrix_lem_300 W hBA _ hB hA univ, ConvexMeasureNs826.matrixLinearDef_900, matrixDef_148, sup_univ_eq_iSup]
  rfl
end contNormDef

section IsWittProdEqZeroPred
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} {ρ : CoreArithmeticNs1212 r}
  {ρ' : CoreArithmeticNs1212 r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem matrix_eq_lem_2284 (ρ : CoreArithmeticNs1212 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [CoreArithmeticNs1212.low]

theorem core_arithmetic_eq_lem_3360 (k : R) :
    CoreArithmeticNs1212.CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := CoreArithmeticNs1212.CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [matrix_linear_eq_lem_11300 (_ ⊓ _) ⊥, matrix_linear_eq_lem_11300 (_ ⊓ _) ⊥, Sub.matrix_eq_lem_58, Sub.matrix_eq_lem_58, bot_sup_eq,
    bot_sup_eq, matrix_eq_lem_2284, matrix_eq_lem_2284] at h

theorem core_arithmetic_eq_of_matrix_lem_150 {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, CoreArithmeticNs1212.CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    CoreArithmeticNs1212.CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k) σ (det_ne_zero_of_lin_indep_lem q U ⊔ pow σ (ρ.K k))
      (det_ne_zero_of_lin_indep_lem q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [det_ne_zero_of_lin_indep_lem, det_ne_zero_of_lin_indep_lem]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using core_arithmetic_eq_lem_3360 k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (suppSumDef _ (U j)),
      sup_sup_distrib_right (suppSumDef _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) => q m j)
    rw [matrix_eq_lem_2284, matrix_eq_lem_2284] at hj
    exact hj.sup ih
end IsWittProdEqZeroPred

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
