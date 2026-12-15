module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs262
open CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem matrix_le_lem_220 (A : M.Sub ρ) : 0 ≤ matrixLinearDef_900 A := ENNReal.toReal_nonneg
theorem core_arithmetic_le_lem_1328 {A B : M.Sub ρ} (h : A ≤ B) : matrixLinearDef_900 A ≤ matrixLinearDef_900 B := ConvexMeasureNs2062.convex_measure_le_lem_2072 h

theorem convex_measure_le_of_mono_lem (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ConvexMeasureNs2062.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ConvexMeasureNs2062.rel A B := by
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (M.convex_measure_le_of_mono_lem t A B)

theorem matrix_linear_prop_of_matrix_lem_112 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    matrixLinearDef_900 (M := M) (A.map t) - matrixLinearDef_900 (M := M) (B.map t) ≤ matrixLinearDef_900 A - matrixLinearDef_900 B := by
  have e := convex_measure_le_of_mono_lem (M := M) t A B
  simp only [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, inf_eq_right.2 h, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 t h)] at e
  exact e

theorem matrix_le_lem_96 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : matrixLinearDef_900 (M := M) (A.map t) ≤ matrixLinearDef_900 A := ConvexMeasureNs826.matrix_le_lem_96 t A

theorem matrix_linear_prop_of_matrix_lem_90 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t A, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 h, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem matrix_linear_le_of_matrix_lem_66 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    suppSumDef (fun j => (v j i : K)) (U i) ≤ matrixDef_148 v U :=
  le_iSup (fun i => CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : K)) (U i)) i

theorem matrix_linear_le_of_matrix_lem_6 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, suppSumDef (fun j => (v j i : K)) (U i) ≤ S) : matrixDef_148 v U ≤ S := iSup_le h

theorem matrix_mono_eq_lem_2 (v : Matrix ρ κ ℤ) : Monotone (matrixDef_148 (M := M) v) := fun _ _ h =>
  matrix_linear_le_of_matrix_lem_6 fun i => (CoreArithmeticNs170.Sub.abs_le_lem_1920 _ (h i)).trans (matrix_linear_le_of_matrix_lem_66 v _ i)

theorem matrix_exists_lem_60 (v : Matrix ρ κ ℤ) : matrixDef_148 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (matrix_linear_le_of_matrix_lem_6 fun _ => (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _).le)

theorem matrix_linear_eq_of_matrix_lem_1136 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixDef_148 v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x _ => ?_) (iSup_le fun j => matrix_linear_le_of_matrix_lem_66 v U (f j)))
  rw [ConvexMeasureNs826.convex_measure_eq_lem_132]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨x j, by rw [(hf j).1]; exact CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, rfl⟩

theorem matrix_eq_lem_1822 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) : matrixDef_148 (M := M) v ⊤ = ⊤ :=
  matrix_linear_eq_of_matrix_lem_1136 fun j => (core_arithmetic_eq_lem_15176 j).imp fun _ hi => ⟨rfl, hi⟩

theorem matrix_linear_eq_of_matrix_lem_1252 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixDef_148 v U).map (matrixMatrixDef_262 K p) = matrixDef_148 (p * v) U := by
  simp only [matrixDef_148, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1176]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrix_eq_lem_676 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixDef_148 (Matrix.fromCols v v') U = matrixDef_148 v (fun i => U (.inl i)) ⊔ matrixDef_148 v' fun i => U (.inr i) := by
  simp only [matrixDef_148, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem matrix_eq_lem_2974 (U : κ → M.Sub Unit) : matrixDef_148 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| matrix_linear_le_of_matrix_lem_6 fun i => by
    show (U i).map _ ≤ ⊥
    convert (CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54 (U i)).le using 2
    ext
    simp

theorem matrix_eq_lem_2590 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : suppSumDef (fun j => q * w j) U = suppSumDef w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [CoreArithmeticNs170.Sub.suppSumDef]
  rw [e, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (IsUnit.mk0 q hq)]
end

private theorem matrix_eq_lem_1874 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrixDef_148 v U = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  ConvexMeasureNs826.matrix_eq_lem_654 (matrixMatrixDef_262 K v) U

theorem sum_le_of_matrix_lem_52 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ConvexMeasureNs2062.rel (matrixDef_148 v U) (matrixDef_148 v V) ≤ ∑ i, ConvexMeasureNs2062.rel (U i) (V i) := by
  rw [matrix_eq_lem_1874, matrix_eq_lem_1874]
  refine (convex_measure_le_of_mono_lem _ _ _).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, M.sum_eq_lem_2270, ENNReal.toReal_sum fun _ _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _]
  exact (Finset.sum_congr rfl fun i _ => ConvexMeasureNs826.core_arithmetic_eq_lem_10086 _ _).le

theorem sum_le_of_matrix_lem_36 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v V) ≤ ∑ i, ConvexMeasureNs2062.rel (U i) (V i) := by
  have e := sum_le_of_matrix_lem_52 v U V
  simp only [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920] at e ⊢
  linarith [core_arithmetic_le_lem_1328 (M := M) (inf_le_right : matrixDef_148 v U ⊓ matrixDef_148 v V ≤ matrixDef_148 v V)]

theorem sum_le_of_matrix_lem_12 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v V) ≤ ∑ i, (matrixLinearDef_900 (U i) - matrixLinearDef_900 (V i)) :=
  (sum_le_of_matrix_lem_36 v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [ConvexMeasureNs2062.rel, inf_eq_right.2 (h i)]; rfl

theorem matrix_sum_eq_lem_162 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 (1 : Matrix ρ ρ ℤ) U) = ∑ j, matrixLinearDef_900 (U j) := by
  rw [matrix_eq_lem_1874, matrix_linear_prop_of_matrix_lem_90 (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    ConvexMeasureNs826.card_sum_eq_lem_26]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrix_linear_le_of_matrix_lem_28 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixDef_148 (v * q) U' ≤ matrixDef_148 v U :=
  matrix_linear_le_of_matrix_lem_6 fun i' => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrixDef_148 v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (matrixDef_148 v U).1.zero_mem using 1; funext j; simp [hq]
    · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 (matrix_linear_le_of_matrix_lem_66 v U i) _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2
        ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_eq_lem_810 (V : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = matrixLinearDef_900 (matrixDef_148 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← matrix_linear_eq_of_matrix_lem_1252, matrix_linear_prop_of_matrix_lem_90 (s := matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_le_lem_174 : matrixLinearDef_900 (matrixDef_148 v fun i => U (.inl i)) + matrixLinearDef_900 (matrixDef_148 v' fun i => U (.inr i)) ≤
    matrixLinearDef_900 (matrixDef_148 (Matrix.fromBlocks v w 0 v') U) := by
  set X := matrixDef_148 (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have mvpoly_poly_coeff_eq_lem_106 : X.map (matrixMatrixDef_262 K P) = matrixDef_148 v' fun i => U (.inr i) := by
    rw [matrix_linear_eq_of_matrix_lem_1252, hP, matrix_eq_lem_676, matrix_eq_lem_2974, bot_sup_eq]
  have det_exists_lem_30 : matrixDef_148 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 K P) ⊥ := by
    refine le_inf (matrix_linear_le_of_matrix_lem_6 fun i => ?_) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (by rw [matrix_linear_eq_of_matrix_lem_1252, hP0, matrix_eq_lem_2974]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact matrix_linear_le_of_matrix_lem_66 _ U (.inl i)
  have := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 K P) X
  rw [mvpoly_poly_coeff_eq_lem_106] at this
  linarith [core_arithmetic_le_lem_1328 det_exists_lem_30, matrix_eq_lem_810 (ρ' := ρ') v fun i => U (.inl i)]

theorem matrix_eq_lem_1528 : matrixLinearDef_900 (matrixDef_148 (Matrix.fromBlocks v 0 0 v') U) =
    matrixLinearDef_900 (matrixDef_148 v fun i => U (.inl i)) + matrixLinearDef_900 (matrixDef_148 v' fun i => U (.inr i)) := by
  refine le_antisymm ((core_arithmetic_le_lem_1328 (matrix_linear_le_of_matrix_lem_6 ?_)).trans (ConvexMeasureNs826.convex_measure_eq_lem_204 _ _).le) (matrix_le_lem_174 v 0 v' U)
  intro i
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.1 hx
  subst hxy
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 (matrix_linear_le_of_matrix_lem_66 v _ i) _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨y, hy, by funext j; simp⟩)
  · convert (matrixDef_148 v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (matrixDef_148 v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 (matrix_linear_le_of_matrix_lem_66 v' _ i) _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end PlacedTensorLiouville.ConvexMeasureNs262
