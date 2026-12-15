module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs262
open CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem matrix_le_lem_220 (A : M.Sub ρ) : 0 ≤ matrixLinearDef_900 A := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 A
theorem core_arithmetic_le_lem_1328 {A B : M.Sub ρ} (h : A ≤ B) : matrixLinearDef_900 A ≤ matrixLinearDef_900 B := tendsto_mono_exists_lem_2.monotone h

theorem matrix_linear_prop_of_matrix_lem_112 (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    matrixLinearDef_900 (M := M) (A.map t) - matrixLinearDef_900 (M := M) (B.map t) ≤ matrixLinearDef_900 A - matrixLinearDef_900 B := by
  have := core_arithmetic_le_lem_1328 (inf_le_inf_right (tensorLiouvilleDef_10 t ⊥) h)
  linarith [convex_measure_eq_of_matrix_lem_64 t A, convex_measure_eq_of_matrix_lem_64 t B]

theorem matrix_le_lem_96 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : matrixLinearDef_900 (M := M) (A.map t) ≤ matrixLinearDef_900 A := by
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_58, convex_measure_eq_zero_lem_754, sub_zero] using matrix_linear_prop_of_matrix_lem_112 t (bot_le : ⊥ ≤ A)

theorem matrix_linear_prop_of_matrix_lem_90 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  rw [convex_measure_eq_of_matrix_lem_64 t A, core_arithmetic_eq_of_matrix_lem_10 h, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem convex_measure_le_of_mono_lem (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ConvexMeasureNs2062.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ConvexMeasureNs2062.rel A B :=
  (sub_le_sub_left (core_arithmetic_le_lem_1328 (matrix_le_lem t A B)) _).trans (matrix_linear_prop_of_matrix_lem_112 t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem matrix_linear_le_of_matrix_lem_66 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    suppSumDef (fun j => (v j i : K)) (U i) ≤ matrixDef_148 v U := le_iSup (fun i => suppSumDef (fun j => (v j i : K)) (U i)) i

theorem matrix_linear_le_of_matrix_lem_6 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, suppSumDef (fun j => (v j i : K)) (U i) ≤ S) : matrixDef_148 v U ≤ S := iSup_le h

theorem matrix_mono_eq_lem_2 (v : Matrix ρ κ ℤ) : Monotone (matrixDef_148 (M := M) v) :=
  fun _ _ h => iSup_mono fun i => abs_le_lem_1920 _ (h i)

theorem matrix_exists_lem_60 (v : Matrix ρ κ ℤ) : matrixDef_148 (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (matrix_linear_le_of_matrix_lem_6 fun _ => (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _).le)

theorem matrix_linear_eq_of_matrix_lem_1136 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixDef_148 v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, core_arithmetic_eq_lem_15176⟩ := h j
  refine matrix_linear_le_of_matrix_lem_66 v U i (matrix_linear_iff_lem_1240.2 ⟨x j, hU ▸ submodule_iff_lem_4 _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [core_arithmetic_eq_lem_15176, e]

theorem matrix_eq_lem_1822 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) : matrixDef_148 (M := M) v ⊤ = ⊤ :=
  matrix_linear_eq_of_matrix_lem_1136 fun j => (core_arithmetic_eq_lem_15176 j).imp fun _ h => ⟨rfl, h⟩

theorem matrix_linear_eq_of_matrix_lem_1252 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixDef_148 v U).map (matrixMatrixDef_262 K p) = matrixDef_148 (p * v) U := by
  refine ((submodule_matrix_iff_lem_2 (matrixMatrixDef_262 K p)).l_iSup (f := fun i => suppSumDef (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [matrix_linear_eq_of_matrix_lem_1176]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem matrix_eq_lem_676 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixDef_148 (Matrix.fromCols v v') U = matrixDef_148 v (fun i => U (.inl i)) ⊔ matrixDef_148 v' fun i => U (.inr i) :=
  iSup_sum

theorem matrix_eq_lem_2974 (U : κ → M.Sub Unit) : matrixDef_148 (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (matrix_linear_le_of_matrix_lem_6 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
    exact submodule_iff_lem_2.2 (by funext j; simp))

theorem matrix_eq_lem_2590 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : suppSumDef (fun j => q * w j) U = suppSumDef w U :=
  matrix_linear_eq_of_matrix_lem_842 hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem sum_le_of_matrix_lem_52 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ConvexMeasureNs2062.rel (matrixDef_148 v U) (matrixDef_148 v V) ≤ ∑ i, ConvexMeasureNs2062.rel (U i) (V i) := by
  rw [matrixDef_148, ← Finset.sup_univ_eq_iSup]
  exact (ConvexMeasureNs2062.sum_le_lem_888 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (matrix_linear_le_of_matrix_lem_66 v V i)).trans (convex_measure_le_of_mono_lem _ _ _))

theorem sum_le_of_matrix_lem_36 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v V) ≤ ∑ i, ConvexMeasureNs2062.rel (U i) (V i) :=
  (sub_le_sub_left (core_arithmetic_le_lem_1328 inf_le_right) _).trans (sum_le_of_matrix_lem_52 v U V)

theorem sum_le_of_matrix_lem_12 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v V) ≤ ∑ i, (matrixLinearDef_900 (U i) - matrixLinearDef_900 (V i)) := by
  refine (sum_le_of_matrix_lem_36 v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [ConvexMeasureNs2062.rel, inf_eq_right.2 (h i)]
  rfl

theorem matrix_sum_eq_lem_162 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 (1 : Matrix ρ ρ ℤ) U) = ∑ j, matrixLinearDef_900 (U j) := by
  have up := sum_le_of_matrix_lem_12 (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := sum_le_of_matrix_lem_12 (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [matrix_eq_lem_1822 fun j => ⟨j, fun j' => Matrix.one_apply⟩, card_eq_lem_38] at low
  simp only [matrix_exists_lem_60, Pi.bot_apply, convex_measure_eq_zero_lem_754, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [ConvexMeasureNs826.mass_2] at low
  linarith

omit [Fintype κ'] in
theorem matrix_linear_le_of_matrix_lem_28 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixDef_148 (v * q) U' ≤ matrixDef_148 v U := by
  refine matrix_linear_le_of_matrix_lem_6 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (matrix_linear_le_of_matrix_lem_66 v U i (matrix_linear_iff_lem_1240.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrix_eq_lem_810 (V : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = matrixLinearDef_900 (matrixDef_148 v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← matrix_linear_eq_of_matrix_lem_1252]
  refine matrix_linear_prop_of_matrix_lem_90 (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem matrix_le_lem_174 : matrixLinearDef_900 (matrixDef_148 v fun i => U (.inl i)) + matrixLinearDef_900 (matrixDef_148 v' fun i => U (.inr i)) ≤
    matrixLinearDef_900 (matrixDef_148 (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (matrixDef_148 (Matrix.fromBlocks v w 0 v') U).map (matrixMatrixDef_262 K p) = matrixDef_148 v' fun i => U (.inr i) := by
    rw [matrix_linear_eq_of_matrix_lem_1252, Matrix.fromCols_mul_fromBlocks, matrix_eq_lem_676]
    simp [matrix_eq_lem_2974]
  have ker : matrixDef_148 (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      matrixDef_148 (Matrix.fromBlocks v w 0 v') U ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 K p) ⊥ := by
    refine le_inf ?_ (matrix_iff_lem_18.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_lem_676]
      exact le_sup_left
    · rw [matrix_linear_eq_of_matrix_lem_1252, Matrix.fromCols_mul_fromRows]
      simp [matrix_eq_lem_2974]
  rw [convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 K p) (matrixDef_148 (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← matrix_eq_lem_810 (ρ' := ρ') v]
  exact add_le_add le_rfl (core_arithmetic_le_lem_1328 ker)

theorem matrix_eq_lem_1528 : matrixLinearDef_900 (matrixDef_148 (Matrix.fromBlocks v 0 0 v') U) =
    matrixLinearDef_900 (matrixDef_148 v fun i => U (.inl i)) + matrixLinearDef_900 (matrixDef_148 v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (matrix_le_lem_174 v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, matrix_eq_lem_676, e, e', ← matrix_linear_eq_of_matrix_lem_1252, ← matrix_linear_eq_of_matrix_lem_1252]
  refine le_trans (le_add_of_nonneg_right (matrix_le_lem_220 _)) ((convex_measure_eq_lem_6674 _ _).trans_le ?_)
  exact add_le_add (matrix_le_lem_96 _ _) (matrix_le_lem_96 _ _)
end Blocks

end PlacedTensorLiouville.ConvexMeasureNs262
