module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixSumIff

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs2830
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem matrix_linear_exists_lem_306 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem matrix_log_inj_exists_lem (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.ConvexMeasureNs846 ι S (fun _ => α) 0 X (α * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [matrix_le_lem_226 S, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, mul_zero]
    exact ConvexMeasureNs846.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := matrix_linear_exists_lem_306 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (IsAbsExistsPred156 (IsMatrixAbsEqPred e 0) S)
    have core_arithmetic_exists_lem_630 := ConvexMeasureNs846.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.logPrimeSumDef_10 (IsMatrixAbsEqPred e 0) S + X, ?_⟩
    convert core_arithmetic_exists_lem_630 using 1
    simp
    ring

def coreArithmeticDef_404 (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def matrixMatrixDef_284 {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def combinatoricsGraphDef_612 {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem combinatorics_graph_eq_of_matrix_lem_8 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    matrixMatrixDef_284 (g.submatrix id fun i => e (some i)) *
      IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none)) = matrixMatrixDef_284 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, matrixMatrixDef_284, IsMatrixAbsEqPred, combinatoricsGraphDef_612, Matrix.one_apply]
  · simp [Matrix.mul_apply, matrixMatrixDef_284, IsMatrixAbsEqPred, combinatoricsGraphDef_612, Matrix.one_apply]

omit [Fintype κ] in
theorem combinatorics_graph_eq_zero_of_matrix_lem_8 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    coreArithmeticDef_404 g k = (if g k (e none) = 0 then 0 else 1) + coreArithmeticDef_404 (g.submatrix id fun i => e (some i)) k := by
  rw [coreArithmeticDef_404, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem MatrixLogCardStruct {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixMatrixDef_284 g) S) = ConvexMeasureNs826.matrixLinearDef_900 S →
      A.ConvexMeasureNs846 κ (IsAbsExistsPred156 (matrixMatrixDef_284 g) S) b (fun k => c k + coreArithmeticDef_404 g k) X y →
      ∃ X', X + A.logPrimeSumDef_10 (matrixMatrixDef_284 g) S ≤ X' ∧ A.ConvexMeasureNs846 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : matrixMatrixDef_284 g = matrixDef_274 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [matrixMatrixDef_284, matrixDef_274, hk, eq_comm]
    obtain ⟨h0, h_step_hyp_57742⟩ := matrix_linear_eq_zero_of_matrix_lem_98 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_step_hyp_57742 using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [coreArithmeticDef_404]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := matrix_linear_exists_lem_306 hι
    set p := IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : matrixMatrixDef_284 g' * p = matrixMatrixDef_284 g := combinatorics_graph_eq_of_matrix_lem_8 e g
    have h_step_hyp_6472 : IsAbsExistsPred156 (matrixMatrixDef_284 g') (IsAbsExistsPred156 p S) = IsAbsExistsPred156 (matrixMatrixDef_284 g) S := by rw [matrix_inj_eq_lem_38, hmul]
    have h_step_hyp_34028 : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 p S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
      refine le_antisymm (matrix_le_lem_96 _ S) ?_
      rw [← hlg, ← h_step_hyp_6472]
      exact matrix_le_lem_96 _ _
    obtain ⟨X₁, hX, h_step_hyp_57742⟩ := ih (Fin n) (Fintype.card_fin n) g' (IsAbsExistsPred156 p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [h_step_hyp_6472, hlg, h_step_hyp_34028])
      (by
        rw [h_step_hyp_6472]
        convert h using 2 with k
        rw [combinatorics_graph_eq_zero_of_matrix_lem_8 e g k, add_assoc])
    have core_arithmetic_exists_lem_630 := ConvexMeasureNs846.step (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [combinatoricsGraphDef_612] using hab k (e none) (by simpa using hj))
      (by convert h_step_hyp_57742 using 1 <;> funext j <;> cases j <;> simp [combinatoricsGraphDef_612])
    refine ⟨A.logPrimeSumDef_10 p S + X₁, ?_, ?_⟩
    · calc X + A.logPrimeSumDef_10 (matrixMatrixDef_284 g) S
          ≤ X + (A.logPrimeSumDef_10 (matrixMatrixDef_284 g') (IsAbsExistsPred156 p S) + A.logPrimeSumDef_10 p S) := by
            rw [← hmul]
            exact add_le_add_right (matrix_linear_le_of_matrix_lem_74 _ _ S) _
        _ = A.logPrimeSumDef_10 p S + (X + A.logPrimeSumDef_10 (matrixMatrixDef_284 g') (IsAbsExistsPred156 p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, h_step_hyp_34028] at core_arithmetic_exists_lem_630
      simpa [combinatoricsGraphDef_612] using core_arithmetic_exists_lem_630

open Classical in
def matrixDef_554 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (matrixDef_774 κ μ)

omit [Fintype κ] in
theorem combinatorics_graph_eq_lem_2222 (x : ι ⊕ μ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_554 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [matrix_sum_iff_lem_12, matrixDef_554, matrixDef_774, Matrix.one_apply]

theorem matrix_abs_lt_lem_64 [DecidableEq ι] [DecidableEq μ] : (matrixDef_554 ι κ μ).transpose * matrixDef_554 ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrixDef_554, matrixDef_774, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_428 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrixMatrixDef_284 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * matrixDef_554 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrixMatrixDef_284, matrixDef_554, matrixDef_774, Matrix.one_apply, eq_comm]

theorem combinatorics_graph_eq_lem_3034 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    IsAbsExistsPred156 (matrixDef_554 ι κ μ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S') := by
  refine submodule_matrix_sum_eq_lem fun z => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_iff_lem_2, combinatorics_graph_eq_lem_2222]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem matrix_eq_lem_1736 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    IsAbsExistsPred156 (Matrix.fromBlocks g 0 0 1) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [matrix_sum_iff_lem_12, Matrix.one_apply]
  refine submodule_matrix_sum_eq_lem fun z => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem matrix_linear_eq_lem_9680 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ).symm (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T S')) = matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, arithmeticAction A.M.W (matrixDef_274 ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [matrix_sum_iff_lem_12, matrixDef_274, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine submodule_matrix_sum_eq_lem fun z => ?_
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem matrix_log_eq_of_sum_lem (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + coreArithmeticDef_404 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = matrixLogPrimeDef g := by
  simp [matrixLogPrimeDef, coreArithmeticDef_404, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem core_arithmetic_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.ConvexMeasureNs846 (κ ⊕ μ) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.logPrimeSumDef_10 g S ≤ X' ∧ y - matrixLogPrimeDef g ≤ y' ∧
      A.ConvexMeasureNs846 ((ι ⊕ κ) ⊕ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := matrixMatrixDef_284 (Matrix.fromRows g 0) with ht
  have hnew : IsAbsExistsPred156 t (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 ⊥ S')) = matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S' := by
    rw [← combinatorics_graph_eq_lem_3034, matrix_inj_eq_lem_38, matrix_eq_lem_428, matrix_eq_lem_1736]
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 ⊥ S'))) = ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_add, matrix_linear_eq_of_matrix_inj_lem_4 hg]
  have h_eq_hyp_2368 : A.logPrimeSumDef_10 g S ≤ A.logPrimeSumDef_10 t (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 ⊥ S')) := by
    calc A.logPrimeSumDef_10 g S = A.logPrimeSumDef_10 (t * matrixDef_554 ι κ μ) (matrix_linear_prop_lem_1388 S S') := by
          simp [ht, matrix_eq_lem_428, logPrimeSumDef_10, matrix_eq_lem_1186, witt_subspace_eq_zero_of_matrix_lem_4 _ (Matrix.one_mul 1)]
      _ ≤ _ := matrix_linear_le_of_matrix_lem_74 _ _ _
      _ = _ := by rw [matrix_linear_eq_zero_of_matrix_lem_10 matrix_abs_lt_lem_64, add_zero, combinatorics_graph_eq_lem_3034]
  obtain ⟨y', hy, h_card_hyp_132⟩ := h.count_2 (coreArithmeticDef_404 (Matrix.fromRows g 0))
  rw [matrix_log_eq_of_sum_lem] at hy
  rw [← hnew] at h_card_hyp_132
  obtain ⟨X', hX, h_step_hyp_57742⟩ := MatrixLogCardStruct _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg h_card_hyp_132
  refine ⟨X', y', (add_le_add_right h_eq_hyp_2368 _).trans hX, hy, ?_⟩
  have := h_step_hyp_57742.combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ).symm
  rw [matrix_linear_eq_lem_9680] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end MatrixLinearNs2830
end PlacedTensorLiouville
