module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixSumIffPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs2830
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem matrix_linear_exists_lem_306 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem core_arithmetic_exists_lem_1008 (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.ConvexMeasureNs846 ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, ConvexMeasureNs846.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := matrix_linear_exists_lem_306 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (IsAbsExistsPred156 (IsMatrixAbsEqPred e 0) S)
    have hX' : A.ConvexMeasureNs846 (Fin n) (IsAbsExistsPred156 (IsMatrixAbsEqPred e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := ConvexMeasureNs846.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem matrix_log_inj_exists_lem (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.ConvexMeasureNs846 ι S (fun _ => α) 0 X (α * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := core_arithmetic_exists_lem_1008 (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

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
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [matrixMatrixDef_284, IsMatrixAbsEqPred, combinatoricsGraphDef_612, Matrix.mul_apply, Matrix.one_apply]
  · simp [matrixMatrixDef_284, IsMatrixAbsEqPred, combinatoricsGraphDef_612, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem combinatorics_graph_eq_zero_of_matrix_lem_8 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    coreArithmeticDef_404 g k = (if g k (e none) = 0 then 0 else 1) + coreArithmeticDef_404 (g.submatrix id fun i => e (some i)) k := by
  unfold coreArithmeticDef_404
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem MatrixLogCardStruct {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixMatrixDef_284 g) S) = ConvexMeasureNs826.matrixLinearDef_900 S →
      A.ConvexMeasureNs846 κ (IsAbsExistsPred156 (matrixMatrixDef_284 g) S) b (fun k => c k + coreArithmeticDef_404 g k) X y →
      ∃ X', X + A.logPrimeSumDef_10 (matrixMatrixDef_284 g) S ≤ X' ∧ A.ConvexMeasureNs846 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : matrixMatrixDef_284 g = matrixDef_274 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [matrixMatrixDef_284, matrixDef_274, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := matrix_linear_eq_zero_of_matrix_lem_98 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [coreArithmeticDef_404]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := matrix_linear_exists_lem_306 hι
    have h_step_hyp_6472 : IsAbsExistsPred156 (matrixMatrixDef_284 (g.submatrix id fun i => e (some i)))
        (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = IsAbsExistsPred156 (matrixMatrixDef_284 g) S := by
      rw [matrix_inj_eq_lem_38, combinatorics_graph_eq_of_matrix_lem_8]
    have h_val_hyp_138 := matrix_le_lem_96 (matrixMatrixDef_262 ℚ (matrixMatrixDef_284 (g.submatrix id fun i => e (some i))))
      (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have h_sum_hyp_116 := matrix_le_lem_96 (matrixMatrixDef_262 ℚ (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have h_step_hyp_18418 : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
      change ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 _ _) ≤ _ at h_val_hyp_138
      rw [h_step_hyp_6472, hlg] at h_val_hyp_138
      exact le_antisymm h_sum_hyp_116 h_val_hyp_138
    have h_step_hyp_57742 : A.ConvexMeasureNs846 κ (IsAbsExistsPred156 (matrixMatrixDef_284 (g.submatrix id fun i => e (some i)))
        (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + coreArithmeticDef_404 (g.submatrix id fun i => e (some i)) k) X y := by
      rw [h_step_hyp_6472]
      convert h using 1
      funext k
      rw [combinatorics_graph_eq_zero_of_matrix_lem_8 e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [h_step_hyp_6472, hlg, h_step_hyp_18418]) h_step_hyp_57742
    have h_diff_on_diff_eventually_hyp : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (combinatoricsGraphDef_612 e κ none) - Sum.elim a b (combinatoricsGraphDef_612 e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [combinatoricsGraphDef_612, abs_neg] using hab k (e none) hk
    have hsub : A.ConvexMeasureNs846 (Fin n ⊕ κ) (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (combinatoricsGraphDef_612 e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (combinatoricsGraphDef_612 e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [combinatoricsGraphDef_612]
      · funext j
        rcases j with i | k <;> simp [combinatoricsGraphDef_612]
    have hs := ConvexMeasureNs846.step (combinatoricsGraphDef_612 e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y h_diff_on_diff_eventually_hyp hsub
    refine ⟨A.logPrimeSumDef_10 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.logPrimeSumDef_10 (matrixMatrixDef_284 g) S
          = X + A.logPrimeSumDef_10 (matrixMatrixDef_284 (g.submatrix id fun i => e (some i)) *
              IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [combinatorics_graph_eq_of_matrix_lem_8]
        _ ≤ X + (A.logPrimeSumDef_10 (matrixMatrixDef_284 (g.submatrix id fun i => e (some i)))
              (IsAbsExistsPred156 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.logPrimeSumDef_10 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact matrix_linear_le_of_matrix_lem_74 _ _ _
        _ ≤ X₁ + A.logPrimeSumDef_10 (IsMatrixAbsEqPred (combinatoricsGraphDef_612 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [h_step_hyp_18418]
      simp [combinatoricsGraphDef_612]

open Classical in
def matrixDef_554 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (matrixDef_774 κ μ)

omit [Fintype κ] in
theorem combinatorics_graph_eq_lem_2222 (x : ι ⊕ μ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_554 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixDef_554, matrixMatrixDef_262, matrixDef_774, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_abs_lt_lem_64 [DecidableEq ι] [DecidableEq μ] : (matrixDef_554 ι κ μ).transpose * matrixDef_554 ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, matrixDef_554, matrixDef_774, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem matrix_eq_lem_428 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrixMatrixDef_284 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * matrixDef_554 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [matrixMatrixDef_284, matrixDef_554, matrixDef_774, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem combinatorics_graph_eq_lem_3034 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    IsAbsExistsPred156 (matrixDef_554 ι κ μ) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S') := by
  apply submodule_matrix_sum_eq_lem
  intro x
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, submodule_iff_lem_2, combinatorics_graph_eq_lem_2222]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem matrix_eq_lem_1444 [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, Fintype.sum_sum_type, Matrix.one_apply]

theorem matrix_eq_lem_1736 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    IsAbsExistsPred156 (Matrix.fromBlocks g 0 0 1) (matrix_linear_prop_lem_1388 S S') = matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S' := by
  apply submodule_matrix_sum_eq_lem
  intro x
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, matrix_eq_lem_1444]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem matrix_linear_ne_lem_76 {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    arithmeticAction A.M.W (matrixDef_274 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm k)]
  · simp [matrixDef_274]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [matrixDef_274, hk]
  · simp

theorem matrix_linear_eq_lem_9680 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ).symm (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T S')) = matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) S' := by
  apply submodule_matrix_sum_eq_lem
  intro x
  simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, matrix_linear_ne_lem_76]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem matrix_log_eq_of_sum_lem (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + coreArithmeticDef_404 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = matrixLogPrimeDef g := by
  simp [matrixLogPrimeDef, coreArithmeticDef_404, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem core_arithmetic_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.ConvexMeasureNs846 (κ ⊕ μ) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.logPrimeSumDef_10 g S ≤ X' ∧ y - matrixLogPrimeDef g ≤ y' ∧
      A.ConvexMeasureNs846 ((ι ⊕ κ) ⊕ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (matrixDef_554 ι κ μ).transpose * matrixDef_554 ι κ μ = 1 := matrix_abs_lt_lem_64
  have h_inj_hyp_188 : Function.Injective (matrixDef_554 ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (matrixDef_554 ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : IsAbsExistsPred156 (matrixMatrixDef_284 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S')) =
      IsAbsExistsPred156 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (matrix_linear_prop_lem_1388 S S') := by
    rw [← combinatorics_graph_eq_lem_3034, matrix_inj_eq_lem_38, matrix_eq_lem_428]
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixMatrixDef_284 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S'))) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S')) := by
    rw [hA, matrix_linear_eq_of_matrix_inj_lem_4 hinj, ← combinatorics_graph_eq_lem_3034, matrix_linear_eq_of_matrix_inj_lem_4 h_inj_hyp_188]
  have hfb : A.logPrimeSumDef_10 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (matrix_linear_prop_lem_1388 S S') = A.logPrimeSumDef_10 g S := by
    unfold MatrixLinearNs110.logPrimeSumDef_10
    congr 1
    funext ℓ
    rw [matrix_eq_lem_1186, witt_subspace_eq_zero_of_matrix_lem_4 ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have h_eq_hyp_2368 : A.logPrimeSumDef_10 g S ≤
      A.logPrimeSumDef_10 (matrixMatrixDef_284 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← matrix_eq_lem_428, ← combinatorics_graph_eq_lem_3034]
    exact (matrix_linear_le_of_matrix_lem_74 _ _ _).trans_eq (by rw [matrix_linear_eq_zero_of_matrix_lem_10 hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.count_2 (coreArithmeticDef_404 (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', h_step_hyp_57742⟩ := MatrixLogCardStruct (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, matrix_eq_lem_1736]; exact h₁)
  have hp := h_step_hyp_57742.combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ).symm
  rw [matrix_linear_eq_lem_9680] at hp
  refine ⟨X', y₁, (add_le_add le_rfl h_eq_hyp_2368).trans hX', ?_, ?_⟩
  · rw [← matrix_log_eq_of_sum_lem g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end MatrixLinearNs2830
end PlacedTensorLiouville
