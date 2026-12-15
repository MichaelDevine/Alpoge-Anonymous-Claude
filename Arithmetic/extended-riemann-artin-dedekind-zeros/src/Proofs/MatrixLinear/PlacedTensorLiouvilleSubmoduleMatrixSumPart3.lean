module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := CoreArithmeticNs170.Sub.ext h

omit [Fintype κ] in
theorem matrix_sum_iff_lem_12 (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : arithmeticAction A.M.W t x k = ∑ i, t k i • x i := rfl

theorem polynomial_rings_iff_lem_6 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (CoreArithmeticNs170.Sub.map t S).1 ↔ ∃ y ∈ S.1, arithmeticAction A.M.W t y = x := Iff.rfl

theorem matrix_linear_iff_of_matrix_lem (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t S).1 ↔ arithmeticAction A.M.W t x ∈ S.1 := Iff.rfl

theorem matrix_linear_iff_lem_132 (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (matrix_linear_prop_lem_1388 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem matrix_linear_iff_lem_6 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6

theorem submodule_iff_lem_2 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem matrix_linear_iff_lem_16 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (matrixDef_274 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm k)]
  · simp [matrixDef_274]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [matrixDef_274, this]
  · simp

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → A.M.W) : arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]
  | inr k =>
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single k]
    · simp [matrixMatrixDef_262, matrixDef_774]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [matrixMatrixDef_262, matrixDef_774, this]
    · simp

theorem matrix_linear_iff_lem_1054 (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction A.M.W (matrixDef_274 ℚ e) y = x) ↔ _
  simp only [matrix_linear_ne_lem_76]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem abs_iff_lem_30 (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) y = x) ↔ _
  simp only [matrix_linear_eq_lem_9434]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem matrix_linear_iff_lem_1040 (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x ∈ S.1 ↔ _
  rw [abs_lt_lem_460]

open Classical in
theorem matrix_linear_eq_lem_8938 (j : ι) (x : ι → A.M.W) :
    arithmeticAction A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem matrix_linear_eq_lem_4232 (U : ι → A.M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = combinatoricsGraphDef_24 (Equiv.uniqueProd ι Unit) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U) := by
  refine le_antisymm (CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_) ?_
  · rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_6]
    intro j
    have hle : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U ≤ _ := iInf_le _ j
    have hj := CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hle hx
    change arithmeticAction A.M.W _ x ∈ (U j).1 at hj
    rw [matrix_linear_eq_lem_8938] at hj
    simpa using hj
  · unfold ConvexMeasureNs2026.sum_eq_of_has_deriv_lem
    refine le_iInf fun j => CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
    change arithmeticAction A.M.W _ x ∈ (U j).1
    rw [matrix_linear_eq_lem_8938]
    rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_6] at hx
    simpa using hx j

theorem matrix_linear_iff_lem_502 (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [matrix_linear_eq_lem_4232, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_6]
  simp

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
