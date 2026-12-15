import Proofs.CoreArithmetic.CoreArithmeticNs808PrimeEventuallyPred4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm CoreArithmeticNs3666

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def coreArithmeticDef_2218 (n : ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : G.MatrixLinearNs1586 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem core_arithmetic_prop_lem_1194 (n : ℕ) :
    G.wt dep (n := n) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (∅ : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep))) 0 = 0 := by
  funext q
  simp [G.wt, polynomial_rings_prop_of_mvpoly_poly_lem_412]

private theorem core_arithmetic_prop_lem_536 (n : ℕ) {β : WittSubspaceNs1048.ConvexMeasureNs106 dep} {T : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T)) 0 = coreArithmeticDef_2218 n β + G.wt dep (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, polynomial_rings_prop_of_mvpoly_poly_lem_412, coreArithmeticDef_2218, hβ, G.WittSubspaceNs122.coreArithmeticDef_96]
  · cases b <;> simp [G.wt, polynomial_rings_prop_of_mvpoly_poly_lem_412, coreArithmeticDef_2218, hγ, G.WittSubspaceNs122.coreArithmeticDef_96]

private theorem matrix_eq_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (y : ι → WittSubspaceNs46 p) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    (Matrix.of (G.matrix_linear_exists_lem dep y fun α : G.MatrixLinearNs1586 dep => Pi.single α (1 : WittSubspaceNs46 p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixDef_474 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.matrix_linear_exists_lem, matrixDef_474, G.WittSubspaceNs122.core_arithmetic_mem_lem_6]
  · cases b <;> simp [G.matrix_linear_exists_lem, matrixDef_474, G.WittSubspaceNs122.core_arithmetic_mem_lem_6, hγ]

private theorem core_arithmetic_eq_lem_13578 (n : ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => coreArithmeticDef_2218 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [coreArithmeticDef_2218, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem matrix_eq_lem_1530 : IsMatrixPrimeZmodEqZeroPred := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj IsAbsExistsPred204 hE hw
  have cone : ∀ T, zmodDef_118 ξ E y T =
      ξ E (Matrix.of (G.matrix_linear_exists_lem dep y fun α : G.MatrixLinearNs1586 dep => Pi.single α (1 : WittSubspaceNs46 p))) (G.wt dep (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, core_arithmetic_prop_lem_1194]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.MatrixLinearNs1586 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [IsAbsExistsPred204.smul E _ 0 0 hE hw, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
  · rw [cone, cone, core_arithmetic_prop_lem_536 n hβ, IsAbsExistsPred204.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.MatrixLinearNs1586 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [IsAbsExistsPred204.sub E _ i _ hE hw]
    · rw [← matrix_eq_of_prime_lem_22 y β, ← core_arithmetic_eq_lem_13578 n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [coreArithmeticDef_2218]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
