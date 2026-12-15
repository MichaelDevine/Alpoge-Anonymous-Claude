import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

variable {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k)

private theorem prime_eq_lem_166 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (CoreArithmeticFieldNs48.lam E.z E.R) := by
  rw [CoreArithmeticFieldNs48.lam, sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf]
  exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem abs_le_lem_1558 (v : Fin k) (i j : Fin 2) : |E.submoduleZmodDef_2 v i j| ≤ E.H := by
  have le : (E.submoduleZmodDef_2 v i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    simpa [h] using abs_le_lem_1558 E v i j
  simpa [zero] using E.one v

private theorem abs_le_lem_1972 (e : ℕ) : matrixMatrixDef_2 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.submoduleZmodDef_2 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_le_lem_1558 E v _ _
  have int : |CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [CoreArithmeticFieldNs48.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using CoreArithmeticFieldNs48.abs_le_of_matrix_lem_42 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem core_arithmetic_eq_lem_22048 (comap : CoreArithmeticNs1182) (lam : ConvexMeasureNs132) : IsLogPrimeSumLePred6 := by
  intro A k E e s hR he
  have hH := convex_measure_eq_zero_lem_708 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) (CoreArithmeticFieldNs48.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (prime_eq_lem_166 E) hN (abs_le_lem_1972 E e)
  rw [lam A E, ← CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one e, Fintype.card_fin, CoreArithmeticFieldNs48.matrix_card_sum_eq_lem,
    ← ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at law
  have IsAbsExistsPred156 := A.dg.nonpos _ (CoreArithmeticNs170.ConvexMeasureNs104.map (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)))
    (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top _) (prime_eq_lem_166 E)))
  have artin_galois_eq_lem_4962 := CoreArithmeticFieldNs48.log_abs_le_lem_158 (e := e) (R := E.PolynomialRingsNs1248) (H := E.H) (m := E.PolynomialRingsNs1248) (by omega) le_rfl hR hH
  rw [CoreArithmeticFieldNs48.matrix_linear_le_lem_536, Real.log_pow] at artin_galois_eq_lem_4962
  push_cast at law artin_galois_eq_lem_4962
  rw [Real.log_pow] at law
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
