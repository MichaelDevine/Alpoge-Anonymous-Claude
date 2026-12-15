import Proofs.CoreArithmetic.WittSubspaceNs334

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs1698

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem matrix_linear_eq_zero_of_coprime_lem_2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem core_arithmetic_le_lem_5886 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (matrixDef_770 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [matrixDef_770, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem witt_subspace_eq_lem_2818 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ} (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) =
      (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - j = (((E.PolynomialRingsNs1248 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 hp, hidx]
  exact congrArg (fun t => (E.polynomialRingsDef_1168 (j + 1)).map t) (matrix_linear_eq_lem_11462 (Int.castRingHom A.F) p (j + 1))

end CoreArithmeticNs1698

open CoreArithmeticNs1698 in
theorem core_arithmetic_eq_lem_13858 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoprimeLePred4 := by
  intro h_step_hyp_54660 A k E p j hcop hp hj
  have pos := matrix_linear_eq_zero_of_coprime_lem_2 hcop
  have K := h_step_hyp_54660 A (matrixDef_770 p (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (witt_subspace_eq_lem_1248 A E (j + 1)) (pow_ne_zero j (by omega)) (core_arithmetic_le_lem_5886 p j)
  rw [witt_subspace_eq_lem_2818 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : coreArithmeticDef_2634 (j + 1 + 1) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1) := mono_abs_le_lem_30 (by omega)
  have h₀ := combinatorics_graph_le_lem_294 (4 * E.PolynomialRingsNs1248 + 1)
  have hK : combinatorics_graph_le_lem_16 A (E.polynomialRingsDef_1168 (j + 1)) (matrixDef_770 p (j + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) * (j * ht p) + 2 * coreArithmeticDef_2634 (j + 1 + 1) := by
    unfold combinatorics_graph_le_lem_16
    rw [ht, witt_subspace_eq_lem_2818 A E hp j]
    exact K
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
