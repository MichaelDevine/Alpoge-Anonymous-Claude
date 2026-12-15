import Proofs.WittSubspace.WittSubspaceNs334Matrix622

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace WittSubspaceNs1104

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_eq_lem_2924 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matrixMatrixDef_262 F (matrixDef_770 p e) = matrixDef_770 ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [matrixDef_770, matrixMatrixDef_262]

theorem witt_subspace_eq_lem_3336 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matrixMatrixDef_262 F (matrixDef_328 α β e) = matrixDef_328 (α : F) (β : F) e := by
  ext i j
  simp [matrixDef_328, matrixMatrixDef_262]

theorem witt_subspace_eq_lem_1382 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ} (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.polynomialRingsDef_1168 (j + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.polynomialRingsDef_1168 j).map (matrixMatrixDef_262 A.F (matrixDef_328 p.2 (-p.1) j)) := by
  have off : E.MatrixLinearNs2764 (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have core_arithmetic_eq_lem_15176 := hp.2 v
      simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h core_arithmetic_eq_lem_15176
      exact core_arithmetic_eq_lem_15176 (by linear_combination -h)
  rw [witt_subspace_eq_lem_2924, matrix_linear_prop_lem_1500 hp.1, witt_subspace_eq_lem_3336, Int.cast_neg, ← E.det_eq_lem_368 off j,
    CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]

theorem witt_subspace_eq_lem_2818 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ} (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 A.F (matrixDef_770 p (j + 1))) =
      (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - j⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - j = (((E.PolynomialRingsNs1248 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 hp, hidx, witt_subspace_eq_lem_2924]

theorem log_sum_le_of_matrix_prime_lem_2 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ t S).toReal ≤ A.B.tau_2 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end WittSubspaceNs1104

open WittSubspaceNs1104 in
theorem witt_subspace_eq_lem_1364 : ∀ (_ : IsCoprimeLePred) (_ : WittSubspaceNs240), WittSubspaceNs1104 := by
  intro hDiv h_step_hyp_61142 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.polynomialRingsDef_1168 j) hc (witt_subspace_eq_lem_1248 A E j)
  have tau := log_sum_le_of_matrix_prime_lem_2 A (matrixDef_770 p (j + 1)) (witt_subspace_eq_lem_1248 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_step_hyp_61142 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [witt_subspace_eq_lem_2818 A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (matrixDef_622 E v p) * Real.log ℓ) *
      ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (matrixDef_622 E v p) *
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold combinatorics_graph_le_lem_16 ConvexMeasureReductionNs.deg_ne_lem
  rw [witt_subspace_eq_lem_1382 A E hp, witt_subspace_eq_lem_2818 A E hp]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
