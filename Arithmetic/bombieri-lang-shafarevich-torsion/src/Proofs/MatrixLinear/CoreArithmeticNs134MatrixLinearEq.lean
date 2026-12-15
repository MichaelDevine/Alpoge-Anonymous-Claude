import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace MatrixLinearNs1704

theorem matrix_linear_eq_zero_of_matrix_det_lem_24 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrixMatrixDef_2 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold matrixMatrixDef_2 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem IsTensorLiouvilleLtPred {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16}
    (hs : ∀ v, s ≠ N v) : C.E.MatrixLinearNs2764 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, C.E.cast v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem log_sum_le_lem_160 (step : CoreArithmeticNs2226.CoreArithmeticNs2224) (zero : CoreArithmeticNs2226.IsCoreArithmeticEqZeroPred8) {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k)
    (s : A.CoreArithmeticNs16) (hp : E.MatrixLinearNs2764 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.deg_ne_lem ((E.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (CoreArithmeticNs2226.coreArithmeticDef_2670 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_le_lem_1452 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end MatrixLinearNs1704

open MatrixLinearNs1704 in
theorem matrix_linear_prop_lem_192 : CoreArithmeticNs2226.CoreArithmeticNs606 → CoreArithmeticNs2226.ConvexMeasureNs1180 → CoreArithmeticNs2226.IsCoreArithmeticEqZeroPred8 → CoreArithmeticNs2226.CoreArithmeticNs2224 →
    CoreArithmeticNs2226.CombinatoricsGraphNs706 → CoreArithmeticNs2226.IsLogPrimeSumLePred6 → MatrixLinearNs1704 := by
  intro fiber sum zero step taylor artinGaloisDef_1432 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := IsTensorLiouvilleLtPred C hs
  have hR : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  have hx : (C.E.PolynomialRingsNs1248 : ℝ) = k * R := by exact_mod_cast hR
  rw [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.convex_measure_eq_zero_lem_348 (C.convexMeasureDef_462 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.PolynomialRingsNs1248 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logDef_84, hk]
    simpa using hD
  · have matrix_linear_exists_of_deriv_nat_deg_lem := log_sum_le_lem_160 step zero C.E s hp (2 * C.E.PolynomialRingsNs1248)
    have hw : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (C.E.polynomialRingsDef_1168 (2 * C.E.PolynomialRingsNs1248)) :=
      (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) (2 * C.E.PolynomialRingsNs1248) (2 * C.E.PolynomialRingsNs1248)).2
    have sumDef_528 := taylor A s (2 * C.E.PolynomialRingsNs1248) (C.E.polynomialRingsDef_1168 (2 * C.E.PolynomialRingsNs1248)) hw
    have artinGaloisDef_1108 := artinGaloisDef_1432 A C.E (2 * C.E.PolynomialRingsNs1248) ∅ h1 (by omega)
    simp only [C.convexMeasureDef_462, C.convex_measure_eq_lem_4866, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at artinGaloisDef_1108
    unfold CoreArithmeticNs2226.coreArithmeticDef_2670 at matrix_linear_exists_of_deriv_nat_deg_lem
    push_cast at matrix_linear_exists_of_deriv_nat_deg_lem sumDef_528 artinGaloisDef_1108
    rw [hx] at matrix_linear_exists_of_deriv_nat_deg_lem sumDef_528 artinGaloisDef_1108
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra coeff_ne_zero_of_val_lem
      rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
      simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (matrix_linear_eq_zero_of_matrix_det_lem_24 (C.E.one v)).trans (C.convex_measure_eq_lem_4866 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
    have diff_on_diff_exists_lem_8 := log_le_lem_1452 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logDef_84
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
