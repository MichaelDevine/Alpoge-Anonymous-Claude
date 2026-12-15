module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.WittSubspace.WittSubspaceNs806ShiftPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs2026 MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev mvpoly_poly_tot_deg_iff_lem_24 (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := matrixDef_328 1 0 e

theorem core_arithmetic_eq_lem_23492 (e : ℕ) : matrixMatrixDef_262 ℚ (mvpoly_poly_tot_deg_iff_lem_24 e) = matrixDef_328 1 0 e := by
  ext
  simp [matrixMatrixDef_262, mvpoly_poly_tot_deg_iff_lem_24, matrixDef_328, apply_ite]

theorem matrix_eq_lem_2160 (e : ℕ) : matrixDef_76 ℤ (Fin.succ : Fin e → Fin (e + 1)) * mvpoly_poly_tot_deg_iff_lem_24 e = 1 := by
  ext
  simp [core_arithmetic_eq_of_matrix_lem_92, mvpoly_poly_tot_deg_iff_lem_24, matrixDef_328, Matrix.one_apply, Fin.ext_iff]

theorem combinatorics_graph_eq_lem_6006 (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    card_eq_lem_12 (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) = IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) (E.polynomialRingsDef_1168 e) := by
  have hoff : E.MatrixLinearNs2764 (0, -1) := ⟨by simp, fun v => by simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using h₀.2 v⟩
  have hbot := ConvexMeasureNs2026.matrix_linear_prop_lem_1500 (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [card_eq_lem_12, IsAbsExistsPred156, witt_subspace_eq_lem_1486, Int.cast_zero, hbot, core_arithmetic_eq_lem_23492]
  rw [← ConvexMeasureNs2026.Data2.det_eq_lem_368 (D := E.toData2) hoff e, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]

theorem combinatorics_graph_le_lem_504 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) :
    d.deg (IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) S) ≤ d.deg S + 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := matrixDef_76 ℤ Fin.succ
  have hT : A.ConvexMeasureNs104 (IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) S) := matrix_eq_lem_2464 _ hS
  have h_step_hyp_16948 : IsAbsExistsPred156 p (IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) S) = S := by
    rw [IsAbsExistsPred156, IsAbsExistsPred156, CoreArithmeticNs170.Sub.matrix_eq_lem_46, convex_measure_eq_of_matrix_lem_78 ℚ (matrix_eq_lem_2160 e), CoreArithmeticNs170.Sub.matrix_eq_lem]
  have hnorm : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ p) 1 := fun i j => by
    simp [matrixMatrixDef_262, p, matrixDef_76]
    split_ifs <;> simp
  have core_arithmetic_eq_lem_15176 := d.matrix_linear_le_of_matrix_lem_64 hT one_pos hnorm
  rw [d.matrix_linear_eq_of_matrix_lem_1194 hT] at core_arithmetic_eq_lem_15176
  simp [ConvexMeasureNs62.convex_measure_eq_lem_7024, h_step_hyp_16948, show e + 1 + e = 2 * e + 1 by ring] at core_arithmetic_eq_lem_15176
  have h_eq_hyp_2368 : 0 ≤ A.tau_2 p (IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) S) := by simp [matrix_log_prime_ne_lem (d.summable _ _ hT)]
  linarith [d.nonpos _ (convex_measure_eq_of_matrix_lem_150 p hT)]

theorem combinatorics_graph_le_lem_574 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) : d.convex_measure_eq_lem_7024 S (ev 0 e) ≤ 2 * coreArithmeticDef_2634 (e + 1) := by
  have hnorm : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (ev 0 e)) 1 := fun k i => by
    simp [matrixMatrixDef_262, witt_subspace_eq_lem_2214, abs_pow, pow_le_one₀]
  simpa [d.matrix_linear_eq_of_matrix_lem_1194 hS] using d.matrix_linear_le_of_matrix_lem_64 hS one_pos hnorm

theorem combinatorics_graph_le_lem_2268 (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) : A.tau_2 (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) ≤
    d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1)) + 4 * coreArithmeticDef_2634 (2 * e + 2) := by
  have hW := witt_subspace_le_lem_1076 E.toData2 E.fin
  have det_exists_lem_30 := combinatorics_graph_eq_lem_6006 E h₀ e ▸ combinatorics_graph_le_lem_504 d (hW e)
  have core_arithmetic_eq_lem_15176 := combinatorics_graph_le_lem_574 d (hW (e + 1))
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024 at core_arithmetic_eq_lem_15176
  linarith [d.nonpos _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (ev 0 (e + 1))) (hW (e + 1))),
    mono_abs_le_lem_30 (show e + 1 + 1 ≤ 2 * e + 2 by omega), mono_abs_le_lem_30 (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem log_abs_le_lem_158 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * coreArithmeticDef_2634 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h_step_hyp_36490 : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le h_le_hyp_1782 hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) h_le_hyp_1782,
      mul_le_mul h h zero_le_one (by positivity)]
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) h_step_hyp_36490
  simp only [coreArithmeticDef_2634, Real.log_pow] at diff_on_diff_exists_lem_8 ⊢
  push_cast at diff_on_diff_exists_lem_8 ⊢
  nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def IsPrimeSumPrimeLePred (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 ℓ (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))

theorem log_prime_sum_le_lem_16 (ℓ : Nat.Primes) : 0 ≤ IsPrimeSumPrimeLePred E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [matrix_ne_lem_22]

theorem log_sum_le_of_prime_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ -d.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + 2 * E.PolynomialRingsNs1248 * (4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248)) := by
  have hW := witt_subspace_le_lem_1076 E.toData2 E.fin
  simp only [IsPrimeSumPrimeLePred, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1)) + 4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248)) fun e he => ?_).trans ?_
  · have h := combinatorics_graph_le_lem_2268 d E h₀ e
    unfold MatrixLinearNs110.tau_2 at h
    linarith [(log_prime_eq_of_matrix_lem (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [matrix_ne_lem_22]),
      mono_abs_le_lem_30 (show 2 * e + 2 ≤ 4 * E.PolynomialRingsNs1248 by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.polynomialRingsDef_1168 e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem log_sum_le_of_prime_lem_48 {C₀ C : ℝ} (hC₀ : d.IsLogPrimeSumExistsPred4 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.MatrixLinearNs2764 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · simp [IsPrimeSumPrimeLePred, hR, Finset.sum_nonneg fun v _ => d.convex_measure_eq_zero_lem_348 (E.fin v)]
  have hH := convex_measure_eq_zero_lem_708 E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_nonneg (by norm_cast; nlinarith)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (hC₀ E (2 * E.PolynomialRingsNs1248) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at polynomial_rings_le_of_mvpoly_poly_lem_152
  nlinarith [log_sum_le_of_prime_lem d E h₀ s, log_abs_le_lem_158 hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.PolynomialRingsNs1248 : ℝ)) hL)]

end PlacedTensorLiouville.WittSubspaceNs806
