module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs806Shift
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs2026 MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k)

abbrev mvpoly_poly_tot_deg_iff_lem_24 (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := matrixDef_328 1 0 e

theorem core_arithmetic_eq_lem_23492 (e : ℕ) : matrixMatrixDef_262 ℚ (mvpoly_poly_tot_deg_iff_lem_24 e) = matrixDef_328 1 0 e := by
  ext i j
  simp [matrixDef_328]

theorem matrix_eq_lem_2160 (e : ℕ) : matrixDef_76 ℤ (Fin.succ : Fin e → Fin (e + 1)) * mvpoly_poly_tot_deg_iff_lem_24 e = 1 := by
  rw [core_arithmetic_eq_of_matrix_lem_92]
  ext i j
  simp [matrixDef_328, Matrix.one_apply, Fin.ext_iff]

theorem combinatorics_graph_eq_lem_6006 (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    card_eq_lem_12 (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) = IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) (E.polynomialRingsDef_1168 e) := by
  have off : E.MatrixLinearNs2764 (0, -1) := ⟨by simp, fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using h₀.2 v⟩
  rw [card_eq_lem_12, IsAbsExistsPred156, witt_subspace_eq_lem_1486, core_arithmetic_eq_lem_23492, matrix_linear_prop_lem_1500 (by simp), ← E.det_eq_lem_368 off e, matrix_linear_eq_lem_28, inf_comm]
  simp

theorem combinatorics_graph_le_lem_504 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) :
    d.deg (IsAbsExistsPred156 (mvpoly_poly_tot_deg_iff_lem_24 e) S) ≤ d.deg S + 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  have div := d.combinatorics_graph_le_lem_12 hS (p := (0, 1)) isCoprime_one_right
  have split := d.convex_measure_eq_of_matrix_lem_136 (ConvexMeasureNs.triv A) (matrix_eq_lem_2160 e) hS
  rw [d.convex_measure_eq_lem_5944, d.convex_measure_eq_lem_5944, ← d.matrix_linear_eq_of_matrix_lem_1194 hS, core_arithmetic_eq_lem_23492] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem combinatorics_graph_le_lem_574 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) : d.convex_measure_eq_lem_7024 S (ev 0 e) ≤ 2 * coreArithmeticDef_2634 (e + 1) := by
  have norm : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [witt_subspace_eq_lem_2214, h]
    · simp [witt_subspace_eq_lem_2214, h.ne']
  simpa [d.matrix_linear_eq_of_matrix_lem_1194 hS] using d.matrix_linear_le_of_matrix_lem_64 hS one_pos norm

theorem combinatorics_graph_le_lem_2268 (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) : A.tau_2 (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) ≤
    d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1)) + 4 * coreArithmeticDef_2634 (2 * e + 2) := by
  have word := witt_subspace_le_lem_1076 E.toData2 E.fin
  have h₁ := combinatorics_graph_le_lem_574 d (word (e + 1))
  have h₂ := combinatorics_graph_le_lem_504 d (word e)
  have h₃ := d.nonpos _ (matrix_eq_lem_2464 (matrixMatrixDef_262 ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : coreArithmeticDef_2634 (e + 1 + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  have h₅ : coreArithmeticDef_2634 (2 * e + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, combinatorics_graph_eq_lem_6006 E h₀] at h₁
  linarith

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    have : (E.submoduleZmodDef_2 v i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem log_abs_le_lem_158 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * coreArithmeticDef_2634 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_lt_hyp_1960
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [coreArithmeticDef_2634]
  push_cast at this ⊢
  linarith

def IsPrimeSumPrimeLePred (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 ℓ (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))

theorem log_prime_sum_le_lem_16 (ℓ : Nat.Primes) : 0 ≤ IsPrimeSumPrimeLePred E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem log_sum_le_of_prime_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ -d.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + 2 * E.PolynomialRingsNs1248 * (4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248)) := by
  have word := witt_subspace_le_lem_1076 E.toData2 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ ℓ ∈ s, A.matrixMatrixPrimeDef_2 ℓ (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) * Real.log ℓ ≤
      d.deg (E.polynomialRingsDef_1168 e) - d.deg (E.polynomialRingsDef_1168 (e + 1)) + 4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := fun e he => by
    have part := (log_prime_eq_of_matrix_lem (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have matrix_linear_le_lem_536 : coreArithmeticDef_2634 (2 * e + 2) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := mono_abs_le_lem_30 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((combinatorics_graph_le_lem_2268 d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.polynomialRingsDef_1168 e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [IsPrimeSumPrimeLePred, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem log_sum_le_of_prime_lem_48 {C₀ C : ℝ} (hC₀ : d.IsLogPrimeSumExistsPred4 C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.MatrixLinearNs2764 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · simpa [IsPrimeSumPrimeLePred, hR] using Finset.sum_nonneg fun v _ => d.convex_measure_eq_zero_lem_348 (E.fin v)
  have artinGaloisDef_1432 := (hC₀ E (2 * E.PolynomialRingsNs1248) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.PolynomialRingsNs1248)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.PolynomialRingsNs1248 : ℝ)) log)
  rw [Finset.sum_neg_distrib] at artinGaloisDef_1432
  linarith [log_sum_le_of_prime_lem d E h₀ s, log_abs_le_lem_158 hR (convex_measure_eq_zero_lem_708 E hR)]

end PlacedTensorLiouville.WittSubspaceNs806
