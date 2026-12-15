module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1126
public import Proofs.WittSubspace.PlacedTensorLiouvilleWittSubspaceLePart3
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCoreArithmeticMatrixPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open CoreArithmeticNs3666 MatrixLinearNs110 Matrix CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110}

def convexMeasureDef_14 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem matrix_det_ne_zero_lem_48 (v : Fin 3) : (convexMeasureDef_14 v).det = 1 := by
  fin_cases v <;> simp [convexMeasureDef_14, Matrix.det_fin_two]
theorem det_ne_zero_lem_94 (v : Fin 3) : (matrixMatrixDef_262 ℚ (convexMeasureDef_14 v)).det ≠ 0 := by
  rw [matrixMatrixDef_262, ← Int.cast_det, matrix_det_ne_zero_lem_48]
  simp
theorem core_arithmetic_le_lem_4362 (v : Fin 3) : matrixMatrixDef_2 (convexMeasureDef_14 v) ≤ 1 := by
  fin_cases v <;> decide
namespace WittSubspaceNs66
variable {a b c : ℕ} {E : ConvexMeasureNs2026.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : ConvexMeasureNs A} (h : WittSubspaceNs66 a b c E R₀ R₁ ν)
include h

theorem core_arithmetic_ne_lem_206 (v : Fin 3) : matrixMatrixDef_262 ℚ (convexMeasureDef_14 v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.polynomial_rings_eq_lem_4394 v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [convexMeasureDef_14]
theorem IsMatrixLePred24 : Pairwise fun v w : Fin 3 => matrixMatrixDef_262 ℚ (convexMeasureDef_14 v) 0 0 * matrixMatrixDef_262 ℚ (convexMeasureDef_14 w) 0 1 ≠
    matrixMatrixDef_262 ℚ (convexMeasureDef_14 v) 0 1 * matrixMatrixDef_262 ℚ (convexMeasureDef_14 w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [convexMeasureDef_14] at hvw ⊢
def primeCardDef : WittSubspaceNs624 A 3 :=
  ⟨⟨fun v => matrixMatrixDef_262 ℚ (convexMeasureDef_14 v), det_ne_zero_lem_94, h.IsMatrixLePred24, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    convexMeasureDef_14, fun _ => rfl, matrix_det_ne_zero_lem_48, fun _ => h.fin _, 1, core_arithmetic_le_lem_4362⟩

theorem core_arithmetic_le_lem_5328 : h.primeCardDef.PolynomialRingsNs1248 = 3 * R₀ := by
  simp [primeCardDef, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
theorem matrix_linear_exists_lem_886 (e : ℕ) (v : Fin 3) :
    h.primeCardDef.polynomialRingsDef_1168 e ≤ coreArithmeticDef_22 (matrixMatrixDef_262 ℚ (convexMeasureDef_14 v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem core_arithmetic_eq_lem_18446 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.polynomialRingsDef_1168 e =
      h.primeCardDef.polynomialRingsDef_1168 e ⊓ (ConvexMeasureNs2026.matrixDef_52 (E.z 3) R₁).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [matrix_linear_eq_lem_2078 E h.primeCardDef.toData2 h.core_arithmetic_ne_lem_206 (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [primeCardDef, h.range]) e, matrix_linear_le_lem_2068 he, hR,
    matrix_linear_eq_of_det_lem_20 (Nat.cast_ne_zero.2 h.coprime_ne_zero_lem_8) (E.det _) (congrFun h.polynomial_rings_eq_lem_4394 (Fin.last 3))
      (hR ▸ h.core_arithmetic_eq_lem_18882) he]
  rfl
theorem polynomial_rings_le_lem_14 : 2 * R₁ ≤ 2 * E.PolynomialRingsNs1248 := by
  rw [h.PolynomialRingsNs1248]
  omega
theorem combinatorics_graph_eq_lem_462 :
    IsAbsExistsPred156 (fromCols (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℤ) c (2 * R₁) (2 * E.PolynomialRingsNs1248))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (matrix_linear_prop_lem_1388 (h.primeCardDef.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) (ConvexMeasureNs2026.matrixDef_52 (E.z 3) R₁)) = ⊤ := by
  refine matrix_eq_of_card_lem_2 _ ?_
  rw [← h.core_arithmetic_eq_lem_18446 h.polynomial_rings_le_lem_14, sum_eq_lem_800 _ le_rfl, sum_eq_lem_800 _ (by rw [h.core_arithmetic_le_lem_5328, h.PolynomialRingsNs1248]; omega),
    matrix_linear_eq_lem_3582 h.core_arithmetic_eq_lem_18882, h.core_arithmetic_le_lem_5328]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, primeCardDef, h.range, h.PolynomialRingsNs1248, A.mass]
  ring
variable (d : ConvexMeasureNs62 A)

include d in
theorem log_sum_le_lem_184 :
    A.wittSubspaceDef_534 a (E.z 3) (E.z 0) + A.wittSubspaceDef_534 b (E.z 3) (E.z 1) + A.wittSubspaceDef_534 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem) - core_arithmetic_iff_lem_726 (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem) - core_arithmetic_iff_lem_726 (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem) - core_arithmetic_iff_lem_726 (E.z 3) R₁)) ≤
    ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred a ∪ IsDisjointAbsPrimeEventuallyPred b ∪ IsDisjointAbsPrimeEventuallyPred c, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ
      (fromCols (deriv_sum_eq_of_mvpoly_poly_lem_4 (a : ℤ) c (2 * R₁) (2 * E.PolynomialRingsNs1248)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (matrix_linear_prop_lem_1388 (h.primeCardDef.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) (ConvexMeasureNs2026.matrixDef_52 (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : convexMeasureDef_14 v 0 0 * a + convexMeasureDef_14 v 0 1 * c = (u : ℤ)) := by
    have := matrix_log_le_of_det_lem d (witt_subspace_le_lem_1076 _ h.primeCardDef.fin _) (h.fin _) (h.fin 3) h.core_arithmetic_eq_lem_18882 (matrix_det_ne_zero_lem_48 v)
      (h.matrix_linear_exists_lem_886 _ v) h.combinatorics_graph_eq_lem_462 hu fun j i => by rw [← core_arithmetic_eq_lem_15176]; exact matrix_linear_dvd_lem_18 h.polynomial_rings_le_lem_14 _ _ j i
    rwa [sum_eq_lem_1642 h.core_arithmetic_eq_lem_18882 (R₀ - (E.z v.castSucc).integrable_integral_eq_of_tendsto_lem) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).integrable_integral_eq_of_tendsto_lem) fun j => by ring, one_mul] at this
  have ha := key 0 a h.artin_galois_ne_zero_lem_818 (by simp [convexMeasureDef_14])
  have hb := key 1 b h.matrix_linear_ne_zero_lem_834 (by simp [convexMeasureDef_14]; have := h.add; omega)
  have hc := key 2 c h.coprime_ne_zero_lem_8 (by simp [convexMeasureDef_14])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint_abs_eventually_lem h.artin_galois_ne_zero_lem_818 h.coprime_ne_zero_lem_8 h.coprime_eq_lem_54,
    disjoint_abs_eventually_lem h.matrix_linear_ne_zero_lem_834 h.coprime_ne_zero_lem_8 h.coprime_eq_lem_32⟩),
    Finset.sum_union (disjoint_abs_eventually_lem h.artin_galois_ne_zero_lem_818 h.matrix_linear_ne_zero_lem_834 h.core_arithmetic_eq_of_prime_lem_4)]
  linarith
theorem IsPolynomialRingsLePred {m : ℝ} (h_step_hyp_31662 : d.matrixDef_868 (matrixDef_310 (E.z 0) R₀) (matrixDef_836 (c / a) R₀) ≤
      (E.z 0).integrable_integral_eq_of_tendsto_lem * Real.log (c / a) + m) :
    d.logSumDef_18 ν (h.primeCardDef.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) - d.logSumDef_14 ν (E.z 3) + A.wittSubspaceDef_534 a (E.z 3) (E.z 0) +
        A.wittSubspaceDef_534 b (E.z 3) (E.z 1) + A.wittSubspaceDef_534 c (E.z 3) (E.z 2) + d.logAbsSumDef_2 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) * (R₁ - (E.z 3).integrable_integral_eq_of_tendsto_lem) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.PolynomialRingsNs1248 + R₀)) + coreArithmeticDef_2634 (2 * E.PolynomialRingsNs1248 + 2 * R₁) +
          2 * R₁ * (m + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) +
          3 * coreArithmeticDef_2634 ((2 * R₀ + 2) * (2 * R₁) + (2 * E.PolynomialRingsNs1248 + 2 * R₁))) ≤
      d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := by
  have hΓ := witt_subspace_le_lem_1076 _ h.primeCardDef.fin (2 * E.PolynomialRingsNs1248)
  have hS : A.ConvexMeasureNs104 (ConvexMeasureNs2026.matrixDef_52 (E.z 3) R₁) := matrix_linear_prop_lem_1896 fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.disjoint_eq_lem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.artin_galois_ne_zero_lem_818,
      h.disjoint_eq_lem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.matrix_linear_ne_zero_lem_834⟩,
      h.disjoint_eq_lem (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.coprime_ne_zero_lem_8⟩
  have matrix_linear_mem_lem_1976 := h.matrix_linear_exists_lem_886 (2 * E.PolynomialRingsNs1248) 0
  rw [show matrixMatrixDef_262 ℚ (convexMeasureDef_14 0) = 1 by simp [convexMeasureDef_14], det_ne_zero_lem_146] at matrix_linear_mem_lem_1976
  have top := h.combinatorics_graph_eq_lem_462
  rw [IsAbsExistsPred156, matrix_eq_lem_1126, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, matrix_linear_le_lem_2068 h.polynomial_rings_le_lem_14] at top
  obtain ⟨q, hq, core_arithmetic_eq_lem_15176⟩ := combinatorics_graph_lt_of_log_lem d h.a_pos (by have := h.add; omega) h.polynomial_rings_le_lem_14 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) matrix_linear_mem_lem_1976 top h_step_hyp_31662
  have h_eq_hyp_6472 := matrix_log_le_of_prime_lem d _ ν hΓ hS h.combinatorics_graph_eq_lem_462 _ hs hq
  rw [← h.core_arithmetic_eq_lem_18446 h.polynomial_rings_le_lem_14, matrix_linear_le_lem_2068 h.polynomial_rings_le_lem_14] at h_eq_hyp_6472
  have h_step_hyp_59662 : d.logSumDef_18 ν (ConvexMeasureNs2026.matrixDef_52 (E.z 3) R₁) = -d.logSumDef_14 ν (E.z 3) := by
    rw [ConvexMeasureNs2026.matrixDef_52, d.sum_eq_lem_2464 ν fun j => (h.fin 3).2 _, d.sum_mem_lem_882 ν (h.fin 3) h.core_arithmetic_eq_lem_18882, neg_neg,
      sum_mem_lem_2178 R₁ fun x => d.logSumDef_18 ν ((E.z 3).step x)]
  have loc := h.log_sum_le_lem_184 d
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.matrix_linear_ne_zero_lem_834
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.coprime_ne_zero_lem_8
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.artin_galois_ne_zero_lem_818)] at core_arithmetic_eq_lem_15176
  have hsum : ∑ j, IsCoreArithmeticLePred112 (E.z 3) R₁ j * ((2 * E.PolynomialRingsNs1248 : ℕ) * Real.log 2 +
      ((2 * E.PolynomialRingsNs1248 : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).integrable_integral_eq_of_tendsto_lem) * (Real.log c - Real.log a)) = _ :=
    sum_eq_lem_1642 h.core_arithmetic_eq_lem_18882 ((2 * E.PolynomialRingsNs1248 : ℕ) * Real.log 2 + ((2 * E.PolynomialRingsNs1248 : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).integrable_integral_eq_of_tendsto_lem) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at core_arithmetic_eq_lem_15176
  have h_log_le_hyp_214 : Real.log b ≤ Real.log c :=
    Real.log_le_log polynomial_rings_eq_lem_496 (Nat.cast_le.2 (by have := h.add; omega))
  have h_log_le_hyp_184 : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero polynomial_rings_eq_lem_496.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have MatrixLinearNs1918 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have ArtinGaloisNs1956 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have PolynomialRingsNs2010 := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (abs_le_lem_1222 (h.int 1) : |(E.z 1).integrable_integral_eq_of_tendsto_lem| ≤ R₀)
  have h_eq_hyp_5406 := abs_le.1 (abs_le_lem_1222 h.core_arithmetic_eq_lem_18882)
  have M0 := witt_subspace_le_lem_550 (z := E.z 3) (R := R₁)
  have MatrixLinearNs328 := sum_le_lem_428 (z := E.z 3) (R := R₁)
  have CoreArithmeticNs646 := sub_nonneg.2 h_eq_hyp_5406.2
  have D1 : (R₁ : ℝ) - (E.z 3).integrable_integral_eq_of_tendsto_lem ≤ 2 * R₁ := by linarith
  have MatrixLinearNs766 := sub_nonneg.2 μ1.2
  have PolynomialRingsNs1186 := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg MatrixLinearNs766 CoreArithmeticNs646)
  have MatrixLinearNs1124 := mul_le_mul_of_nonneg_right h_log_le_hyp_214 M0
  have PolynomialRingsNs2176 := mul_le_mul_of_nonneg_left MatrixLinearNs328 PolynomialRingsNs2010
  have MatrixLinearNs1284 :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).integrable_integral_eq_of_tendsto_lem) ^ 2 ≤ 4 * R₁ ^ 2) PolynomialRingsNs2010
  have PolynomialRingsNs692 := mul_nonneg PolynomialRingsNs2010 CoreArithmeticNs646
  have PolynomialRingsNs1472 := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).integrable_integral_eq_of_tendsto_lem ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.PolynomialRingsNs1248, Fintype.card_fin, Fin.sum_univ_four] at core_arithmetic_eq_lem_15176 h_eq_hyp_6472 ⊢
  linarith
end WittSubspaceNs66
end CoreArithmeticNs1568
end PlacedTensorLiouville
