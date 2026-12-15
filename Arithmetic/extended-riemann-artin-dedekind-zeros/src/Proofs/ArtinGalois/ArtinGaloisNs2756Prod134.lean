module

public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.MatrixLinearNs2048CombinatoricsGraphEq
public import Proofs.MatrixLinear.ArtinGaloisNs2756SubmoduleLe222

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

namespace MatrixLinearNs2214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

def prodDef_134 (E : h.ArtinGaloisNs1830 k) : L[X] := ∏ v, ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0

def prodDef_98 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, ConvexMeasureNs2026.matrixMatrixDef_274 (E.g w) 0

theorem nat_deg_le_lem_16 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : prodDef_134 E = ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 * prodDef_98 E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => ConvexMeasureNs2026.matrixMatrixDef_274 (E.g w) 0) (Finset.mem_univ v)).symm

theorem nat_deg_sum_le_lem_6 (E : h.ArtinGaloisNs1830 k) : (prodDef_134 E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => ConvexMeasureNs2026.MatrixLinearOneNs.matrix_nat_deg_le_lem_2 _ 0
    _ = k := by simp

theorem nat_deg_sum_le_lem_12 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (c : ℕ) : (prodDef_98 E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (ConvexMeasureNs2026.matrixMatrixDef_274 (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => ConvexMeasureNs2026.MatrixLinearOneNs.matrix_nat_deg_le_lem_2 _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem coeff_nat_deg_ne_zero_lem (E : h.ArtinGaloisNs1830 k) (j m : ℕ) : (prodDef_134 E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (nat_deg_sum_le_lem_6 E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem poly_coeff_ne_zero_lem_2 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) : (prodDef_134 E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, prodDef_134, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [ConvexMeasureNs2026.matrixMatrixDef_274, ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using this

theorem matrix_eq_lem_452 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : (coeffAbsSumDef E v).map (algebraMap (𝓞 L) L) = ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 := by
  rw [coeffAbsSumDef, ConvexMeasureNs2026.MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_134, E.cast v]

theorem matrix_eq_lem_560 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) =
    ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem (fun m : Fin (artin_galois_le_lem_2990 k b) => prodDef_134 E ^ ((artin_galois_le_lem_2990 k b - 1 - m) / k) * X ^ (m : ℕ)) (artin_galois_le_lem_2990 k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, matrix_det_ne_zero_of_lin_indep_lem_4, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    primeZmodPrimeDef, Polynomial.map_prod]
  simp only [matrix_eq_lem_452]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (artin_galois_le_lem_2990 k b) ⊕ Fin (k * b)) ≃ Fin (artin_galois_le_lem_2990 k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold artin_galois_le_lem_2990; ring)))

theorem artin_galois_eq_lem_2760 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem artin_galois_eq_lem_1062 {b : ℕ} (m : Fin (artin_galois_le_lem_2990 k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem matrix_eq_lem_1310 {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (artin_galois_le_lem_2990 k b + m) := by
  simp [sig]

def matrixDef_356 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin (artin_galois_le_lem_2990 k (2 * b))) (Fin (k * b)) L :=
  (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def matrixDef_300 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin (artin_galois_le_lem_2990 k (2 * b))) (Fin (artin_galois_le_lem_2990 k b)) L :=
  (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def matrixDef_312 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin (artin_galois_le_lem_2990 k (2 * b))) (Fin (k * b)) L :=
  (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem matrix_eq_lem_1274 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (artin_galois_le_lem_2990 k b) ⊕ Fin (k * b)) → h.W.M.W) :
    arithmeticAction h.W.M.W (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E (2 * b)) : Matrix (Fin (artin_galois_le_lem_2990 k (2 * b))) (Fin (artin_galois_le_lem_2990 k (2 * b))) L) (y ∘ (sig k b).symm) =
      arithmeticAction h.W.M.W (matrixDef_356 E b) (fun m => y (Sum.inl m)) + (arithmeticAction h.W.M.W (matrixDef_300 E b) (fun m => y (Sum.inr (Sum.inl m))) +
        arithmeticAction h.W.M.W (matrixDef_312 E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, matrix_sum_iff_lem_12, matrixDef_356, matrixDef_300, matrixDef_312, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem artin_galois_eq_lem_5506 (k b : ℕ) : artin_galois_le_lem_2990 k b = 2 * (k * b) := by unfold artin_galois_le_lem_2990; ring

theorem artin_galois_lt_lem_494 (k b : ℕ) : artin_galois_le_lem_2990 k (2 * b) = 4 * (k * b) := by unfold artin_galois_le_lem_2990; ring

theorem artin_galois_eq_lem_6738 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (b : ℕ) :
    matrixDef_356 E b = ConvexMeasureNs2026.matrixCoeffDef_6 (prodDef_134 E ^ (3 * b)) (k * b) (artin_galois_le_lem_2990 k (2 * b)) *
      ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem (fun m : Fin (k * b) => prodDef_134 E ^ ((artin_galois_le_lem_2990 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have IsPolyCoeffNatDegLePred6 : ∀ m : Fin (k * b),
      (prodDef_134 E ^ ((artin_galois_le_lem_2990 k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (coeff_nat_deg_ne_zero_lem E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (artin_galois_le_lem_2990 k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [artin_galois_lt_lem_494] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have matrix_linear_eq_lem_9940 : k * (3 * b) = 3 * (k * b) := by ring
    rw [matrix_linear_eq_lem_9940]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_24 _ IsPolyCoeffNatDegLePred6]
  ext r m
  simp only [matrixDef_356, Matrix.submatrix_apply, id, matrix_eq_lem_560, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem, artin_galois_eq_lem_2760]
  congr 1
  have h3 : 3 * b ≤ (artin_galois_le_lem_2990 k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, artin_galois_lt_lem_494]
    have hm : (m : ℕ) < k * b := m.2
    have matrix_linear_eq_lem_9940 : 3 * b * k = 3 * (k * b) := by ring
    rw [matrix_linear_eq_lem_9940]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem matrix_eq_lem_80 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (b : ℕ) :
    matrixDef_300 E b = ConvexMeasureNs2026.matrixCoeffDef_6 (prodDef_134 E ^ b * X ^ (k * b)) (artin_galois_le_lem_2990 k b) (artin_galois_le_lem_2990 k (2 * b)) *
      (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) := by
  have IsPolyCoeffNatDegLePred6 : ∀ m : Fin (artin_galois_le_lem_2990 k b), (prodDef_134 E ^ ((artin_galois_le_lem_2990 k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < artin_galois_le_lem_2990 k b := by
    intro m
    refine (coeff_nat_deg_ne_zero_lem E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (artin_galois_le_lem_2990 k b - 1 - m) k
    have hm := m.2
    generalize k * ((artin_galois_le_lem_2990 k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [matrix_eq_lem_560 E b, ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_24 _ IsPolyCoeffNatDegLePred6]
  ext r m
  simp only [matrixDef_300, Matrix.submatrix_apply, id, matrix_eq_lem_560, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem, artin_galois_eq_lem_1062]
  congr 1
  have hj : (artin_galois_le_lem_2990 k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (artin_galois_le_lem_2990 k b - 1 - m) / k := by
    have e1 : artin_galois_le_lem_2990 k (2 * b) - 1 - (k * b + (m : ℕ)) = (artin_galois_le_lem_2990 k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < artin_galois_le_lem_2990 k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [artin_galois_eq_lem_5506] at hm
      rw [artin_galois_lt_lem_494, artin_galois_eq_lem_5506]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem artin_galois_eq_lem_5244 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (b : ℕ) :
    matrixDef_312 E b = ConvexMeasureNs2026.matrixCoeffDef_6 ((X : L[X]) ^ (3 * (k * b))) (k * b) (artin_galois_le_lem_2990 k (2 * b)) *
      ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem (fun m : Fin (k * b) => prodDef_134 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have IsPolyCoeffNatDegLePred6 : ∀ m : Fin (k * b), (prodDef_134 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (coeff_nat_deg_ne_zero_lem E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_24 _ IsPolyCoeffNatDegLePred6]
  ext r m
  simp only [matrixDef_312, Matrix.submatrix_apply, id, matrix_eq_lem_560, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem, matrix_eq_lem_1310]
  congr 1
  have hj : (artin_galois_le_lem_2990 k (2 * b) - 1 - (k * b + (artin_galois_le_lem_2990 k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [artin_galois_lt_lem_494, artin_galois_eq_lem_5506]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (artin_galois_le_lem_2990 k b + (m : ℕ)) = 3 * (k * b) + m := by rw [artin_galois_eq_lem_5506]; ring
  rw [hj, hx, pow_add]
  ring

theorem artin_galois_eq_lem_8218 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    artinGaloisDef_408 E z v a e = ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem matrix_linear_eq_of_mono_lem (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem matrix_ne_zero_lem_20 : (X : L[X]) = ConvexMeasureNs2026.matrixMatrixDef_274 (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [ConvexMeasureNs2026.matrixMatrixDef_274]

theorem matrix_ne_zero_lem_22 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem nat_deg_le_lem_136 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (prodDef_98 E v ^ b * X ^ (k * b)).natDegree + artin_galois_le_lem_2990 k b ≤ artin_galois_le_lem_2990 k (2 * b) - b := by
  have h1 := nat_deg_sum_le_lem_12 E v b
  have h2 := natDegree_mul_le (p := prodDef_98 E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have h_le_hyp_9416 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [artin_galois_lt_lem_494, artin_galois_eq_lem_5506]
  generalize (prodDef_98 E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (prodDef_98 E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 h_le_hyp_9416 ⊢
  omega

theorem artin_galois_eq_lem_3900 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (prodDef_134 E ^ b * X ^ (k * b)) (artin_galois_le_lem_2990 k b) (artin_galois_le_lem_2990 k (2 * b)))
      (artinGaloisDef_408 E u v ((2 * b : ℕ) : ℤ) (artin_galois_le_lem_2990 k (2 * b))) = artinGaloisDef_408 E u v (b : ℤ) (artin_galois_le_lem_2990 k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.IsMatrixLePred24 (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have h_le_hyp_9416 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have val_fld_2826 : artin_galois_le_lem_2990 k (2 * b) = (artin_galois_le_lem_2990 k (2 * b) - b) + b := by
    rw [artin_galois_lt_lem_494]; generalize k * b = K at h_le_hyp_9416 ⊢; omega
  have val_fld_1674 : artin_galois_le_lem_2990 k (2 * b) - b = (artin_galois_le_lem_2990 k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, artin_galois_lt_lem_494, artin_galois_eq_lem_5506]; generalize k * b = K at h_le_hyp_9416 ⊢; omega
  have h_le_hyp_5894 : ((X : L[X]) ^ (k * b)).natDegree + artin_galois_le_lem_2990 k b ≤ artin_galois_le_lem_2990 k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : prodDef_134 E ^ b * X ^ (k * b) = ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 ^ b * (prodDef_98 E v ^ b * X ^ (k * b)) := by
    rw [nat_deg_le_lem_16 E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [artin_galois_eq_lem_8218, artin_galois_eq_lem_8218, hF, ← ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (nat_deg_le_lem_136 E hk v b), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    AnalyticZeroFree.matrix_linear_eq_of_matrix_det_lem_112 (E.det v) b _ _ _ val_fld_2826]
  simp only [hU]
  rw [← ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (prodDef_98 E v ^ b) h_le_hyp_5894 (artin_galois_le_lem_2990 k (2 * b) - b), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
  rw [show prodDef_98 E v ^ b = ∏ w ∈ Finset.univ.erase v, ConvexMeasureNs2026.matrixMatrixDef_274 (E.g w) 0 ^ b by rw [prodDef_98, Finset.prod_pow]]
  rw [AnalyticZeroFree.sum_prod_mem_of_matrix_det_lem (E.det v) (matrix_linear_eq_of_mono_lem u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ val_fld_1674]
  rw [matrix_ne_zero_lem_20, AnalyticZeroFree.matrix_linear_eq_of_matrix_det_lem_114 (E.det v) (matrix_linear_eq_of_mono_lem u v _) (matrix_ne_zero_lem_22 E h₀ v) (k * b) (artin_galois_le_lem_2990 k b) _ rfl]

theorem artin_galois_le_lem_646 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (artin_galois_le_lem_2990 k b))).map (ConvexMeasureNs2026.matrixCoeffDef_6 (prodDef_134 E ^ b * X ^ (k * b)) (artin_galois_le_lem_2990 k b) (artin_galois_le_lem_2990 k (2 * b))) ≤
      ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) U (artin_galois_le_lem_2990 k (2 * b)) := by
  have h_le_hyp_9416 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have val_fld_2826 : artin_galois_le_lem_2990 k (2 * b) = (artin_galois_le_lem_2990 k (2 * b) - b) + b := by
    rw [artin_galois_lt_lem_494]; generalize k * b = K at h_le_hyp_9416 ⊢; omega
  rw [show prodDef_134 E ^ b * X ^ (k * b) = ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 ^ b * (prodDef_98 E v ^ b * X ^ (k * b)) by
    rw [nat_deg_le_lem_16 E v, mul_pow, mul_assoc]]
  exact matrix_linear_le_of_matrix_det_lem_48 (E.det v) hU _ (nat_deg_le_lem_136 E hk v b) val_fld_2826

theorem artin_galois_le_lem_556 (E : h.ArtinGaloisNs1830 k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (ConvexMeasureNs2026.matrixCoeffDef_6 (prodDef_134 E ^ (3 * b)) (k * b) (artin_galois_le_lem_2990 k (2 * b))) ≤
      ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) U (artin_galois_le_lem_2990 k (2 * b)) := by
  have h_le_hyp_9416 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (prodDef_98 E v ^ (3 * b)).natDegree + k * b ≤ artin_galois_le_lem_2990 k (2 * b) - 3 * b := by
    have h1 := nat_deg_sum_le_lem_12 E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [artin_galois_lt_lem_494]
    generalize (prodDef_98 E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 h_le_hyp_9416 ⊢
    omega
  have hE : artin_galois_le_lem_2990 k (2 * b) = (artin_galois_le_lem_2990 k (2 * b) - 3 * b) + 3 * b := by
    rw [artin_galois_lt_lem_494]; generalize k * b = K at h_le_hyp_9416 ⊢; omega
  rw [show prodDef_134 E ^ (3 * b) = ConvexMeasureNs2026.matrixMatrixDef_274 (E.g v) 0 ^ (3 * b) * prodDef_98 E v ^ (3 * b) by rw [nat_deg_le_lem_16 E v, mul_pow]]
  exact matrix_linear_le_of_matrix_det_lem_48 (E.det v) hU _ hQ hE

theorem artin_galois_eq_of_mono_lem_4 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 ((X : L[X]) ^ (3 * (k * b))) (k * b) (artin_galois_le_lem_2990 k (2 * b))) (ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) U (artin_galois_le_lem_2990 k (2 * b))) =
      ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) U (k * b) := by
  rw [matrix_ne_zero_lem_20]
  exact AnalyticZeroFree.matrix_linear_eq_of_matrix_det_lem_114 (E.det v) hU (matrix_ne_zero_lem_22 E h₀ v) _ _ _ (by rw [artin_galois_lt_lem_494]; ring)

end MatrixLinearNs2214

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756
