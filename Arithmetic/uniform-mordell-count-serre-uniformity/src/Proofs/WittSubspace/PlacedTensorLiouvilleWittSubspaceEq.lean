module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs838
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : MatrixLinearNs110} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem witt_subspace_eq_of_matrix_prime_lem_2 (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t - matrixMatrixDef_262 ℚ t') ⊥) :
    A.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ t' S := by
  have h_step_hyp_40868 : A.IsPolynomialRingsExistsPred102 ℓ S ≤ tensorLiouvilleDef_10 (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← matrix_linear_eq_lem_72, core_arithmetic_eq_of_matrix_lem_190]
    exact inf_le_right
  rw [matrixMatrixPrimeDef, matrixMatrixPrimeDef, matrix_linear_eq_of_zmod_lem h, matrix_linear_eq_of_zmod_lem h_step_hyp_40868]

theorem matrix_eq_of_prime_lem_32 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    A.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ (fromCols t t') (matrix_linear_prop_lem_1388 S S') +
      A.matrixMatrixPrimeDef ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) := by
  have hle : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ⊔ (A.IsPolynomialRingsExistsPred102 ℓ S').map t' ≤ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) :=
    sup_le (A.convex_measure_eq_of_matrix_lem_88 ℓ t S) ((A.convex_measure_eq_of_matrix_lem_88 ℓ t' S').trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone h))
  have h_step_hyp_27034 := matrix_eq_lem_1560 S S' (matrixMatrixDef_262 ℚ t) (matrixMatrixDef_262 ℚ t')
  rw [inf_eq_left.2 (submodule_matrix_iff_lem_4.1 h)] at h_step_hyp_27034
  rw [matrixMatrixPrimeDef, matrixMatrixPrimeDef, matrixMatrixPrimeDef, core_arithmetic_eq_of_matrix_lem_190, A.prop_fld_1888, matrix_eq_lem_1560, card_eq_lem_12, matrix_linear_eq_of_matrix_lem_660, matrix_linear_eq_of_matrix_lem_660, matrix_eq_zero_lem_2,
    matrix_lt_lem_2, h_step_hyp_27034, (A.pl ℓ).T.prop_fld_2318, ← CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10, matrix_eq_lem_624, matrix_eq_lem_624, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, CoreArithmeticNs3730.core_arithmetic_eq_lem_5254]

theorem witt_subspace_eq_of_matrix_lem_8 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ t' S') :
    A.tau_2 t S = A.tau_2 t' S' := by simp only [tau_2, matrix_ne_lem_22, h]

theorem matrix_eq_zero_lem_16 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ t S = 0) : A.tau_2 t S = 0 := by
  simp [tau_2, matrix_ne_lem_22, h]

theorem prime_eq_zero_of_matrix_lem [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.tau_2 t S = 0 :=
  matrix_eq_zero_lem_16 fun ℓ => witt_subspace_eq_zero_of_matrix_lem_4 ℓ h S

def logSum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem matrix_eq_of_prime_lem (f g : Nat.Primes → ℝ≥0∞) : logSum (fun ℓ => f ℓ + g ℓ) = logSum f + logSum g := by
  simp only [logSum, mul_add, ENNReal.tsum_add]

theorem padic_val_log_eq_of_matrix_lem (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.logPrimeSumDef_10 t S = logSum fun ℓ => A.matrixMatrixPrimeDef ℓ t S := rfl

theorem padic_val_log_abs_eq_lem (q : ℤ) : logSum (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := padic_val_has_sum_log_eq_lem q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem matrix_log_abs_le_lem (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : ConvexMeasureNs62 A)
include d

theorem abs_exists_lem_250 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.tau_2 t S + A.tau_2 t' S' = (logSum fun ℓ => A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S').toReal := by
  rw [matrix_eq_of_prime_lem, matrix_log_prime_ne_lem (d.summable t S hS), matrix_log_prime_ne_lem (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), padic_val_log_eq_of_matrix_lem, padic_val_log_eq_of_matrix_lem]

theorem witt_subspace_eq_of_matrix_lem_6 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.ConvexMeasureNs104 X) (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ u X = A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S') : A.tau_2 u X = A.tau_2 t S + A.tau_2 t' S' := by
  rw [abs_exists_lem_250 d hS hS', matrix_log_prime_ne_lem (d.summable u X hX), padic_val_log_eq_of_matrix_lem, funext h]

theorem log_abs_eq_of_matrix_lem (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.tau_2 (q • t) S = A.tau_2 t S + ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)| := by
  rw [matrix_log_prime_ne_lem (d.summable _ S hS), matrix_log_prime_ne_lem (d.summable t S hS), log_abs_eq_of_matrix_lem_2 hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _) (matrix_log_abs_le_lem q))]

theorem det_log_eq_of_matrix_lem [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} (ht : IsAbsExistsPred156 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.tau_2 (p * t) S = A.tau_2 t S + Real.log |(p.det : ℝ)| := by
  rw [matrix_log_prime_ne_lem (d.summable _ S hS), matrix_log_prime_ne_lem (d.summable t S hS), padic_val_log_eq_of_matrix_lem, funext fun ℓ => padic_val_det_eq_of_matrix_lem ℓ hp ht,
    matrix_eq_of_prime_lem, padic_val_log_abs_eq_lem, ← padic_val_log_eq_of_matrix_lem, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (matrix_log_abs_le_lem _)]

theorem witt_subspace_eq_of_matrix_lem_78 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.tau_2 (s * t) S + A.tau_2 t (card_eq_lem_12 (s * t) S) = A.tau_2 s (IsAbsExistsPred156 t S) + A.tau_2 t S := by
  rw [abs_exists_lem_250 d hS (convex_measure_eq_of_matrix_lem_150 _ hS), abs_exists_lem_250 d (matrix_eq_lem_2464 _ hS) hS]
  refine congrArg (fun f => (logSum f).toReal) (funext fun ℓ => ?_)
  rw [← witt_subspace_eq_of_matrix_lem_18, ← matrix_linear_eq_of_matrix_lem_384]
  rfl

theorem witt_subspace_eq_lem_2598 (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 S (q • t) = d.convex_measure_eq_lem_7024 S t + ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, ConvexMeasureNs62.convex_measure_eq_lem_7024, log_abs_eq_of_matrix_lem d hS hq, tensor_liouville_eq_lem_710 hq' (matrix_eq_lem_968 q t), mvpoly_poly_le_lem hq' (matrix_eq_lem_968 q t), add_assoc]

theorem convex_measure_eq_of_matrix_lem_130 {t t' : Matrix κ ι ℤ} (h : S ≤ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t - matrixMatrixDef_262 ℚ t') ⊥) : d.convex_measure_eq_lem_7024 S t = d.convex_measure_eq_lem_7024 S t' := by
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, ConvexMeasureNs62.convex_measure_eq_lem_7024, witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_prime_lem_2 ℓ h, card_eq_lem_12, matrix_eq_lem_1124 h, IsAbsExistsPred156, matrix_linear_eq_of_zmod_lem h]

theorem witt_subspace_eq_zero_of_matrix_lem {t : Matrix κ ι ℤ} (h : IsAbsExistsPred156 t S = ⊥) : d.convex_measure_eq_lem_7024 S t = 0 := by
  have det_exists_lem_30 : card_eq_lem_12 t S = S := inf_eq_left.2 (submodule_matrix_iff_lem_4.1 h.le)
  have h_eq_hyp_2368 : A.tau_2 t S = 0 := matrix_eq_zero_lem_16 fun ℓ => (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (by
    rw [show S.map (matrixMatrixDef_262 ℚ t) = ⊥ from h, matrix_eq_lem_1346]
    exact bot_le)
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, det_exists_lem_30, h, h_eq_hyp_2368, matrix_linear_eq_zero_lem_1686]
  ring

theorem convex_measure_eq_of_matrix_lem_136 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.convex_measure_eq_lem_7024 S t = d.deg S - d.deg (IsAbsExistsPred156 t S) := by
  have h' : matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t = 1 := by rw [← core_arithmetic_eq_of_matrix_lem, h, matrix_lt_lem_2]
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, prime_eq_zero_of_matrix_lem h, card_eq_lem_12, core_arithmetic_eq_of_matrix_lem_10 h', inf_bot_eq, matrix_linear_eq_zero_lem_1686, sub_zero, add_zero]

theorem witt_subspace_eq_of_matrix_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.convex_measure_eq_lem_7024 (matrix_linear_prop_lem_1388 S S') (fromBlocks t 0 0 t') = d.convex_measure_eq_lem_7024 S t + d.convex_measure_eq_lem_7024 S' t' := by
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, witt_subspace_eq_of_matrix_lem_6 d (convex_measure_eq_lem_7706 hS hS') hS hS' fun ℓ => matrix_eq_lem_1186 ℓ t t' S S', card_eq_lem_12, IsAbsExistsPred156,
    matrix_linear_eq_of_matrix_lem_1402, matrix_linear_eq_of_matrix_lem_828, matrix_eq_lem_878, d.convex_measure_eq_lem_4092 _ _ hS hS', d.convex_measure_eq_lem_4092 _ _ (convex_measure_eq_of_matrix_lem_150 t hS) (convex_measure_eq_of_matrix_lem_150 t' hS'),
    d.convex_measure_eq_lem_4092 _ _ (matrix_eq_lem_2464 _ hS) (matrix_eq_lem_2464 _ hS'), ConvexMeasureNs62.convex_measure_eq_lem_7024, ConvexMeasureNs62.convex_measure_eq_lem_7024]
  ring

theorem witt_subspace_eq_of_matrix_lem_120 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 (combinatoricsGraphDef_24 e S) (t.submatrix f.symm e.symm) = d.convex_measure_eq_lem_7024 S t := by
  have cast : matrixMatrixDef_262 ℚ (t.submatrix f.symm e.symm) = (matrixMatrixDef_262 ℚ t).submatrix f.symm e.symm := rfl
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_lem_4 ℓ e f t S, card_eq_lem_12, IsAbsExistsPred156, cast, matrix_linear_eq_of_matrix_lem_416, matrix_linear_eq_of_matrix_lem_608, d.reindex e _ hS,
    d.reindex e _ (convex_measure_eq_of_matrix_lem_150 t hS), d.reindex f _ (matrix_eq_lem_2464 _ hS), ConvexMeasureNs62.convex_measure_eq_lem_7024]

theorem witt_subspace_eq_of_matrix_lem_92 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 ((A.act.hom g).app ι S) t = d.convex_measure_eq_lem_7024 S t := by
  have det_exists_lem_30 : card_eq_lem_12 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (card_eq_lem_12 t S) := by
    rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, (A.act.hom g).matrix_fld_26, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_lem_96 ℓ g t S, det_exists_lem_30, IsAbsExistsPred156, ← (A.act.hom g).core_arithmetic_eq_lem_4674, d.act g _ hS,
    d.act g _ (convex_measure_eq_of_matrix_lem_150 t hS), d.act g _ (matrix_eq_lem_2464 _ hS), ConvexMeasureNs62.convex_measure_eq_lem_7024]

theorem det_log_eq_of_matrix_lem_2 [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} (ht : IsAbsExistsPred156 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.convex_measure_eq_lem_7024 S (p * t) = d.convex_measure_eq_lem_7024 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matrixMatrixDef_262 ℚ p).det := by
    rw [matrixMatrixDef_262, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have h_step_hyp_6472 : IsAbsExistsPred156 (p * t) S = IsAbsExistsPred156 t S := by
    rw [witt_subspace_eq_of_matrix_lem_54, ht]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  have det_exists_lem_30 : card_eq_lem_12 (p * t) S = card_eq_lem_12 t S := by
    rw [card_eq_lem_12, core_arithmetic_eq_of_matrix_lem, ← submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul _ hu)]
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, h_step_hyp_6472, det_exists_lem_30, det_log_eq_of_matrix_lem d hS ht hp, ConvexMeasureNs62.convex_measure_eq_lem_7024, add_assoc]

theorem witt_subspace_eq_of_matrix_lem_110 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 S (s * t) + d.convex_measure_eq_lem_7024 (card_eq_lem_12 (s * t) S) t = d.convex_measure_eq_lem_7024 S t + d.convex_measure_eq_lem_7024 (IsAbsExistsPred156 t S) s := by
  have := witt_subspace_eq_of_matrix_lem_78 d hS s t
  simp only [ConvexMeasureNs62.convex_measure_eq_lem_7024, matrix_linear_eq_of_matrix_lem_934, matrix_linear_eq_of_matrix_lem_384, witt_subspace_eq_of_matrix_lem_54]
  linarith

theorem matrix_eq_lem_2106 [DecidableEq ι'] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    d.convex_measure_eq_lem_7024 (matrix_linear_prop_lem_1388 S S') (fromCols t t') = d.convex_measure_eq_lem_7024 S t -
      d.convex_measure_eq_lem_7024 (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := convex_measure_eq_lem_7706 hS hS'
  have h_eq_hyp_2368 := witt_subspace_eq_of_matrix_lem_6 d hS hX (convex_measure_eq_of_matrix_lem_150 _ hX) fun ℓ => matrix_eq_of_prime_lem_32 ℓ h
  have h_step_hyp_6472 : IsAbsExistsPred156 (fromCols t t') (matrix_linear_prop_lem_1388 S S') = IsAbsExistsPred156 t S := by
    rw [IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_660, matrix_eq_lem_624, sup_eq_left.2 h]
  have h_step_hyp_27034 : IsAbsExistsPred156 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) = S' := by
    rw [IsAbsExistsPred156, card_eq_lem_12, matrix_linear_eq_of_matrix_lem_660, matrix_linear_eq_of_matrix_lem_660, matrix_eq_zero_lem_2, matrix_lt_lem_2, matrix_eq_lem_1560]
    exact inf_eq_left.2 (submodule_matrix_iff_lem_4.1 h)
  have det_exists_lem_30 : card_eq_lem_12 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) =
      matrix_linear_prop_lem_1388 (card_eq_lem_12 t S) ⊥ := by
    rw [card_eq_lem_12, card_eq_lem_12, matrix_linear_eq_of_matrix_lem_660, matrix_linear_eq_of_matrix_lem_660, matrix_eq_zero_lem_2, matrix_lt_lem_2, matrix_eq_lem_656]
  simp only [ConvexMeasureNs62.convex_measure_eq_lem_7024, h_step_hyp_6472, h_step_hyp_27034, det_exists_lem_30]
  rw [d.convex_measure_eq_lem_4092 _ _ hS hS', d.convex_measure_eq_lem_4092 _ _ (convex_measure_eq_of_matrix_lem_150 t hS) convex_measure_eq_lem_6724, matrix_linear_eq_zero_lem_1686]
  linarith

end CombinatoricsGraphNs838
end PlacedTensorLiouville
