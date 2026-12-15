module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingMatrixLt2Part2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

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
  have e := A.core_arithmetic_eq_of_matrix_lem_190 ℓ (t - t') S
  rw [show card_eq_lem_12 (t - t') S = S from inf_eq_left.2 (by rwa [matrix_linear_eq_lem_72])] at e
  simp only [MatrixLinearNs110.matrixMatrixPrimeDef]
  rw [matrix_linear_eq_of_zmod_lem h, matrix_linear_eq_of_zmod_lem (inf_eq_left.1 e.symm)]

private theorem witt_subspace_eq_of_matrix_lem_44 {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    IsAbsExistsPred156 (fromCols t t') (matrix_linear_prop_lem_1388 S S') = IsAbsExistsPred156 t S := by
  simp only [MatrixLinearNs110.IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_660, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
  exact sup_eq_left.2 h

private theorem matrix_eq_lem_722 [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    IsAbsExistsPred156 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) = S' := by
  simp only [MatrixLinearNs110.IsAbsExistsPred156, MatrixLinearNs110.card_eq_lem_12, matrix_linear_eq_of_matrix_lem_660, matrix_eq_zero_lem_2, matrix_lt_lem_2, matrix_eq_lem_1560]
  exact inf_eq_left.2 (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 h)

theorem matrix_eq_of_prime_lem_32 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    A.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ (fromCols t t') (matrix_linear_prop_lem_1388 S S') +
      A.matrixMatrixPrimeDef ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) := by
  simp only [MatrixLinearNs110.matrixMatrixPrimeDef, witt_subspace_eq_of_matrix_lem_44 h, matrix_eq_lem_722 h]
  rw [A.core_arithmetic_eq_of_matrix_lem_190, A.prop_fld_1888, matrix_eq_lem_1560, CoreArithmeticNs170.Sub.matrix_eq_lem_624, (A.pl ℓ).T.prop_fld_2318]
  have hle : CoreArithmeticNs170.Sub.map t (A.IsPolynomialRingsExistsPred102 ℓ S) ⊔ CoreArithmeticNs170.Sub.map t' (A.IsPolynomialRingsExistsPred102 ℓ S') ≤ A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 t S) :=
    sup_le (A.convex_measure_eq_of_matrix_lem_88 ℓ t S) ((A.convex_measure_eq_of_matrix_lem_88 ℓ t' S').trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem witt_subspace_eq_of_matrix_lem_8 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ t S = A.matrixMatrixPrimeDef ℓ t' S') :
    A.tau_2 t S = A.tau_2 t' S' := by simp only [MatrixLinearNs110.tau_2, matrix_ne_lem_22, h]

theorem matrix_eq_zero_lem_16 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ t S = 0) : A.tau_2 t S = 0 := by
  simp [MatrixLinearNs110.tau_2, matrix_ne_lem_22, h]

theorem prime_eq_zero_of_matrix_lem [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.tau_2 t S = 0 :=
  matrix_eq_zero_lem_16 fun ℓ => witt_subspace_eq_zero_of_matrix_lem_4 ℓ h S

def logSum (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem matrix_eq_of_prime_lem (f g : Nat.Primes → ℝ≥0∞) : logSum (fun ℓ => f ℓ + g ℓ) = logSum f + logSum g := by
  simp only [logSum, mul_add, ENNReal.tsum_add]

theorem padic_val_log_eq_of_matrix_lem (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.logPrimeSumDef_10 t S = logSum fun ℓ => A.matrixMatrixPrimeDef ℓ t S := rfl

theorem padic_val_log_abs_eq_lem (q : ℤ) : logSum (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := padic_val_has_sum_log_eq_lem q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem matrix_log_abs_le_lem (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : ConvexMeasureNs62 A)
include d

theorem abs_exists_lem_250 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.tau_2 t S + A.tau_2 t' S' = (logSum fun ℓ => A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S').toReal := by
  have e : (logSum fun ℓ => A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S') = A.logPrimeSumDef_10 t S + A.logPrimeSumDef_10 t' S' :=
    matrix_eq_of_prime_lem _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), matrix_log_prime_ne_lem (d.summable t S hS),
    matrix_log_prime_ne_lem (d.summable t' S' hS')]

theorem witt_subspace_eq_of_matrix_lem_6 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.ConvexMeasureNs104 X) (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.matrixMatrixPrimeDef ℓ u X = A.matrixMatrixPrimeDef ℓ t S + A.matrixMatrixPrimeDef ℓ t' S') : A.tau_2 u X = A.tau_2 t S + A.tau_2 t' S' := by
  rw [abs_exists_lem_250 d hS hS', matrix_log_prime_ne_lem (d.summable u X hX), padic_val_log_eq_of_matrix_lem]
  simp only [h]

theorem log_abs_eq_of_matrix_lem (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.tau_2 (q • t) S = A.tau_2 t S + ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (matrix_log_abs_le_lem q)
  rw [matrix_log_prime_ne_lem (d.summable (q • t) S hS), log_abs_eq_of_matrix_lem_2 hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, matrix_log_prime_ne_lem (d.summable t S hS)]

theorem det_log_eq_of_matrix_lem [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} (ht : IsAbsExistsPred156 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.tau_2 (p * t) S = A.tau_2 t S + Real.log |(p.det : ℝ)| := by
  have e : (logSum fun ℓ => A.matrixMatrixPrimeDef ℓ (p * t) S) = A.logPrimeSumDef_10 t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [padic_val_log_eq_of_matrix_lem, ← padic_val_log_abs_eq_lem, ← matrix_eq_of_prime_lem]
    exact congrArg logSum (funext fun ℓ => padic_val_det_eq_of_matrix_lem ℓ hp ht)
  rw [matrix_log_prime_ne_lem (d.summable (p * t) S hS), padic_val_log_eq_of_matrix_lem, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (matrix_log_abs_le_lem _), matrix_log_prime_ne_lem (d.summable t S hS)]

theorem witt_subspace_eq_of_matrix_lem_78 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.tau_2 (s * t) S + A.tau_2 t (card_eq_lem_12 (s * t) S) = A.tau_2 s (IsAbsExistsPred156 t S) + A.tau_2 t S := by
  have loc : ∀ ℓ, A.matrixMatrixPrimeDef ℓ (s * t) S + A.matrixMatrixPrimeDef ℓ t (card_eq_lem_12 (s * t) S) =
      A.matrixMatrixPrimeDef ℓ s (IsAbsExistsPred156 t S) + A.matrixMatrixPrimeDef ℓ t S := fun ℓ => by
    rw [← witt_subspace_eq_of_matrix_lem_18 ℓ s t S, ← matrix_linear_eq_of_matrix_lem_384]
    rfl
  rw [abs_exists_lem_250 d hS (convex_measure_eq_of_matrix_lem_150 _ hS), abs_exists_lem_250 d (matrix_eq_lem_2464 _ hS) hS]
  simp only [loc]

theorem witt_subspace_eq_lem_2598 (hS : A.ConvexMeasureNs104 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 S (q • t) = d.convex_measure_eq_lem_7024 S t + ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [tensor_liouville_eq_lem_710 hq' (matrix_eq_lem_968 q t) S, mvpoly_poly_le_lem hq' (matrix_eq_lem_968 q t) S, log_abs_eq_of_matrix_lem d hS hq t]
  ring

theorem convex_measure_eq_of_matrix_lem_130 {t t' : Matrix κ ι ℤ} (h : S ≤ tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t - matrixMatrixDef_262 ℚ t') ⊥) : d.convex_measure_eq_lem_7024 S t = d.convex_measure_eq_lem_7024 S t' := by
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [show card_eq_lem_12 t S = card_eq_lem_12 t' S from matrix_eq_lem_1124 h, show IsAbsExistsPred156 t S = IsAbsExistsPred156 t' S from matrix_linear_eq_of_zmod_lem h,
    witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_prime_lem_2 ℓ h]

theorem witt_subspace_eq_zero_of_matrix_lem {t : Matrix κ ι ℤ} (h : IsAbsExistsPred156 t S = ⊥) : d.convex_measure_eq_lem_7024 S t = 0 := by
  have hk : card_eq_lem_12 t S = S := inf_eq_left.2 (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.1 h.le)
  have ht : A.tau_2 t S = 0 := matrix_eq_zero_lem_16 fun ℓ =>
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (((congrArg (A.IsPolynomialRingsExistsPred102 ℓ) h).trans (matrix_eq_lem_1346 ℓ)).le.trans bot_le)
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [hk, h, ht, matrix_linear_eq_zero_lem_1686 d]
  ring

theorem convex_measure_eq_of_matrix_lem_136 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.convex_measure_eq_lem_7024 S t = d.deg S - d.deg (IsAbsExistsPred156 t S) := by
  have hk : card_eq_lem_12 t S = ⊥ := by
    simp only [MatrixLinearNs110.card_eq_lem_12, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (s := matrixMatrixDef_262 ℚ s) (by rw [← core_arithmetic_eq_of_matrix_lem, h, matrix_lt_lem_2]), inf_bot_eq]
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [hk, matrix_linear_eq_zero_lem_1686 d, prime_eq_zero_of_matrix_lem h]
  ring

theorem witt_subspace_eq_of_matrix_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.convex_measure_eq_lem_7024 (matrix_linear_prop_lem_1388 S S') (fromBlocks t 0 0 t') = d.convex_measure_eq_lem_7024 S t + d.convex_measure_eq_lem_7024 S' t' := by
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  simp only [MatrixLinearNs110.card_eq_lem_12, MatrixLinearNs110.IsAbsExistsPred156, matrix_linear_eq_of_matrix_lem_1402, matrix_linear_eq_of_matrix_lem_828, CoreArithmeticNs170.Sub.matrix_eq_lem_878]
  rw [d.convex_measure_eq_lem_4092 _ _ hS hS', d.convex_measure_eq_lem_4092 _ _ (convex_measure_eq_of_matrix_lem_150 _ hS) (convex_measure_eq_of_matrix_lem_150 _ hS'),
    d.convex_measure_eq_lem_4092 _ _ (matrix_eq_lem_2464 _ hS) (matrix_eq_lem_2464 _ hS'),
    witt_subspace_eq_of_matrix_lem_6 d (convex_measure_eq_lem_7706 hS hS') hS hS' fun ℓ => matrix_eq_lem_1186 ℓ t t' S S']
  ring

theorem witt_subspace_eq_of_matrix_lem_120 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 (combinatoricsGraphDef_24 e S) (t.submatrix f.symm e.symm) = d.convex_measure_eq_lem_7024 S t := by
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [show card_eq_lem_12 (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = combinatoricsGraphDef_24 e (card_eq_lem_12 t S) from matrix_linear_eq_of_matrix_lem_416 e f (matrixMatrixDef_262 ℚ t) S,
    show IsAbsExistsPred156 (t.submatrix f.symm e.symm) (combinatoricsGraphDef_24 e S) = combinatoricsGraphDef_24 f (IsAbsExistsPred156 t S) from matrix_linear_eq_of_matrix_lem_608 e f (matrixMatrixDef_262 ℚ t) S,
    d.reindex e S hS, d.reindex e _ (convex_measure_eq_of_matrix_lem_150 t hS), d.reindex f _ (matrix_eq_lem_2464 _ hS),
    witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_lem_4 ℓ e f t S]

theorem witt_subspace_eq_of_matrix_lem_92 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 ((A.act.hom g).app ι S) t = d.convex_measure_eq_lem_7024 S t := by
  have hk : card_eq_lem_12 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (card_eq_lem_12 t S) := by
    simp only [MatrixLinearNs110.card_eq_lem_12, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, CoreArithmeticNs170.Hom.matrix_fld_26, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
  have hi : IsAbsExistsPred156 t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (IsAbsExistsPred156 t S) :=
    ((A.act.hom g).core_arithmetic_eq_lem_4674 _ S).symm
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [hk, hi, d.act g S hS, d.act g _ (convex_measure_eq_of_matrix_lem_150 t hS), d.act g _ (matrix_eq_lem_2464 _ hS),
    witt_subspace_eq_of_matrix_lem_8 fun ℓ => witt_subspace_eq_of_matrix_lem_96 ℓ g t S]

theorem det_log_eq_of_matrix_lem_2 [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℤ} (ht : IsAbsExistsPred156 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.convex_measure_eq_lem_7024 S (p * t) = d.convex_measure_eq_lem_7024 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matrixMatrixDef_262 ℚ p).det := by
    rw [show (matrixMatrixDef_262 ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : card_eq_lem_12 (p * t) S = card_eq_lem_12 t S := by
    simp only [MatrixLinearNs110.card_eq_lem_12, core_arithmetic_eq_of_matrix_lem, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (Matrix.nonsing_inv_mul _ hu)]
  have hi : IsAbsExistsPred156 (p * t) S = IsAbsExistsPred156 t S := by
    rw [witt_subspace_eq_of_matrix_lem_54, ht]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hu)
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [hk, hi, det_log_eq_of_matrix_lem d hS ht hp]
  ring

theorem witt_subspace_eq_of_matrix_lem_110 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 S (s * t) + d.convex_measure_eq_lem_7024 (card_eq_lem_12 (s * t) S) t = d.convex_measure_eq_lem_7024 S t + d.convex_measure_eq_lem_7024 (IsAbsExistsPred156 t S) s := by
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [matrix_linear_eq_of_matrix_lem_934, matrix_linear_eq_of_matrix_lem_384, witt_subspace_eq_of_matrix_lem_54]
  linarith [witt_subspace_eq_of_matrix_lem_78 d hS s t]

theorem matrix_eq_lem_2106 [DecidableEq ι'] (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : IsAbsExistsPred156 t' S' ≤ IsAbsExistsPred156 t S) :
    d.convex_measure_eq_lem_7024 (matrix_linear_prop_lem_1388 S S') (fromCols t t') = d.convex_measure_eq_lem_7024 S t -
      d.convex_measure_eq_lem_7024 (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have h_le_hyp_916 : card_eq_lem_12 (fromCols (0 : Matrix ι' ι ℤ) 1) (card_eq_lem_12 (fromCols t t') (matrix_linear_prop_lem_1388 S S')) = matrix_linear_prop_lem_1388 (card_eq_lem_12 t S) ⊥ := by
    simp only [MatrixLinearNs110.card_eq_lem_12, matrix_linear_eq_of_matrix_lem_660, matrix_eq_zero_lem_2, matrix_lt_lem_2, matrix_eq_lem_656]
  have e := witt_subspace_eq_of_matrix_lem_6 d hS (convex_measure_eq_lem_7706 hS hS') (convex_measure_eq_of_matrix_lem_150 _ (convex_measure_eq_lem_7706 hS hS')) fun ℓ => matrix_eq_of_prime_lem_32 ℓ h
  unfold ConvexMeasureNs62.convex_measure_eq_lem_7024
  rw [h_le_hyp_916, witt_subspace_eq_of_matrix_lem_44 h, matrix_eq_lem_722 h, d.convex_measure_eq_lem_4092 _ _ hS hS', d.convex_measure_eq_lem_4092 _ _ (convex_measure_eq_of_matrix_lem_150 t hS) (convex_measure_eq_lem_6724), matrix_linear_eq_zero_lem_1686 d]
  linarith

end CombinatoricsGraphNs838
end PlacedTensorLiouville
