import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442
import Proofs.WittSubspace.WittSubspaceNs334MatrixEq1346
import Proofs.WittSubspace.CoreArithmeticNs56WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs206
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem core_arithmetic_le_of_matrix_prime_lem_2 (t : Matrix κ ι A.CoreArithmeticNs16) {X Y : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_1256 (s : Matrix μ κ A.CoreArithmeticNs16) (t : Matrix κ ι A.CoreArithmeticNs16) : matrixLinearDef_18 (s * t) = matrixLinearDef_18 s * matrixLinearDef_18 t :=
  Matrix.map_mul (f := algebraMap A.CoreArithmeticNs16 A.F)

omit [Fintype ι] in
theorem matrix_lt_lem_148 [DecidableEq ι] : matrixLinearDef_18 (1 : Matrix ι ι A.CoreArithmeticNs16) = 1 := by
  ext i j
  simp only [matrixLinearDef_18, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem matrix_eq_lem_226 [DecidableEq ι] (c : A.CoreArithmeticNs16) :
    matrixLinearDef_18 (c • (1 : Matrix ι ι A.CoreArithmeticNs16)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [matrixLinearDef_18, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem matrix_le_lem_258 (t : Matrix κ ι ℤ) : matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 A.F) t) = matrixMatrixDef_262 A.F t := by
  ext i j
  simp [matrixLinearDef_18, matrixMatrixDef_262]

theorem matrix_eq_lem_38 [DecidableEq ι] (X : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.CoreArithmeticNs16) X = X := by
  have e := A.B.matrix_eq_fld_2 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matrixMatrixDef_262 (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    CoreArithmeticNs170.Sub.matrix_eq_lem] at e

theorem witt_subspace_eq_of_matrix_lem_98 [DecidableEq ι] {t t' : Matrix ι ι A.CoreArithmeticNs16} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)) = A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
  refine le_antisymm ?_ (A.B.matrix_fld_12 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)))) := by
        rw [← A.B.op_mul, h', matrix_eq_lem_38]
    _ ≤ A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ ((S.map (matrixLinearDef_18 t)).map (matrixLinearDef_18 t'))) := core_arithmetic_le_of_matrix_prime_lem_2 A ℓ t (A.B.matrix_fld_12 ℓ t' _)
    _ = A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1256, h, matrix_lt_lem_148, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_exists_lem_24 (e : ℕ) : ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e = matrixMatrixDef_262 (𝓞 A.F) (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e) := by
  ext i j
  simp only [ConvexMeasureNs2026.matrixDef_328, matrixMatrixDef_262, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_coprime_eq_lem (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e = 1 :=
  ConvexMeasureNs2026.matrix_eq_of_coprime_lem_2 isCoprime_one_left e

theorem witt_subspace_eq_lem_820 (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (Y.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e))) = (A.B.IsPolynomialRingsExistsPred102 ℓ Y).map (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := matrix_coprime_eq_lem e
  rw [matrix_exists_lem_24, matrix_le_lem_258]
  exact Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334.WittSubspaceNs240.witt_subspace_eq_of_matrix_lem_24 A ℓ hr Y

theorem factor_zeros_in_closed_ball (hM : MatrixCoprimeStruct) {s Q : A.CoreArithmeticNs16} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.CoreArithmeticNs16) (w w' : Matrix (Fin e) (Fin e) A.CoreArithmeticNs16),
      u' * u = 1 ∧ w' * w = 1 ∧ ConvexMeasureNs2026.matrixDef_328 Q (-s) e = u' * (ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.CoreArithmeticNs16 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem witt_subspace_eq_of_coprime_lem (hM : MatrixCoprimeStruct) {s Q : A.CoreArithmeticNs16} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 Q (-s) e))) = A.B.op ℓ (ConvexMeasureNs2026.matrixDef_328 Q (-s) e) (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := factor_zeros_in_closed_ball A hM hc e
  rw [hl, matrix_eq_lem_1256, matrix_eq_lem_1256, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    witt_subspace_eq_of_matrix_lem_98 A ℓ (mul_eq_one_comm.1 hu), witt_subspace_eq_lem_820, witt_subspace_eq_of_matrix_lem_98 A ℓ hw,
    ← A.B.matrix_eq_fld_2, ← matrix_exists_lem_24, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem witt_subspace_eq_of_prime_coprime_lem (hM : MatrixCoprimeStruct) (hL : MatrixStruct70 A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.IsStable q n) {s Q : A.CoreArithmeticNs16} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.primePrimeDef_26 q (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 Q (-s) e))) n = A.B.primePrimeDef_26 q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := factor_zeros_in_closed_ball A hM hc e
  obtain ⟨r, hr⟩ := matrix_coprime_eq_lem e
  rw [hl, matrix_eq_lem_1256, matrix_eq_lem_1256, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    hL.matrix_eq_fld q u' u _ n (mul_eq_one_comm.1 hu) hn, CoreArithmeticNs2482.primePrimeDef_26, witt_subspace_eq_lem_820,
    Closed2.convex_measure_eq_of_matrix_lem_16 hr (A.B.prop_fld_224 q _).1 n.pt.2, ← CoreArithmeticNs2482.primePrimeDef_26, hL.matrix_eq_fld q w w' S n hw hn]


omit [Fintype ι] in
theorem matrix_eq_lem_750 [DecidableEq ι] (c : ℤ) :
    matrixMatrixDef_262 (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.CoreArithmeticNs16) • (1 : Matrix ι ι A.CoreArithmeticNs16) := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_34 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoreArithmeticNs16} {r : Matrix (Fin e) (Fin (e + 1)) A.CoreArithmeticNs16} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.CoreArithmeticNs16) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (matrixLinearDef_18 l)).map (matrixLinearDef_18 r) = S := by
  have hu : IsUnit ((((Q : A.CoreArithmeticNs16) ^ e : A.CoreArithmeticNs16) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1256, hr, matrix_eq_lem_226, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hu, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_inj_lem_78 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoreArithmeticNs16} {r : Matrix (Fin e) (Fin (e + 1)) A.CoreArithmeticNs16}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.CoreArithmeticNs16) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (matrixLinearDef_18 l) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.CoreArithmeticNs16) ^ e : A.CoreArithmeticNs16) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← matrix_eq_lem_1256, hr, matrix_eq_lem_226,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 hu, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem padic_val_eq_of_matrix_coprime_lem (hM : MatrixCoprimeStruct) {s : A.CoreArithmeticNs16} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.CoreArithmeticNs16)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoreArithmeticNs16} (hr : r * ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e = (Q : A.CoreArithmeticNs16) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.primeMatrixPrimeDef ℓ r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := WittSubspaceNs236.witt_subspace_eq_of_matrix_lem_128 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (core_arithmetic_eq_lem_7866 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem, show matrixMatrixDef_262 A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, CoreArithmeticNs170.Sub.matrix_eq_lem] at hk
  rw [CoreArithmeticNs2482.primeMatrixPrimeDef, witt_subspace_eq_of_matrix_lem_34 A hQ hr, witt_subspace_eq_of_coprime_lem A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.CoreArithmeticNs16) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.CoreArithmeticNs16) by push_cast; rfl, ← matrix_eq_lem_750, A.B.matrix_eq_fld_2,
    A.B.coeffAbsSumDef ℓ _ (A.B.prop_fld_224 ℓ S).1.1 _ hq]
  exact hk

def IsPadicValLogPrimeLtPred (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem padic_val_log_sum_mem_lem {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ IsPadicValLogPrimeLtPred Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (padic_val_has_sum_log_eq_lem ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem log_le_lem_32 {s : A.CoreArithmeticNs16} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.CoreArithmeticNs16}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.CoreArithmeticNs16) ^ (e - 1 - a)) : logHeightFinrankDef_2 x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_step_hyp_9322) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.CoreArithmeticNs16) ^ (e - 1 - a) : A.CoreArithmeticNs16) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc logHeightFinrankDef_2 x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem card_le_lem_916 (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 S ≤ Fintype.card ι := by
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : S ≤ ⊤)
  rwa [ConvexMeasureNs826.card_eq_lem_38, A.mass_2, mul_one] at h

end WittSubspaceNs206

open WittSubspaceNs206 in
theorem witt_subspace_eq_lem_2670 : WittSubspaceNs206 := by
  intro hM hD A q n s Q e S h_step_hyp_49114 hn hQ hc hs hS
  obtain ⟨r, hr, h_step_hyp_1538⟩ := hD A.CoreArithmeticNs16 s (Q : A.CoreArithmeticNs16) e
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_hyp_9322)
  obtain ⟨-, K⟩ := h_step_hyp_49114.2 r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e))) _ (IsPadicValLogPrimeLtPred Q)
    (CoreArithmeticNs170.ConvexMeasureNs104.map _ hS) hc0 fun k i => log_le_lem_32 A hQ hs (h_step_hyp_1538 k i)
  have hsum : ∑ ℓ ∈ IsPadicValLogPrimeLtPred Q, Real.log ℓ *
      (A.B.primeMatrixPrimeDef ℓ r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e)))).toReal = e * Real.log Q * ConvexMeasureNs826.matrixLinearDef_900 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.primeMatrixPrimeDef ℓ r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := fun ℓ => by
      rw [padic_val_eq_of_matrix_coprime_lem A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, padic_val_log_sum_mem_lem hQ]
  rw [core_arithmetic_eq_of_inj_lem_78 A hQ hr, witt_subspace_eq_of_matrix_lem_34 A hQ hr, (Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56.core_arithmetic_eq_lem_13562 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold logPrimeDef_4 finrankLogDef_12
  rw [witt_subspace_eq_of_prime_coprime_lem A hM h_step_hyp_49114.1 hn hc]
  have hlg := card_le_lem_916 A S
  rw [Fintype.card_fin] at hlg
  have h_eq_hyp_3330 := ConvexMeasureNs826.matrix_le_lem_220 S
  have hσ : 0 ≤ idealFinrankLogDef A.F := by unfold idealFinrankLogDef; positivity
  have diff_on_diff_exists_lem_8 := Real.log_nonneg h_step_hyp_9322
  have hmid : ConvexMeasureNs826.matrixLinearDef_900 S * Real.log Q ≤ e * Real.log Q * ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : ConvexMeasureNs826.matrixLinearDef_900 S = 0 := le_antisymm (by simpa using hlg) h_eq_hyp_3330
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : ConvexMeasureNs826.matrixLinearDef_900 S * idealFinrankLogDef A.F ≤ e * idealFinrankLogDef A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
