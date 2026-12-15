import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442Part2
import Proofs.WittSubspace.WittSubspaceNs334MatrixEq1346Part2
import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart7
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog

section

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
theorem matrix_eq_lem_1256 (s : Matrix μ κ A.CoreArithmeticNs16) (t : Matrix κ ι A.CoreArithmeticNs16) : matrixLinearDef_18 (s * t) =
    matrixLinearDef_18 s * matrixLinearDef_18 t :=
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

theorem matrix_eq_lem_38 [DecidableEq ι] (X : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.CoreArithmeticNs16) X = X := by
  have e := A.B.matrix_eq_fld_2 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matrixMatrixDef_262 (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    CoreArithmeticNs170.Sub.matrix_eq_lem] at e

theorem witt_subspace_eq_of_matrix_lem_98 [DecidableEq ι] {t t' : Matrix ι ι A.CoreArithmeticNs16} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)) = A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
  refine le_antisymm ?_ (A.B.matrix_fld_12 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 t)))) := by
        rw [← A.B.op_mul, h', matrix_eq_lem_38]
    _ ≤ A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ ((S.map (matrixLinearDef_18 t)).map (matrixLinearDef_18 t'))) :=
        core_arithmetic_le_of_matrix_prime_lem_2 A ℓ t (A.B.matrix_fld_12 ℓ t' _)
    _ = A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1256, h, matrix_lt_lem_148, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_exists_lem_24 (e : ℕ) : ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e =
    matrixMatrixDef_262 (𝓞 A.F) (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e) := by
  ext i j
  simp only [ConvexMeasureNs2026.matrixDef_328, matrixMatrixDef_262, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_coprime_eq_lem (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e = 1 :=
  ConvexMeasureNs2026.matrix_eq_of_coprime_lem_2 isCoprime_one_left e

theorem witt_subspace_eq_lem_820 (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (Y.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e))) =
        (A.B.IsPolynomialRingsExistsPred102 ℓ Y).map (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := matrix_coprime_eq_lem e
  rw [matrix_exists_lem_24, matrix_le_lem_258]
  exact Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334.WittSubspaceNs240.witt_subspace_eq_of_matrix_lem_24 A ℓ hr Y

theorem factor_zeros_in_closed_ball (hM : MatrixCoprimeStruct) {s Q : A.CoreArithmeticNs16} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.CoreArithmeticNs16) (w w' : Matrix (Fin e) (Fin e) A.CoreArithmeticNs16),
      u' * u = 1 ∧ w' * w = 1 ∧ ConvexMeasureNs2026.matrixDef_328 Q (-s) e = u' * (ConvexMeasureNs2026.matrixDef_328 (1 : A.CoreArithmeticNs16) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.CoreArithmeticNs16 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem witt_subspace_eq_of_coprime_lem (hM : MatrixCoprimeStruct) {s Q : A.CoreArithmeticNs16} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 Q (-s) e))) =
        A.B.op ℓ (ConvexMeasureNs2026.matrixDef_328 Q (-s) e) (A.B.IsPolynomialRingsExistsPred102 ℓ S) := by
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
    Closed2.convex_measure_eq_of_matrix_lem_16 hr (A.B.prop_fld_224 q _).1 n.pt.2, ← CoreArithmeticNs2482.primePrimeDef_26,
        hL.matrix_eq_fld q w w' S n hw hn]

omit [Fintype ι] in
theorem matrix_eq_lem_750 [DecidableEq ι] (c : ℤ) :
    matrixMatrixDef_262 (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.CoreArithmeticNs16) • (1 : Matrix ι ι A.CoreArithmeticNs16) := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_34 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoreArithmeticNs16}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoreArithmeticNs16} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.CoreArithmeticNs16) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (matrixLinearDef_18 l)).map (matrixLinearDef_18 r) = S := by
  have hu : IsUnit ((((Q : A.CoreArithmeticNs16) ^ e : A.CoreArithmeticNs16) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1256, hr, matrix_eq_lem_226, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hu,
      CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_inj_lem_78 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.CoreArithmeticNs16}
    {r : Matrix (Fin e) (Fin (e + 1)) A.CoreArithmeticNs16}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.CoreArithmeticNs16) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (matrixLinearDef_18 l) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.CoreArithmeticNs16) ^ e : A.CoreArithmeticNs16) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← matrix_eq_lem_1256, hr, matrix_eq_lem_226,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 hu, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem padic_val_eq_of_matrix_coprime_lem (hM : MatrixCoprimeStruct) {s : A.CoreArithmeticNs16} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.CoreArithmeticNs16)) {e : ℕ}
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
    show ((Q : A.CoreArithmeticNs16) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.CoreArithmeticNs16) by
      push_cast; rfl, ← matrix_eq_lem_750, A.B.matrix_eq_fld_2,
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
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.CoreArithmeticNs16) ^ (e - 1 - a)) : logHeightFinrankDef_2 x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_step_hyp_9322) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.CoreArithmeticNs16) ^ (e - 1 - a) : A.CoreArithmeticNs16) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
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
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_hyp_9322)
  obtain ⟨-, K⟩ := h_step_hyp_49114.2 r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e))) _ (IsPadicValLogPrimeLtPred Q)
    (CoreArithmeticNs170.ConvexMeasureNs104.map _ hS) hc0 fun k i => log_le_lem_32 A hQ hs (h_step_hyp_1538 k i)
  have hsum : ∑ ℓ ∈ IsPadicValLogPrimeLtPred Q, Real.log ℓ *
      (A.B.primeMatrixPrimeDef ℓ r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e)))).toReal =
          e * Real.log Q * ConvexMeasureNs826.matrixLinearDef_900 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.primeMatrixPrimeDef ℓ r (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := fun ℓ => by
      rw [padic_val_eq_of_matrix_coprime_lem A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, padic_val_log_sum_mem_lem hQ]
  rw [core_arithmetic_eq_of_inj_lem_78 A hQ hr, witt_subspace_eq_of_matrix_lem_34 A hQ hr,
      (Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56.core_arithmetic_eq_lem_13562 A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold logPrimeDef_4 finrankLogDef_12
  rw [witt_subspace_eq_of_prime_coprime_lem A hM h_step_hyp_49114.1 hn hc]
  have hlg := card_le_lem_916 A S
  rw [Fintype.card_fin] at hlg
  have h_eq_hyp_3330 := ConvexMeasureNs826.matrix_le_lem_220 S
  have hσ : 0 ≤ idealFinrankLogDef A.F := by unfold idealFinrankLogDef; positivity
  have diff_on_diff_exists_lem_8 := Real.log_nonneg h_step_hyp_9322
  have hmid : ConvexMeasureNs826.matrixLinearDef_900 S * Real.log Q ≤ e * Real.log Q * ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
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

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem matrix_eq_lem_1198 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem core_arithmetic_eq_of_matrix_lem_816 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem core_arithmetic_prop_of_sum_lem_88 {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    ConvexMeasureNs2026.matrixDef_770 (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • ConvexMeasureNs2026.artinGaloisDef_50 R e i := by
  ext x c
  simp [ConvexMeasureNs2026.matrixDef_770, ConvexMeasureNs2026.artinGaloisDef_50, Matrix.sum_apply, Fin.val_inj]

private theorem core_arithmetic_le_lem_5976 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V).map (ConvexMeasureNs2026.artinGaloisDef_50 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (ConvexMeasureNs2026.matrix_linear_iff_lem_502 V x).1 hx i
  convert hx' using 1
  funext k
  simp [matrix_sum_iff_lem_12, ConvexMeasureNs2026.artinGaloisDef_50, Fin.val_inj]

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes)

private theorem core_arithmetic_le_of_matrix_prime_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16)
    {S S' : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem core_arithmetic_le_of_matrix_lem_60 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoreArithmeticNs16) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ S) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o := by
  refine (A.B.matrix_fld_12 ℓ t S).trans ?_
  rw [← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, ← A.B.prop_fld_2220]
  exact (A.B.IsPolynomialRingsExistsPred102 ℓ).mono le_top

private theorem matrix_le_lem_238 (c : A.CoreArithmeticNs16) (V : A.M.Sub Unit) :
    V.map (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (matrixLinearDef_18 (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [matrix_sum_iff_lem_12]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem matrix_le_lem_60 (c : A.CoreArithmeticNs16) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ V :=
  (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (matrix_le_lem_238 A _ _))

private theorem matrix_eq_lem_2798 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ V) = A.B.IsPolynomialRingsExistsPred102 ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) =
      matrixMatrixDef_262 A.CoreArithmeticNs16 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have core_arithmetic_eq_lem_15176 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrix_eq_fld_2, A.B.coeffAbsSumDef ℓ _ (A.B.prop_fld_224 ℓ V).1.1 _ hm0, core_arithmetic_eq_lem_15176, Nat.cast_zero,
    Closed2.convex_measure_mem_lem_46 (A.B.prop_fld_224 ℓ V).1.1]

private theorem matrix_eq_lem_2778 (c d : A.CoreArithmeticNs16) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.CoreArithmeticNs16) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.IsPolynomialRingsExistsPred102 ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.IsPolynomialRingsExistsPred102 ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16)) (A.B.IsPolynomialRingsExistsPred102 ℓ V)) := by
            rw [matrix_eq_lem_2798 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.CoreArithmeticNs16))
        (A.B.IsPolynomialRingsExistsPred102 ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.IsPolynomialRingsExistsPred102 ℓ V) := by
      rw [← core_arithmetic_eq_of_matrix_lem_816, mul_comm, h]

theorem witt_subspace_eq_lem_1694 : IsPrimeLePred6 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.CoreArithmeticNs16 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with IsConvexMeasureExistsPred82
  set g : Matrix (Fin 2) (Fin 2) A.CoreArithmeticNs16 := !![1, (N v : A.CoreArithmeticNs16); 0, 1] with hg
  set MatrixLinearNs730 : Fin e → Matrix Unit (Fin e) A.CoreArithmeticNs16 := fun i => ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 e i * ConvexMeasureNs2026.matrixDef_736 g e with hCf
  have hG : C.E.polynomialRingsDef_1168 e ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => Z j).map
      (ConvexMeasureNs2026.matrixDef_736 (matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))) e) := by
    have h0 : C.E.polynomialRingsDef_1168 e ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (ConvexMeasureNs2026.matrixDef_736 (C.E.g v) e) :=
      iInf_le (fun w => (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (ConvexMeasureNs2026.matrixDef_736 (C.E.g w) e)) v
    rwa [C.E.cast v, C.submoduleZmodDef_2 v, C.convexMeasureDef_462 v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (MatrixLinearNs730 i) (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e)) ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (Z i) := by
    intro i
    refine (A.B.matrix_fld_12 ℓ _ _).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hG).trans ?_))
    have hgn : matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) * g.map (algebraMap A.CoreArithmeticNs16 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (ConvexMeasureNs2026.artinGaloisDef_50 A.CoreArithmeticNs16 e i).map (algebraMap A.CoreArithmeticNs16 A.F) = ConvexMeasureNs2026.artinGaloisDef_50 A.F e i := by
      ext x c
      simp [ConvexMeasureNs2026.artinGaloisDef_50, apply_ite (algebraMap A.CoreArithmeticNs16 A.F)]
    have ht : matrixLinearDef_18 (MatrixLinearNs730 i) * ConvexMeasureNs2026.matrixDef_736 (matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))) e =
        ConvexMeasureNs2026.artinGaloisDef_50 A.F e i := by
      rw [matrixLinearDef_18, Matrix.map_mul, hc, ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174, Matrix.mul_assoc, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, hgn,
          ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem,
        Matrix.mul_one]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact core_arithmetic_le_lem_5976 _ i
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) * MatrixLinearNs730 i := by
    have h1 : ConvexMeasureNs2026.matrixDef_736 !![1, -(N v : A.CoreArithmeticNs16); 0, 1] e * ConvexMeasureNs2026.matrixDef_736 g e = 1 := by
      rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104]
      have : g * !![1, -(N v : A.CoreArithmeticNs16); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
    calc ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e
        = ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e * ConvexMeasureNs2026.matrixDef_736 !![1, -(N v : A.CoreArithmeticNs16); 0, 1] e * ConvexMeasureNs2026.matrixDef_736 g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = ConvexMeasureNs2026.matrixDef_770 (u, (Q : A.CoreArithmeticNs16)) e * ConvexMeasureNs2026.matrixDef_736 g e := by
          rw [ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [core_arithmetic_prop_of_sum_lem_88, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrix_eq_lem_1198]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have abs_eq_lem_1044 : ∀ i : ℕ, ((m ^ i : ℕ) : A.CoreArithmeticNs16) * (u ^ i * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.CoreArithmeticNs16))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))
  rw [A.B.op_mul]
  refine (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (coef i)).trans ?_
  rw [matrix_eq_lem_2778 A ℓ _ _ (hm' i) (abs_eq_lem_1044 i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [core_arithmetic_eq_of_matrix_lem_816, A.B.op_mul]
    refine le_sup_of_le_left ((core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (matrix_le_lem_60 A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.IsPolynomialRingsExistsPred102 ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.CoreArithmeticNs16) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, core_arithmetic_eq_of_matrix_lem_816, A.B.op_mul]
    exact le_sup_of_le_right (core_arithmetic_le_of_matrix_prime_lem_2 A ℓ _ (core_arithmetic_le_of_matrix_lem_60 A ℓ _ _))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
