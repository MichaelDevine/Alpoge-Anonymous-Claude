import Proofs.CoreArithmetic.WittSubspaceNs334
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEq
import Proofs.WittSubspace.CoreArithmeticNs56WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs56CoreArithmeticEqPart2
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEqPart2
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs744
open Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

theorem witt_subspace_le_lem_802 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem witt_subspace_le_lem_202 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (ConvexMeasureNs2026.IsMatrixLtPred16 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold ConvexMeasureNs2026.IsMatrixLtPred16
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := witt_subspace_le_lem_802 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem witt_subspace_le_lem_64 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (ConvexMeasureNs2026.IsMatrixLePred20 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold ConvexMeasureNs2026.IsMatrixLePred20
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := witt_subspace_le_lem_802 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : ConvexMeasureReductionNs) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (s * t) = matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrix_eq_lem_750 [DecidableEq ι] (q : ℤ) : matrixMatrixDef_262 A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem witt_subspace_eq_of_matrix_lem_34 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matrixMatrixDef_262 A.F l)).map (matrixMatrixDef_262 A.F t) = S := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_312, h, matrix_eq_lem_750,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_inj_lem_78 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F l) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← matrix_eq_lem_312, h, matrix_eq_lem_750,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem witt_subspace_le_of_matrix_lem_38 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matrixMatrixDef_262 A.F l) ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← CoreArithmeticNs2648.core_arithmetic_eq_of_matrix_lem_658, ← matrix_eq_lem_312, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matrixMatrixDef_262 A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
  exact le_top

theorem padic_val_le_of_matrix_prime_lem [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l))) :
    padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 S ≤ (A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l))).toReal := by
  have coeff_ne_zero_of_val_lem : A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have polynomial_rings_eq_lem_5442 : (S.map (matrixMatrixDef_262 A.F l)).map (matrixMatrixDef_262 A.F s) = S := by
    simpa using witt_subspace_eq_of_matrix_lem_34 A one_ne_zero (by rw [hs, one_smul]) S
  have e := core_arithmetic_eq_lem_11914 core_arithmetic_eq_lem_7866 A ℓ t (q • s) (S.map (matrixMatrixDef_262 A.F l)) (witt_subspace_le_of_matrix_lem_38 A h hs S)
  rw [e, witt_subspace_eq_lem_2486 core_arithmetic_eq_lem_7866 A ℓ q s _ hq, polynomial_rings_eq_lem_5442] at coeff_ne_zero_of_val_lem ⊢
  rw [ENNReal.toReal_add (fun h' => coeff_ne_zero_of_val_lem (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_abs_le_of_matrix_lem [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l))) :
    ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(q : ℝ)| ≤ A.B.tau_2 t (S.map (matrixMatrixDef_262 A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ t (S.map (matrixMatrixDef_262 A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((padic_val_has_sum_log_eq_lem q).mul_left (ConvexMeasureNs826.matrixLinearDef_900 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padic_val_le_of_matrix_prime_lem A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem witt_subspace_le_lem_514 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem tot_deg_le_of_mvpoly_poly_lem_164 (h_step_hyp_54660 : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) :
    A.dg.deg (S.map (matrixMatrixDef_262 A.F l)) ≤ A.dg.deg S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (c.natAbs : ℝ) + 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  have hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F l)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_step_hyp_54660 A t (S.map (matrixMatrixDef_262 A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [core_arithmetic_eq_of_inj_lem_78 A hq h, witt_subspace_eq_of_matrix_lem_34 A hq h, (core_arithmetic_eq_lem_13562 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_abs_le_of_matrix_lem A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := witt_subspace_le_lem_514 e (L := ConvexMeasureNs826.matrixLinearDef_900 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 S ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end WittSubspaceNs744

open WittSubspaceNs744 in
theorem witt_subspace_eq_lem_3530 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoprimeLePred := by
  intro h_step_hyp_54660 A p e S hcop hS
  obtain ⟨s, hs⟩ := ConvexMeasureNs2026.matrix_eq_of_coprime_lem_2 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := tot_deg_le_of_mvpoly_poly_lem_164 A h_step_hyp_54660 hc hs (ConvexMeasureNs2026.matrix_abs_exists_lem_28 _ _ e)
      (witt_subspace_le_lem_202 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := tot_deg_le_of_mvpoly_poly_lem_164 A h_step_hyp_54660 hc hs (ConvexMeasureNs2026.matrix_abs_exists_lem _ _ e)
      (witt_subspace_le_lem_64 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
