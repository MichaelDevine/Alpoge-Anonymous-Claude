module

public import Proofs.Matrix.MatrixDetFinsetEq2
public import Proofs.Measure.MeasureMatrixFilterLe2
import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs4796
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub
variable {A : aux_sym_279} (d : AuxNs273 A) {p : ℤ × ℤ}

theorem aux_le_lem_10627 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem log_eq_lem_105 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem aux_lem_29607 (p : ℤ × ℤ) (j : ℕ) :
    matrixDef_16 (aux_sym_8762 (aux_sym_154 p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [aux_sym_8762, aux_sym_154, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem aux_le_lem_4700 (ν : AuxNs3 A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) :
    d.logSumDef_23 ν (aux_sym_4418 (auxDef_4167 p.2 (-p.1) e) S) ≤ d.logSumDef_23 ν S - aux_sym_3844.aux_sym_6360 S * ht p + 2 * aux_sym_9945 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_64 h.symm.neg_right e
  have div := d.aux_le_lem_62 hS h
  rw [← Int.cast_neg, ← aux_eq_lem_938, d.eq_of_matrix_lem_790 hS, d.eq_of_matrix_lem_818 ν hs hS] at div
  linarith

theorem aux_le_lem_8454 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S (aux_sym_8762 p (j + 1)) ≤ j * ht p * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) + 2 * aux_sym_9945 (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast aux_le_lem_10627 h
  have K := d.log_card_le_of_matrix_lem_17 hS (pow_pos pos j) (aux_lem_29607 p j)
  rw [← aux_eq_lem_2212, d.eq_of_matrix_lem_790 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toAuxStruct14 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem aux_lem_7694 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : matrixDef_16 (toAuxStruct14 s R e) 1 := fun i j => by
  rw [toAuxStruct14]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem aux_le_lem_4965 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) (s : ℚ) (e : ℕ) :
    (aux_sym_3244 fun j : Fin e => z.step (R - j)).map (toAuxStruct14 s R e) ≤ auxDef_3996 z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 _ _).2 fun i => aux_sym_9938 fun j => ?_
  rw [toAuxStruct14]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (aux_iff_lem_857 _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact aux_lem_554 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem aux_lem_22631 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : aux_sym_8762 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (matrixDef_321 (b / a) R * toAuxStruct14 (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (matrixDef_321 (b / a) R * toAuxStruct14 (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toAuxStruct14, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      matrixDef_321, toAuxStruct14, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, aux_sym_8762, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem log_le_lem_218 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.AuxNs1526 z)
    (hz : AuxNs2652 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.AuxNs457 S)
    (le : S ≤ aux_sym_3244 fun i : Fin (j + 1) => z.step (R - i)) :
    d.aux_sym_10069 S (aux_sym_8762 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) +
      d.aux_decl_785 (auxDef_3996 z R) (matrixDef_321 (p.2 / p.1) R) (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) + 3 * aux_sym_9945 (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.log_card_le_of_matrix_lem_7 (aux_lem_21374 fin R) hS (t := matrixDef_321 (p.2 / p.1) R) (t' := aux_sym_8762 (aux_sym_154 p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (aux_lem_7694 hs R _)
    ((aux_lem_91 _ le).trans (aux_le_lem_4965 hz _ _))
    (by rw [← aux_lem_22631 ha hb, aux_sym_154, sub_self, matrix_eq_lem]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [log_eq_lem_105 h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← aux_eq_lem_2212, d.eq_of_matrix_lem_790 hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem aux_le_lem_5238 {k : ℕ} (E : AuxNs3693 A k) {v : Fin k} (h : E.aux_sym_9587 v = 1) (e : ℕ) :
    E.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← eq_of_matrix_lem_456, h, matrix_eq_lem_212, aux_sym_9362, Matrix.map_one _ Int.cast_zero Int.cast_one, AuxStruct26.Sub.aux_lem_78]

theorem aux_le_lem_7763 (R : ℕ) : (2 * R : ℕ) * (5 * aux_sym_9945 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : aux_sym_9945 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [aux_sym_9945, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end AuxNs4796
end aux_sym_4249
