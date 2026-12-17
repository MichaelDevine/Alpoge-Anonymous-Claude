module

public import Proofs.Polynomial.PolyMatrixLog2
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolyMatrixEq20

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem sum_eq_lem_605 {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.aux_sym_10325 = (1 - 1 / (k : ℝ)) * ∑ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) -
      (1 - 1 / (2 * k : ℝ)) * aux_sym_2804 ((F.E.aux_sym_228.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) ^ 2 + 1 / 2 * ∑ v, aux_sym_2804 (F.aux_sym_9445 v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have h_step_10213 : (F.E.aux_sym_5734 : ℝ) = k * F.aux_sym_7579 := by
    have h : F.E.aux_sym_5734 = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.aux_sym_3438]
  have h_step_27897 : ∀ v, (F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_181 = ∑ v, (F.E.z v).aux_sym_181 :=
    fun v => F.E.sum_eq_lem_765 (by simp)
  have hmp : (F.E.aux_sym_228.aux_sym_347 p).aux_sym_181 = ∑ v, (F.E.z v).aux_sym_181 := F.E.sum_eq_lem_765 hp
  have h_step_14260 : ∀ (x : A.M.F) (c : ℝ),
      aux_sym_2804 (x.aux_sym_366 c) ^ 2 = aux_sym_2804 x ^ 2 + 2 * c * x.aux_sym_181 + c ^ 2 * aux_sym_4249.aux_sym_127 (A.M.Sub Unit) := by
    intro x c
    rw [← aux_sym_2604, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_11344, aux_sym_2604]
    ring
  have h_step_26860 : F.E.aux_sym_228.auxDef_7978 F.E.aux_sym_228 = aux_sym_2804 (F.E.aux_sym_228.aux_sym_347 p) ^ 2 := aux_sym_10033.AuxStruct209.aux_eq_lem_7502 _ hp
  have h1 : ∑ v, aux_sym_6129 (F.aux_sym_9445 v) ((F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)).aux_sym_366 F.E.aux_sym_5734) =
      ∑ v, aux_sym_6129 (F.E.z v) (F.E.aux_sym_228.aux_sym_347 ((F.node v : ℚ), 1)) + (F.E.aux_sym_5734 : ℝ) * ∑ v, (F.E.z v).aux_sym_181 +
        k * (F.aux_sym_7579 * (∑ v, (F.E.z v).aux_sym_181 + F.E.aux_sym_5734 * aux_sym_4249.aux_sym_127 (A.M.Sub Unit))) := by
    simp only [aux_sym_9445, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_11344, h_step_27897,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, aux_sym_2804 (F.aux_sym_9445 v) ^ 2 = ∑ v, aux_sym_2804 (F.E.z v) ^ 2 + 2 * F.aux_sym_7579 * ∑ v, (F.E.z v).aux_sym_181 +
      k * ((F.aux_sym_7579 : ℝ) ^ 2 * aux_sym_4249.aux_sym_127 (A.M.Sub Unit)) := by
    simp only [aux_sym_9445, h_step_14260, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h_step_14260 (F.E.aux_sym_228.aux_sym_347 p) F.E.aux_sym_5734
  rw [hmp] at h3
  rw [h1, h2, h3, aux_sym_10325, h_step_26860, h_step_10213]
  field_simp
  ring

end AuxNs5834

end aux_sym_10207.aux_sym_4778
