import Proofs.NumberField.NumberFieldMvpolyMatrix124

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
theorem aux_sym_373 {d c m : ℕ} {R h u : ℝ} (aux_sym_7579 : 0 ≤ R) (a : ((d : ℝ) + 2) ^ m * (R + 1) < h * d) (m1 : c + 1 ≤ m)
    (b : u ≤ ((d : ℝ) + 2) ^ c * (R + 1)) : 1 ≤ h ∧ u / h ≤ (1 / 2) ^ (m - (c + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' m1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h0 : 0 < h := by_contra fun z => (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 z) d0).not_gt
    ((by positivity : (0 : ℝ) < (d + 2) ^ (n + (c + 1)) * (R + 1)).trans a)
  have aux_sym_4170 : 1 ≤ ((d : ℝ) + 2) ^ c * (R + 1) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have e : ((d : ℝ) + 2) ^ (n + (c + 1)) * (R + 1) = (d + 2) ^ n * ((d + 2) ^ c * (R + 1)) * (d + 2) := by ring
  rw [e] at a
  generalize ((d : ℝ) + 2) ^ c * (R + 1) = W at a b aux_sym_4170
  have k : ((d : ℝ) + 2) ^ n * W < h := lt_of_mul_lt_mul_right (a.trans_le (mul_le_mul_of_nonneg_left (by linarith) h0.le)) (by linarith)
  have aux_sym_5555 : (2 : ℝ) ^ n * W ≤ h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two (by linarith) n) (by linarith)).trans k.le
  refine ⟨(one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) aux_sym_4170).trans aux_sym_5555, ?_⟩
  rw [Nat.add_sub_cancel, _root_.one_div_pow, div_le_div_iff₀ h0 (by positivity), one_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans aux_sym_5555

end aux_sym_6671.Z.aux_sym_1601
