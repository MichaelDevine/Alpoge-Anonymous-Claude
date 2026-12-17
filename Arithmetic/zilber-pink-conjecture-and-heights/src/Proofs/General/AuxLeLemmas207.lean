module
public import Proofs.NumberField.NumberFieldFinsetSumDefs
import Proofs.Finset.LogFinsetLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs617
open aux_sym_9833

theorem aux_le_lem_5637 {T β Λ : ℝ} {a cH aH c : ℕ} (h_step_49552 : 100 ≤ T) (h_step_49283 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (h_step_52633 : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (h_step_8279 : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_10953 : 1 ≤ β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : 1 ≤ β * T := by nlinarith
  have h_step_17555 : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ aux_sym_9572 hm).trans h_step_49283
  have h_step_31216 : T ≤ T ^ a := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_831 : β * T ^ a ≤ (β * T) ^ a := AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by omega)
  have h_step_5332 : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le h_step_10953 (aux_sym_9572.trans h_step_31216)
  have h_step_325 : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_step_52633]; ring_nf
  have h_step_34199 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(h_step_31216.trans (le_mul_of_one_le_left (by positivity) h_step_10953)).trans (le_self_pow₀ h_step_5332 (by omega)),
    by rw [one_div]; exact inv_anti₀ aux_sym_4786 h_step_31216, ?_, ?_, h_step_325⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (h_step_17555 _ h_step_8279)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_step_45884 hc
      _ ≤ Λ := hΛ

theorem aux_le_lem_8324 {T β Λ G e : ℝ} {aux_sym_2428 aux_sym_4684 c : ℕ} (h_step_49552 : 100 ≤ T) (h_step_49283 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (h_step_52205 : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * aux_sym_2428))⁻¹)
    (h_step_12493 : 20 ≤ aux_sym_4684) (hc : 20 * (aux_sym_4684 + 20 * aux_sym_2428) ≤ c) (h_step_8279 : 4 * (20 * aux_sym_2428 + 20) ≤ c) (h_step_10688 : 1 ≤ aux_sym_2428) :
    T ^ 20 ≤ max G ((β * T) ^ aux_sym_4684) ∧ (T ^ (20 * aux_sym_2428))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * aux_sym_2428))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ aux_sym_4684) / (T ^ (20 * aux_sym_2428))⁻¹) ^ 20 ≤ Λ := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_10953 : 1 ≤ β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : 1 ≤ β * T := by nlinarith
  have h_step_25568 : 0 < T ^ 20 := by positivity
  have h_step_45494 : T ^ 20 ≤ T ^ (20 * aux_sym_2428) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ h_step_25568 h_step_45494, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
      _ ≤ (β * T) ^ aux_sym_4684 := pow_le_pow_right₀ h_step_45884 h_step_12493
  · have h : ((T ^ (20 * aux_sym_2428))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * aux_sym_2428 + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ aux_sym_9572 h_step_8279).trans h_step_49283)
  · rcases le_total G ((β * T) ^ aux_sym_4684) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * aux_sym_2428) ≤ (β * T) ^ (20 * aux_sym_2428) := by
        gcongr; exact le_mul_of_one_le_left aux_sym_4786.le h_step_10953
      calc ((β * T) ^ aux_sym_4684 * T ^ (20 * aux_sym_2428)) ^ 20 ≤ ((β * T) ^ aux_sym_4684 * (β * T) ^ (20 * aux_sym_2428)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (aux_sym_4684 + 20 * aux_sym_2428)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_step_45884 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ h_step_52205
      have h_step_41509 : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_step_41509 he0 hee) 20

end aux_sym_9833.Field.AuxNs305.AuxNs617
