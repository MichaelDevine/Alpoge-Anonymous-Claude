import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.General.AuxLeLemmas76

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 aux_sym_5167.V.AuxNs1303 AuxNs535

namespace AuxNs2200

theorem aux_le_lem_6072 {a b L : ℕ} (hb : b + 2 ≤ size L) : aux_sym_1741 a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [aux_sym_1741]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem aux_sym_3857 {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact aux_sym_3857 hf m (hf b L hb)

theorem aux_le_lem_3563 (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end AuxNs2200

open AuxNs2200 in
theorem aux_lem_19689 : AuxNs5494.AuxNs2200 := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((aux_sym_1741 (g + 1))^[K])^[(2 * (aux_sym_1741 (g + 1))^[K] ((aux_sym_1741 (g + 1))^[K] g) + 1) *
    (aux_sym_1741 (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have aux_sym_5024 : ∀ b L, b + 2 ≤ size L → aux_sym_1741 (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact aux_le_lem_6072 hb
  have h_step_54074 : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := aux_le_lem_3563 g
  have hP : (aux_sym_1741 (g + 1))^[K + K] g ≤ aux_sym_8097 2 (g + (K + K) * s) := by
    have := aux_sym_3857 aux_sym_5024 (K + K) hg0
    exact (by omega : (aux_sym_1741 (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (aux_sym_1741 (g + 1))^[K] g ≤ aux_sym_8097 2 (g + (K + K) * s) := by
    have := aux_sym_3857 aux_sym_5024 K hg0
    exact (by omega : (aux_sym_1741 (g + 1))^[K] g ≤ size (g + K * s)).trans (aux_le_lem_1455 2 (by omega))
  generalize (aux_sym_1741 (g + 1))^[K + K] g = P at hP ⊢
  generalize (aux_sym_1741 (g + 1))^[K] g = Q at hQ ⊢
  have h3 := aux_sym_3857 aux_sym_5024 (K * ((2 * P + 1) * Q)) hg0
  have h_step_40482 : P + P ≤ aux_sym_8097 2 (g + (K + K) * s + 1) := aux_le_lem_5650 hP hP (by omega) (by omega)
  have h_step_18055 : 2 * P + 1 ≤ aux_sym_8097 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact aux_le_lem_7339 h_step_40482 (by omega)
  have hN : (2 * P + 1) * Q ≤ aux_sym_8097 2 (g + (K + K) * s + 3) := aux_le_lem_4157 h_step_18055 hQ (by omega) (by omega)
  have hD : K * s ≤ aux_sym_8097 2 (g + (K + K) * s) := aux_le_lem_8338 (by omega)
  have h_step_22190 : K * ((2 * P + 1) * Q) * s ≤ aux_sym_8097 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact aux_le_lem_4157 hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ aux_sym_8097 2 (10 ^ 24 * (g + 2) ^ 2) :=
    aux_le_lem_5650 (aux_le_lem_8338 (Nat.le_add_right g ((K + K) * s))) h_step_22190 (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (aux_le_lem_1455 2 h4))

end aux_sym_5167.AuxNs5494
