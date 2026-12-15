import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.CoreArithmetic.CoreArithmeticNs288LogAbsLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement Arithmetic2.V.SharpForm CoreArithmeticNs288

namespace CoreArithmeticNs1228

theorem core_arithmetic_le_lem_3960 {a b L : ℕ} (hb : b + 2 ≤ size L) : abelian_heights_le_lem_190 a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [abelian_heights_le_lem_190]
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

theorem core_arithmetic_le_lem_2330 {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact core_arithmetic_le_lem_2330 hf m (hf b L hb)

theorem core_arithmetic_le_lem_2364 (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end CoreArithmeticNs1228

open CoreArithmeticNs1228 in
theorem core_arithmetic_exists_lem_822 : PolynomialRingsNs1842.CoreArithmeticNs1228 := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((abelian_heights_le_lem_190 (g + 1))^[K])^[(2 * (abelian_heights_le_lem_190 (g + 1))^[K] ((abelian_heights_le_lem_190 (g + 1))^[K] g) + 1) *
    (abelian_heights_le_lem_190 (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_630 : ∀ b L, b + 2 ≤ size L → abelian_heights_le_lem_190 (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact core_arithmetic_le_lem_3960 hb
  have h_step_hyp_61118 : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := core_arithmetic_le_lem_2364 g
  have hP : (abelian_heights_le_lem_190 (g + 1))^[K + K] g ≤ tower 2 (g + (K + K) * s) := by
    have := core_arithmetic_le_lem_2330 core_arithmetic_exists_lem_630 (K + K) hg0
    exact (by omega : (abelian_heights_le_lem_190 (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (abelian_heights_le_lem_190 (g + 1))^[K] g ≤ tower 2 (g + (K + K) * s) := by
    have := core_arithmetic_le_lem_2330 core_arithmetic_exists_lem_630 K hg0
    exact (by omega : (abelian_heights_le_lem_190 (g + 1))^[K] g ≤ size (g + K * s)).trans (abs_eq_lem_236 2 (by omega))
  generalize (abelian_heights_le_lem_190 (g + 1))^[K + K] g = P at hP ⊢
  generalize (abelian_heights_le_lem_190 (g + 1))^[K] g = Q at hQ ⊢
  have h3 := core_arithmetic_le_lem_2330 core_arithmetic_exists_lem_630 (K * ((2 * P + 1) * Q)) hg0
  have h_eq_hyp_7050 : P + P ≤ tower 2 (g + (K + K) * s + 1) := core_arithmetic_le_lem_3702 hP hP (by omega) (by omega)
  have h_ne_zero_hyp_630 : 2 * P + 1 ≤ tower 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact core_arithmetic_le_lem_4742 h_eq_hyp_7050 (by omega)
  have hN : (2 * P + 1) * Q ≤ tower 2 (g + (K + K) * s + 3) := core_arithmetic_le_lem_2742 h_ne_zero_hyp_630 hQ (by omega) (by omega)
  have hD : K * s ≤ tower 2 (g + (K + K) * s) := core_arithmetic_le_lem_5356 (by omega)
  have h_eq_hyp_3928 : K * ((2 * P + 1) * Q) * s ≤ tower 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact core_arithmetic_le_lem_2742 hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ tower 2 (10 ^ 24 * (g + 2) ^ 2) :=
    core_arithmetic_le_lem_3702 (core_arithmetic_le_lem_5356 (Nat.le_add_right g ((K + K) * s))) h_eq_hyp_3928 (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (abs_eq_lem_236 2 h4))

end Arithmetic2.PolynomialRingsNs1842
