import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

namespace Arithmetic2.FixedDegree
open Fintype (card)
open PolynomialRingsValuesNs4 (WittSubspaceNs120)

namespace CoreArithmeticNs854

theorem core_arithmetic_eq_lem_12766 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (WittSubspaceNs120 s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [WittSubspaceNs120, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem core_arithmetic_le_lem_4444 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem abelian_heights_le_lem_614 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end CoreArithmeticNs854

theorem core_arithmetic_le_lem_3480 : CoreArithmeticNs854 := by
  intro s r φ _
  rw [CoreArithmeticNs854.core_arithmetic_eq_lem_12766]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := CoreArithmeticNs854.core_arithmetic_le_lem_4444 (n := s + r) hs
  have h2 := CoreArithmeticNs854.abelian_heights_le_lem_614 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end Arithmetic2.FixedDegree
