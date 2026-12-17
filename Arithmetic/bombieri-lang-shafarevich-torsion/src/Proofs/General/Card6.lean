import Proofs.MvPolynomial.MvpolyDetCard

namespace aux_sym_5167.AuxNs1036
open Fintype (card)
open AuxNs3991 (aux_sym_758)

namespace AuxNs1584

theorem card_lem_77 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (aux_sym_758 s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [aux_sym_758, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem aux_le_lem_6850 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem aux_le_lem_5683 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end AuxNs1584

theorem aux_lem_16690 : AuxNs1584 := by
  intro s r φ _
  rw [AuxNs1584.card_lem_77]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := AuxNs1584.aux_le_lem_6850 (n := s + r) hs
  have h2 := AuxNs1584.aux_le_lem_5683 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end aux_sym_5167.AuxNs1036
