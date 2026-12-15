module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNs2402

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J WittSubspaceNs754 : Type} [Fintype J] [Fintype WittSubspaceNs754]

lemma core_arithmetic_eq_lem_16060 : card (combinatoricsGraphDef_198 x) = 2 * (x + 2) := by simp
lemma core_arithmetic_le_lem_3618 : card (MatrixLinearNs2044 x) = 3 * x + 7 := by simp; omega
lemma card_le_lem_1172 (h : 3 * x + 7 ≤ w) : card (MatrixLinearNs192 x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma core_arithmetic_le_lem_2788 : card (PolynomialRingsNs1658 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_le_lem_1148 (hN : card J ≤ N) : card (CoreArithmeticNs2402 J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma core_arithmetic_le_lem_222 (hN : card J ≤ N) : card (combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (combinatoricsGraphDef_322 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, core_arithmetic_eq_lem_16060]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma core_arithmetic_le_lem_4530 (hN : card J ≤ N) : card (CombinatoricsGraphNs80 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := core_arithmetic_le_lem_222 (x := x) hN
  have : card (Option (PolynomialRingsNs1248 x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma core_arithmetic_le_lem_6322 : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma core_arithmetic_le_lem_3948 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (CombinatoricsGraphNs6 J x w) + card (MatrixLinearNs2 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_le_lem_1172 h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 core_arithmetic_le_lem_6322)))
    (core_arithmetic_le_lem_2788 (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_le_lem_1148 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 core_arithmetic_le_lem_6322)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (core_arithmetic_le_lem_222 (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := combinatoricsGraphDef_198 x × _), Fintype.card_prod J, Fintype.card_sum (α := MatrixLinearNs192 x w),
    Fintype.card_prod Bool (CoreArithmeticNs2402 J x), Fintype.card_prod (combinatoricsGraphDef_198 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma core_arithmetic_le_lem_2198 (hN : card J ≤ N) (hT : card WittSubspaceNs754 ≤ τ) : card (MatrixLinearNs1586 J WittSubspaceNs754 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ WittSubspaceNs754) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (core_arithmetic_le_lem_6322 (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (MatrixLinearNs2044 x) ≤ 4 * (x + 2) ^ 2 by
    have := core_arithmetic_le_lem_6322 (x := x); rw [core_arithmetic_le_lem_3618]; omega)) t
  have a3 := Nat.mul_le_mul (core_arithmetic_le_lem_222 (x := x) hN) t
  have polynomial_rings_le_lem_1128 := Nat.mul_le_mul ((card_le_lem_1148 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 core_arithmetic_le_lem_6322))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := combinatoricsGraphDef_198 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (MatrixLinearNs2044 x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma matrix_linear_le_lem_2 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × CoreArithmeticNs2402 J x) + (card (Bool × CoreArithmeticNs2402 J x) +
    (card J * (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) + card (combinatoricsGraphDef_198 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := core_arithmetic_le_lem_6322 (x := x)
  have a1 : s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_le_lem_1172 h; have := core_arithmetic_le_lem_2788 (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_le_lem_1148 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, core_arithmetic_eq_lem_16060]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma exp_norm_le_of_coeff_deg_lem (hN : card J ≤ N) : card J * (2 * s) + card (combinatoricsGraphDef_198 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (combinatoricsGraphDef_198 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := core_arithmetic_le_lem_6322 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [core_arithmetic_eq_lem_16060]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
