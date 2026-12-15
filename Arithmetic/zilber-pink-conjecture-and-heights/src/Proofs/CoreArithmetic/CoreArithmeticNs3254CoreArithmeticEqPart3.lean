module
public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNs2402Part2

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

lemma core_arithmetic_eq_lem_16060 : card (combinatoricsGraphDef_198 x) = 2 * (x + 2) := by
  simp [combinatoricsGraphDef_198]
lemma core_arithmetic_le_lem_3618 : card (MatrixLinearNs2044 x) = 3 * x + 7 := by
  simp [MatrixLinearNs2044, PolynomialRingsNs1248, combinatoricsGraphDef_198]; ring
lemma card_le_lem_1172 (h : 3 * x + 7 ≤ w) : card (MatrixLinearNs192 x w) ≤ 2 * (x + 2) * w := by
  simp [MatrixLinearNs192, MatrixLinearNs2044, PolynomialRingsNs1248, combinatoricsGraphDef_198]
  nlinarith
lemma core_arithmetic_le_lem_2788 : card (PolynomialRingsNs1658 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [PolynomialRingsNs1658, CoreArithmeticNs1946, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma card_le_lem_1148 (hN : card J ≤ N) : card (CoreArithmeticNs2402 J x) ≤ 5 * (x + 2) * N := by
  simp [CoreArithmeticNs2402, combinatoricsGraphDef_198]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma core_arithmetic_le_lem_222 (hN : card J ≤ N) : card (combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [combinatoricsGraphDef_198, combinatoricsGraphDef_322]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma core_arithmetic_le_lem_4530 (hN : card J ≤ N) : card (CombinatoricsGraphNs80 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (CombinatoricsGraphNs80 J x) = (x + 4) * card J + card (combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1)) := by
    simp only [CombinatoricsGraphNs80, PolynomialRingsNs1248, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := core_arithmetic_le_lem_222 (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma core_arithmetic_le_lem_6322 : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma core_arithmetic_le_lem_3948 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (CombinatoricsGraphNs6 J x w) + card (MatrixLinearNs2 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (CombinatoricsGraphNs6 J x w) = card J * (card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w)) + 2 * card (CoreArithmeticNs2402 J x) := by
    simp only [CombinatoricsGraphNs6, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (MatrixLinearNs2 J (Fin (τ + C₁)) x w) =
      card (combinatoricsGraphDef_198 x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (CoreArithmeticNs2402 J x) := by
    simp only [MatrixLinearNs2, ConvexMeasureNs1100, combinatoricsGraphDef_322, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, core_arithmetic_eq_lem_16060]
  have h_finite_hyp_214 := card_le_lem_1148 (x := x) hN
  have linear_recurrence_eq_lem_486 : card J * (card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (card_le_lem_1172 h) core_arithmetic_le_lem_2788)
  have linear_recurrence_eq_lem_500 : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have linear_recurrence_eq_lem_320 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N core_arithmetic_le_lem_6322)
  have linear_recurrence_eq_lem_844 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N core_arithmetic_le_lem_6322) hw
  linarith

lemma core_arithmetic_le_lem_2198 (hN : card J ≤ N) (hT : card WittSubspaceNs754 ≤ τ) : card (MatrixLinearNs1586 J WittSubspaceNs754 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (MatrixLinearNs1586 J WittSubspaceNs754 x) = card J * (2 + card WittSubspaceNs754) + card J * card (MatrixLinearNs2044 x) +
      card (combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1)) + 2 * card (CoreArithmeticNs2402 J x) + 2 * card (CoreArithmeticNs2402 J x) := by
    simp only [MatrixLinearNs1586, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, core_arithmetic_le_lem_3618]
  have hj := core_arithmetic_le_lem_222 (x := x) hN
  have h_finite_hyp_214 := card_le_lem_1148 (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card WittSubspaceNs754) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have log_sum_prod_exists_lem : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have abelian_heights_eq_lem_2914 : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have val_fld_1812 : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N core_arithmetic_le_lem_6322
  nlinarith

lemma matrix_linear_le_lem_2 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × CoreArithmeticNs2402 J x) + (card (Bool × CoreArithmeticNs2402 J x) +
    (card J * (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) + card (combinatoricsGraphDef_198 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × CoreArithmeticNs2402 J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [card_le_lem_1148 (x := x) hN]
  have hi : 200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [card_le_lem_1172 h, core_arithmetic_le_lem_2788 (x := x) (w := w)]
  have ideal_zmod_eventually_lem := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have mvpolyPolyDef_950 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N core_arithmetic_le_lem_6322) hw
  have core_arithmetic_eq_lem_9840 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have prop_fld_68 : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have prop_fld_1064 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N core_arithmetic_le_lem_6322) (Nat.le_add_left w s)
  have h_eq_hyp_8928 : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have h_eq_hyp_8372 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ core_arithmetic_le_lem_6322))
  have matrix_linear_mem_lem_1776 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have matrix_linear_ne_zero_lem_38 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [core_arithmetic_eq_lem_16060]
  linarith

lemma exp_norm_le_of_coeff_deg_lem (hN : card J ≤ N) : card J * (2 * s) + card (combinatoricsGraphDef_198 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (combinatoricsGraphDef_198 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have ideal_zmod_eventually_lem : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have core_arithmetic_eq_lem_9840 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have h_eq_hyp_8372 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ core_arithmetic_le_lem_6322))
  have h_eq_hyp_5620 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have matrix_linear_mem_lem_1776 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have matrix_linear_ne_zero_lem_38 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [core_arithmetic_eq_lem_16060]
  constructor <;> linarith

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
