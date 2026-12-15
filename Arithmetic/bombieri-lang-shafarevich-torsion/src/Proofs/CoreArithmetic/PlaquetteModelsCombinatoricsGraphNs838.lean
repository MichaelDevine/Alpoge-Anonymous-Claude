module

public import Proofs.CoreArithmetic.PlaquetteModelsArtinGaloisNs846

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace CoreArithmeticNs3426
variable {𝓛 : CoreArithmeticNs1872} {N q s : ℕ}

def CombinatoricsGraphNs838 (𝓛 : CoreArithmeticNs1872) (N : ℕ) : Prop :=
  card 𝓛.coreArithmeticDef_770 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + 1) ≤ N

namespace CombinatoricsGraphNs838
variable (h : CombinatoricsGraphNs838 𝓛 N)
include h
lemma core_arithmetic_le_lem_12 : card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + card (MatrixLinearProductsNs 𝓛) ≤ N := by
  have e : card (MatrixLinearProductsNs 𝓛) = 2 ^ 𝓛.T * 𝓛.ArtinGaloisNs2632 := by simp
  rw [Fintype.card_prod, e]
  simp only [CombinatoricsGraphNs838, mul_add] at h
  omega
lemma core_arithmetic_le_lem_6 : card 𝓛.MatrixLinearNs1586 + 1 ≤ 2 * N := by
  have e : card 𝓛.MatrixLinearNs1586 = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.ArtinGaloisNs2632) + 2 ^ 𝓛.T * 𝓛.matrix_linear_prop_lem_860 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [CombinatoricsGraphNs838, mul_add, mul_one] at h
  omega
lemma core_arithmetic_le_lem_40 : card 𝓛.coreArithmeticDef_770 * card 𝓛.CoreArithmeticNs428 ≤ N := by simp only [CombinatoricsGraphNs838, mul_add] at h; omega
lemma card_eq_lem_300 : 2 ^ 𝓛.T ≤ N := by simp only [CombinatoricsGraphNs838, mul_add] at h; omega

variable {CombinatoricsGraphNs618 : Type} [Fintype CombinatoricsGraphNs618]
lemma core_arithmetic_le_lem_6086 (h3 : card CombinatoricsGraphNs618 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.coreArithmeticDef_770 * card (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.coreArithmeticDef_770 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.PolynomialRingsNs1906]
  calc _ ≤ card 𝓛.coreArithmeticDef_770 * (card 𝓛.CoreArithmeticNs428 * q + card 𝓛.PolynomialRingsNs1906 * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.coreArithmeticDef_770 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) * q := by ring
    _ ≤ _ := by gcongr
lemma card_le_lem_2 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.core_arithmetic_le_lem_12) (by simp; omega)
lemma card_le_lem_4 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.core_arithmetic_le_lem_6) (by simpa)
lemma card_le_lem_860 (h3 : card CombinatoricsGraphNs618 + 1 ≤ q) : card (Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.core_arithmetic_le_lem_12) (by simpa)
lemma core_arithmetic_le_lem_6808 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
      (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
      (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b))) = card 𝓛.coreArithmeticDef_770 * card 𝓛.CoreArithmeticNs428 +
      card ((𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) + card (𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.core_arithmetic_le_lem_40
  have := h.card_eq_lem_300
  have := h.card_le_lem_2 (q := q) (by omega)
  have := h.card_le_lem_4 (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma matrix_linear_eq_lem_60 (h3 : card CombinatoricsGraphNs618 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.coreArithmeticDef_770 × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) ⊕
      (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) ⊕ 𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
        (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.core_arithmetic_le_lem_6086 (CombinatoricsGraphNs618 := CombinatoricsGraphNs618) (q := q) (by omega)
  have := h.card_le_lem_2 (q := q) (by omega)
  have := h.card_le_lem_4 (q := q) (by omega)
  have := h.card_le_lem_860 (CombinatoricsGraphNs618 := CombinatoricsGraphNs618) (q := q) (by omega)
  have := h.core_arithmetic_le_lem_6808 (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.card_eq_lem_300
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.coreArithmeticDef_770, mul_assoc 3]
  omega
end CombinatoricsGraphNs838

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
