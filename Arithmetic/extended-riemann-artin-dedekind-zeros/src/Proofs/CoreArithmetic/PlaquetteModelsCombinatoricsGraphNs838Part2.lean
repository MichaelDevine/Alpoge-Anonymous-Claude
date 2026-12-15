module
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisNs846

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

private lemma IsCoreArithmeticLtPred24 (n : ℕ) : card (BitHypercube n) = 2 ^ n := by
  simp [BitHypercube]

namespace CombinatoricsGraphNs838
variable (h : CombinatoricsGraphNs838 𝓛 N)
include h
lemma core_arithmetic_le_lem_12 : card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) + card (MatrixLinearProductsNs 𝓛) ≤ N := by
  simp only [CombinatoricsGraphNs838, MatrixLinearProductsNs, CoreArithmeticNs1872.coreArithmeticDef_770, Fintype.card_prod, Fintype.card_fin, IsCoreArithmeticLtPred24, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma core_arithmetic_le_lem_6 : card 𝓛.MatrixLinearNs1586 + 1 ≤ 2 * N := by
  simp only [CombinatoricsGraphNs838, CoreArithmeticNs1872.coreArithmeticDef_770, CoreArithmeticNs1872.MatrixLinearNs1586, CoreArithmeticNs1872.coreArithmeticDef_1170, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, IsCoreArithmeticLtPred24] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma core_arithmetic_le_lem_40 : card 𝓛.coreArithmeticDef_770 * card 𝓛.CoreArithmeticNs428 ≤ N := by
  simp only [CombinatoricsGraphNs838, CoreArithmeticNs1872.coreArithmeticDef_770, Fintype.card_prod, Fintype.card_fin, IsCoreArithmeticLtPred24, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma card_eq_lem_300 : 2 ^ 𝓛.T ≤ N := by
  simp only [CombinatoricsGraphNs838, CoreArithmeticNs1872.coreArithmeticDef_770, Fintype.card_prod, Fintype.card_fin, IsCoreArithmeticLtPred24, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {CombinatoricsGraphNs618 : Type} [Fintype CombinatoricsGraphNs618]
lemma core_arithmetic_le_lem_6086 (h3 : card CombinatoricsGraphNs618 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.coreArithmeticDef_770 * card (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ≤ (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) * q := by
    simp only [CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.PolynomialRingsNs1906) h3]
  have : card 𝓛.coreArithmeticDef_770 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.coreArithmeticDef_770 * ((card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma card_le_lem_2 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) (Option 𝓛.WittSubspaceNs754), Fintype.card_option]
  have := core_arithmetic_le_lem_12 h
  calc card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) * (card 𝓛.WittSubspaceNs754 + 1) ≤ card (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) * q :=
        Nat.mul_le_mul_left _ (by simp only [CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma card_le_lem_4 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.MatrixLinearNs1586 (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := core_arithmetic_le_lem_6 h
  calc card 𝓛.MatrixLinearNs1586 * (𝓛.b + 1) ≤ card 𝓛.MatrixLinearNs1586 * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma card_le_lem_860 (h3 : card CombinatoricsGraphNs618 + 1 ≤ q) : card (Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (MatrixLinearProductsNs 𝓛))) (Option CombinatoricsGraphNs618), Fintype.card_option, Fintype.card_fin]
  have := core_arithmetic_le_lem_12 h
  calc card (MatrixLinearProductsNs 𝓛) * (card CombinatoricsGraphNs618 + 1) ≤ card (MatrixLinearProductsNs 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma core_arithmetic_le_lem_6808 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
      (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
      (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b))) = card 𝓛.coreArithmeticDef_770 * card 𝓛.CoreArithmeticNs428 + card ((𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) +
      card (𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [CoreArithmeticNs1872.coreArithmeticDef_770, CoreArithmeticNs1872.MatrixLinearNs1586, CoreArithmeticNs1872.coreArithmeticDef_1170, CoreArithmeticNs1872.WittSubspaceNs754, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, IsCoreArithmeticLtPred24]
    ring
  have := core_arithmetic_le_lem_40 h
  have := card_le_lem_2 h (q := q) (by omega)
  have := card_le_lem_4 h (q := q) (by omega)
  have := card_eq_lem_300 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma matrix_linear_eq_lem_60 (h3 : card CombinatoricsGraphNs618 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.coreArithmeticDef_770 × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) ⊕
      (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) ⊕ 𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BitHypercube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.IsMatrixLinearExistsPred280) × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × Option 𝓛.WittSubspaceNs754) ⊕
        (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.ArtinGaloisNs2632 × Bool ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.coreArithmeticDef_770 × (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) ⊕
      (𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) ⊕ 𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) = card 𝓛.coreArithmeticDef_770 * card (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) + 1 +
      card (Fin (card (MatrixLinearProductsNs 𝓛)) × Option CombinatoricsGraphNs618) + card ((𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906) × Option 𝓛.WittSubspaceNs754) +
      card (𝓛.MatrixLinearNs1586 × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have matrix_linear_eq_lem_662 : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, matrix_linear_eq_lem_662, Fintype.card_empty, pow_zero]
  have := core_arithmetic_le_lem_6086 h (q := q) (CombinatoricsGraphNs618 := CombinatoricsGraphNs618) (by omega)
  have := card_le_lem_860 h (q := q) (CombinatoricsGraphNs618 := CombinatoricsGraphNs618) (by omega)
  have := card_le_lem_2 h (q := q) (by omega)
  have := card_le_lem_4 h (q := q) (by omega)
  have := core_arithmetic_le_lem_6808 h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have linear_recurrence_eq_lem_486 : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have linear_recurrence_eq_lem_500 : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have linear_recurrence_eq_lem_320 : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (card_eq_lem_300 h)))
  omega
end CombinatoricsGraphNs838

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
