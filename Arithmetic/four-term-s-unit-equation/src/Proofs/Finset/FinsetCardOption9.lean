module

public import Proofs.Finset.FinsetCardOption11

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace AuxNs5827
variable {𝓛 : aux_sym_4874} {N q s : ℕ}

def AuxNs5324 (𝓛 : aux_sym_4874) (N : ℕ) : Prop :=
  card 𝓛.aux_sym_2924 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + 1) ≤ N

namespace AuxNs5324
variable (h : AuxNs5324 𝓛 N)
include h
lemma aux_sym_69 : card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + card (AuxNs11 𝓛) ≤ N := by
  have e : card (AuxNs11 𝓛) = 2 ^ 𝓛.T * 𝓛.aux_sym_9152 := by simp
  rw [Fintype.card_prod, e]
  simp only [AuxNs5324, mul_add] at h
  omega
lemma aux_decl_51 : card 𝓛.AuxStruct196 + 1 ≤ 2 * N := by
  have e : card 𝓛.AuxStruct196 = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.aux_sym_9152) + 2 ^ 𝓛.T * 𝓛.aux_sym_4055 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [AuxNs5324, mul_add, mul_one] at h
  omega
lemma aux_lem_169 : card 𝓛.aux_sym_2924 * card 𝓛.aux_sym_899 ≤ N := by simp only [AuxNs5324, mul_add] at h; omega
lemma aux_sym_5050 : 2 ^ 𝓛.T ≤ N := by simp only [AuxNs5324, mul_add] at h; omega

variable {aux_sym_6157 : Type} [Fintype aux_sym_6157]
lemma option_aux (h3 : card aux_sym_6157 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.aux_sym_2924 * card (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.aux_sym_2924 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.aux_sym_9112]
  calc _ ≤ card 𝓛.aux_sym_2924 * (card 𝓛.aux_sym_899 * q + card 𝓛.aux_sym_9112 * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.aux_sym_2924 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) * q := by ring
    _ ≤ _ := by gcongr
lemma card_option_le_lem (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.aux_sym_69) (by simp; omega)
lemma aux_decl_89 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.AuxStruct196 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.aux_decl_51) (by simpa)
lemma aux_sym_7738 (h3 : card aux_sym_6157 + 1 ≤ q) : card (Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.aux_sym_69) (by simpa)
lemma card_option_le_lem_14 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
      (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
      (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b))) = card 𝓛.aux_sym_2924 * card 𝓛.aux_sym_899 +
      card ((𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) + card (𝓛.AuxStruct196 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.aux_lem_169
  have := h.aux_sym_5050
  have := h.card_option_le_lem (q := q) (by omega)
  have := h.aux_decl_89 (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma aux_sym_134 (h3 : card aux_sym_6157 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.aux_sym_2924 × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) ⊕
      (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) ⊕ 𝓛.AuxStruct196 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
        (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.option_aux (aux_sym_6157 := aux_sym_6157) (q := q) (by omega)
  have := h.card_option_le_lem (q := q) (by omega)
  have := h.aux_decl_89 (q := q) (by omega)
  have := h.aux_sym_7738 (aux_sym_6157 := aux_sym_6157) (q := q) (by omega)
  have := h.card_option_le_lem_14 (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.aux_sym_5050
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.aux_sym_2924, mul_assoc 3]
  omega
end AuxNs5324

end AuxNs5827
end
end aux_sym_4249.AuxNs385
