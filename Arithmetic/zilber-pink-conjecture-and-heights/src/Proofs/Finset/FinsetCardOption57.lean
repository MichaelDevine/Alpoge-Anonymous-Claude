module
public import Proofs.Finset.FinsetCardOption59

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

private lemma aux_sym_3044 (n : ℕ) : card (zmodDef n) = 2 ^ n := by
  simp [zmodDef]

namespace AuxNs5324
variable (h : AuxNs5324 𝓛 N)
include h
lemma aux_sym_69 : card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) + card (AuxNs11 𝓛) ≤ N := by
  simp only [AuxNs5324, AuxNs11, aux_sym_4874.aux_sym_2924, Fintype.card_prod, Fintype.card_fin, aux_sym_3044, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma aux_decl_51 : card 𝓛.AuxStruct196 + 1 ≤ 2 * N := by
  simp only [AuxNs5324, aux_sym_4874.aux_sym_2924, aux_sym_4874.AuxStruct196, aux_sym_4874.aux_sym_4462, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, aux_sym_3044] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma aux_lem_169 : card 𝓛.aux_sym_2924 * card 𝓛.aux_sym_899 ≤ N := by
  simp only [AuxNs5324, aux_sym_4874.aux_sym_2924, Fintype.card_prod, Fintype.card_fin, aux_sym_3044, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma aux_sym_5050 : 2 ^ 𝓛.T ≤ N := by
  simp only [AuxNs5324, aux_sym_4874.aux_sym_2924, Fintype.card_prod, Fintype.card_fin, aux_sym_3044, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {aux_sym_6157 : Type} [Fintype aux_sym_6157]
lemma option_aux (h3 : card aux_sym_6157 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.aux_sym_2924 * card (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ≤ (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) * q := by
    simp only [aux_sym_4874.AuxStruct224, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.aux_sym_9112) h3]
  have : card 𝓛.aux_sym_2924 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.aux_sym_2924 * ((card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma card_option_le_lem (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) (Option 𝓛.AuxStruct224), Fintype.card_option]
  have := aux_sym_69 h
  calc card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) * (card 𝓛.AuxStruct224 + 1) ≤ card (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) * q :=
        Nat.mul_le_mul_left _ (by simp only [aux_sym_4874.AuxStruct224, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma aux_decl_89 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.AuxStruct196 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.AuxStruct196 (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := aux_decl_51 h
  calc card 𝓛.AuxStruct196 * (𝓛.b + 1) ≤ card 𝓛.AuxStruct196 * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma aux_sym_7738 (h3 : card aux_sym_6157 + 1 ≤ q) : card (Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (AuxNs11 𝓛))) (Option aux_sym_6157), Fintype.card_option, Fintype.card_fin]
  have := aux_sym_69 h
  calc card (AuxNs11 𝓛) * (card aux_sym_6157 + 1) ≤ card (AuxNs11 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma card_option_le_lem_14 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
      (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
      (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b))) = card 𝓛.aux_sym_2924 * card 𝓛.aux_sym_899 + card ((𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) +
      card (𝓛.AuxStruct196 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [aux_sym_4874.aux_sym_2924, aux_sym_4874.AuxStruct196, aux_sym_4874.aux_sym_4462, aux_sym_4874.AuxStruct224, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, aux_sym_3044]
    ring
  have := aux_lem_169 h
  have := card_option_le_lem h (q := q) (by omega)
  have := aux_decl_89 h (q := q) (by omega)
  have := aux_sym_5050 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma aux_sym_134 (h3 : card aux_sym_6157 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.aux_sym_2924 × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) ⊕
      (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) ⊕ 𝓛.AuxStruct196 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (zmodDef 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.aux_sym_5425) × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × Option 𝓛.AuxStruct224) ⊕
        (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_9152 × Bool ⊕ Fin 𝓛.aux_sym_4055) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.aux_sym_2924 × (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) ⊕
      (𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) ⊕ 𝓛.AuxStruct196 × Option (Fin 𝓛.b)) = card 𝓛.aux_sym_2924 * card (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) + 1 +
      card (Fin (card (AuxNs11 𝓛)) × Option aux_sym_6157) + card ((𝓛.aux_sym_2924 × 𝓛.aux_sym_9112) × Option 𝓛.AuxStruct224) +
      card (𝓛.AuxStruct196 × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have aux_sym_755 : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, aux_sym_755, Fintype.card_empty, pow_zero]
  have := option_aux h (q := q) (aux_sym_6157 := aux_sym_6157) (by omega)
  have := aux_sym_7738 h (q := q) (aux_sym_6157 := aux_sym_6157) (by omega)
  have := card_option_le_lem h (q := q) (by omega)
  have := aux_decl_89 h (q := q) (by omega)
  have := card_option_le_lem_14 h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have aux_sym_5336 : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have aux_sym_5555 : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have aux_sym_3657 : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (aux_sym_5050 h)))
  omega
end AuxNs5324

end AuxNs5827
end
end aux_sym_4249.AuxNs385
