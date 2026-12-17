module
public import Proofs.Finset.FinsetCardOption79

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J AuxStruct224 : Type} [Fintype J] [Fintype AuxStruct224]

lemma card_eq_lem_125 : card (aux_sym_2821 x) = 2 * (x + 2) := by
  simp [aux_sym_2821]
lemma card_eq_lem_100 : card (aux_sym_7954 x) = 3 * x + 7 := by
  simp [aux_sym_7954, aux_sym_5734, aux_sym_2821]; ring
lemma card_le_lem_407 (h : 3 * x + 7 ≤ w) : card (aux_sym_604 x w) ≤ 2 * (x + 2) * w := by
  simp [aux_sym_604, aux_sym_7954, aux_sym_5734, aux_sym_2821]
  nlinarith
lemma card_le_lem_186 : card (AuxStruct242 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [AuxStruct242, aux_sym_5109, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma card_le_lem_400 (hN : card J ≤ N) : card (aux_sym_6424 J x) ≤ 5 * (x + 2) * N := by
  simp [aux_sym_6424, aux_sym_2821]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma card_le_lem_10 (hN : card J ≤ N) : card (aux_sym_2821 x × J × auxDef_6292 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [aux_sym_2821, auxDef_6292]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma card_le_lem_294 (hN : card J ≤ N) : card (aux_sym_733 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (aux_sym_733 J x) = (x + 4) * card J + card (aux_sym_2821 x × J × auxDef_6292 (x + 1)) := by
    simp only [aux_sym_733, aux_sym_5734, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := card_le_lem_10 (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma aux_le_lem_9918 : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma card_le_lem_251 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (AuxNs76 J x w) + card (aux_sym_10 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (AuxNs76 J x w) = card J * (card (aux_sym_604 x w) + card (AuxStruct242 x w)) + 2 * card (aux_sym_6424 J x) := by
    simp only [AuxNs76, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (aux_sym_10 J (Fin (τ + C₁)) x w) =
      card (aux_sym_2821 x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (aux_sym_6424 J x) := by
    simp only [aux_sym_10, aux_sym_5465, auxDef_6292, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, card_eq_lem_125]
  have h_step_53365 := card_le_lem_400 (x := x) hN
  have aux_sym_5336 : card J * (card (aux_sym_604 x w) + card (AuxStruct242 x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (card_le_lem_407 h) card_le_lem_186)
  have aux_sym_5555 : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have aux_sym_3657 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N aux_le_lem_9918)
  have aux_sym_9236 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N aux_le_lem_9918) hw
  linarith

lemma card_le_lem_145 (hN : card J ≤ N) (hT : card AuxStruct224 ≤ τ) : card (AuxStruct196 J AuxStruct224 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (AuxStruct196 J AuxStruct224 x) = card J * (2 + card AuxStruct224) + card J * card (aux_sym_7954 x) +
      card (aux_sym_2821 x × J × auxDef_6292 (x + 1)) + 2 * card (aux_sym_6424 J x) + 2 * card (aux_sym_6424 J x) := by
    simp only [AuxStruct196, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, card_eq_lem_100]
  have hj := card_le_lem_10 (x := x) hN
  have h_step_53365 := card_le_lem_400 (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card AuxStruct224) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have aux_sym_1112 : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have aux_sym_9946 : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have aux_sym_3185 : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N aux_le_lem_9918
  nlinarith

lemma aux_lem_23 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × aux_sym_6424 J x) + (card (Bool × aux_sym_6424 J x) +
    (card J * (200 * (s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w))) + card (aux_sym_2821 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × aux_sym_6424 J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [card_le_lem_400 (x := x) hN]
  have hi : 200 * (s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [card_le_lem_407 h, card_le_lem_186 (x := x) (w := w)]
  have aux_sym_3336 := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have aux_sym_7167 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N aux_le_lem_9918) hw
  have aux_sym_4350 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have aux_sym_725 : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have aux_sym_5151 : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N aux_le_lem_9918) (Nat.le_add_left w s)
  have h_step_51152 : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have h_step_48002 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ aux_le_lem_9918))
  have aux_sym_7014 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have aux_sym_619 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_eq_lem_125]
  linarith

lemma aux_lem_491 (hN : card J ≤ N) : card J * (2 * s) + card (aux_sym_2821 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (aux_sym_2821 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have aux_sym_3336 : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have aux_sym_4350 : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have h_step_48002 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ aux_le_lem_9918))
  have h_step_32305 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have aux_sym_7014 := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have aux_sym_619 := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_eq_lem_125]
  constructor <;> linarith

end
end aux_sym_4249.AuxNs385.AuxNs5553
