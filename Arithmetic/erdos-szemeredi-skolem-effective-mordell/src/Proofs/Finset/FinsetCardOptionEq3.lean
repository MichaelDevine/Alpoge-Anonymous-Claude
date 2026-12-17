module

public import Proofs.Finset.FinsetCardOption30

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

lemma card_eq_lem_125 : card (aux_sym_2821 x) = 2 * (x + 2) := by simp
lemma card_eq_lem_100 : card (aux_sym_7954 x) = 3 * x + 7 := by simp; omega
lemma card_le_lem_407 (h : 3 * x + 7 ≤ w) : card (aux_sym_604 x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_le_lem_186 : card (AuxStruct242 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_le_lem_400 (hN : card J ≤ N) : card (aux_sym_6424 J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_le_lem_10 (hN : card J ≤ N) : card (aux_sym_2821 x × J × auxDef_6292 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (auxDef_6292 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_eq_lem_125]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_le_lem_294 (hN : card J ≤ N) : card (aux_sym_733 J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_le_lem_10 (x := x) hN
  have : card (Option (aux_sym_5734 x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma aux_le_lem_9918 : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_le_lem_251 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (AuxNs76 J x w) + card (aux_sym_10 J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_le_lem_407 h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 aux_le_lem_9918)))
    (card_le_lem_186 (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_le_lem_400 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 aux_le_lem_9918)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_le_lem_10 (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := aux_sym_2821 x × _), Fintype.card_prod J, Fintype.card_sum (α := aux_sym_604 x w),
    Fintype.card_prod Bool (aux_sym_6424 J x), Fintype.card_prod (aux_sym_2821 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_le_lem_145 (hN : card J ≤ N) (hT : card AuxStruct224 ≤ τ) : card (AuxStruct196 J AuxStruct224 x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ AuxStruct224) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (aux_le_lem_9918 (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (aux_sym_7954 x) ≤ 4 * (x + 2) ^ 2 by
    have := aux_le_lem_9918 (x := x); rw [card_eq_lem_100]; omega)) t
  have a3 := Nat.mul_le_mul (card_le_lem_10 (x := x) hN) t
  have aux_sym_6438 := Nat.mul_le_mul ((card_le_lem_400 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 aux_le_lem_9918))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := aux_sym_2821 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (aux_sym_7954 x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma aux_lem_23 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × aux_sym_6424 J x) + (card (Bool × aux_sym_6424 J x) +
    (card J * (200 * (s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w))) + card (aux_sym_2821 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := aux_le_lem_9918 (x := x)
  have a1 : s + x * w + card (aux_sym_604 x w) + card (AuxStruct242 x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_le_lem_407 h; have := card_le_lem_186 (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_le_lem_400 (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_eq_lem_125]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma aux_lem_491 (hN : card J ≤ N) : card J * (2 * s) + card (aux_sym_2821 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (aux_sym_2821 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := aux_le_lem_9918 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_eq_lem_125]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end aux_sym_4249.AuxNs385.AuxNs5553
