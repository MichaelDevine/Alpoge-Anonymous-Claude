import Proofs.Valuation.ValuationPolyNnrealLe3

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

namespace AuxNs5050

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem sum_prod_le_lem (H : aux_decl_931 β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * aux_sym_3533 (aux_decl_53 β) (aux_sym_4111 b r) 0 ρ := by
  have hsplit := sum_prod_eq_lem_23 b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set h_step_7538 := ∏ j ∈ I, (X - C (b j)) with h_step_23068
  set h_step_52304 := ∏ j ∈ O, (X - C (b j)) with h_step_25138
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | h_step_11975
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (le_of_poly_lem_106 H _)
  have h_step_39648 : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have h_step_49015 : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 h_step_11975
  have aux_sym_7472 : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (h_step_39648 j hj).le, prod_const]
  have h_step_26477 : aux_sym_3533 (aux_decl_53 β) h_step_7538 0 ρ = ρ ^ I.card := by rw [prod_eq_lem_71 H b I, aux_sym_7472]
  have h_step_31938 : aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [prod_eq_lem_71 H b O]
    exact prod_congr rfl fun j hj => max_eq_right (h_step_49015 j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := by
    rw [prod_eq_lem_71 H b O]
  rw [aux_sym_7472, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ aux_sym_3533 (aux_decl_53 β) P 0 ρ := by
    have h := aux_le_lem_10105 H P (I.card - 1)
    rwa [hP, card_coeff_eq_of_finset_lem_2 b r I h_step_11975] at h
  have hF0 := le_of_poly_lem_106 H (aux_sym_4111 b r)
  have h_step_6769 := le_of_poly_lem_106 H h_step_52304
  have hP0 := le_of_poly_lem_106 H P
  have h_step_2030 : aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ ≤ aux_sym_3533 (aux_decl_53 β) (aux_sym_4111 b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have h_step_12408 := le_of_poly_lem_106 H R
    have hPQ : aux_sym_3533 (aux_decl_53 β) (P * h_step_52304) 0 ρ = aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ :=
      H.mul _ _
    have aux_sym_6679 : aux_sym_3533 (aux_decl_53 β) (R * h_step_7538) 0 ρ = aux_sym_3533 (aux_decl_53 β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, h_step_26477]
    have h_step_44587 : P * h_step_52304 = aux_sym_4111 b r - R * h_step_7538 := by rw [hsplit]; ring
    have h_step_21217 : R * h_step_7538 = aux_sym_4111 b r - P * h_step_52304 := by rw [hsplit]; ring
    have h1 := le_of_poly_lem_93 H (aux_sym_4111 b r) (R * h_step_7538)
    rw [← h_step_44587, hPQ, aux_sym_6679] at h1
    have h2 := le_of_poly_lem_93 H (aux_sym_4111 b r) (P * h_step_52304)
    rw [← h_step_21217, hPQ, aux_sym_6679, max_eq_right hlt.le] at h2
    have h_step_15090 :
        aux_sym_3533 (aux_decl_53 β) R 0 ρ * ρ ^ I.card ≤ aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := h2
    have h_step_4742 :
        aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ ≤ aux_sym_3533 (aux_decl_53 β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have aux_sym_8200 : 0 < aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := lt_of_le_of_lt hF0 hlt
    have h_step_54421 : 0 < aux_sym_3533 (aux_decl_53 β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : aux_sym_3533 (aux_decl_53 β) R 0 ρ = 0 := le_antisymm h h_step_12408
      rw [h0, zero_mul] at h_step_4742
      linarith
    have h_step_15831 : 0 < aux_sym_3533 (aux_decl_53 β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : aux_sym_3533 (aux_decl_53 β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at aux_sym_8200
      exact lt_irrefl _ aux_sym_8200
    have h_step_41784 : 0 < aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ = 0 := le_antisymm h h_step_6769
      rw [h0, mul_zero] at aux_sym_8200
      exact lt_irrefl _ aux_sym_8200
    have hex := coeff_eq_lem_48 H P
    set aux_sym_3336 := Nat.find hex with h_step_16871
    have hj0 : (β (P.coeff aux_sym_3336) : ℝ) * ρ ^ aux_sym_3336 = aux_sym_3533 (aux_decl_53 β) P 0 ρ := Nat.find_spec hex
    have aux_sym_2099 : ∀ i < aux_sym_3336, (β (P.coeff i) : ℝ) * ρ ^ i < aux_sym_3533 (aux_decl_53 β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (aux_le_lem_10105 H P i) (Nat.find_min hex hi)
    have h_step_16992 : aux_sym_3336 < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff aux_sym_3336 = 0 := coeff_sum_eq_zero_of_finset_lem_2 b r I aux_sym_3336 h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (aux_sym_4111 b r).coeff aux_sym_3336 = P.coeff aux_sym_3336 * h_step_52304.coeff 0 +
        ((∑ x ∈ (antidiagonal aux_sym_3336).erase (aux_sym_3336, 0), P.coeff x.1 * h_step_52304.coeff x.2) +
          (R * h_step_7538).coeff aux_sym_3336) := by
      rw [hsplit, coeff_add, coeff_mul P h_step_52304,
        ← add_sum_erase _ _ (show (aux_sym_3336, 0) ∈ antidiagonal aux_sym_3336 from mem_antidiagonal.2 (add_zero aux_sym_3336))]
      ring
    have h_step_957 : 0 < ρ ^ aux_sym_3336 := pow_pos hρ _
    have hc1 : (β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) : ℝ) * ρ ^ aux_sym_3336 =
        aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := by
      rw [map_mul, NNReal.coe_mul, h_step_25138, coeff_prod_eq_of_finset_lem, ← h_step_31938, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ aux_sym_3336 < aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ →
        β y < β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy h_step_957.le
    have h_step_16285 : 0 < β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal aux_sym_3336).erase (aux_sym_3336, 0), P.coeff x.1 * h_step_52304.coeff x.2) <
        β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
      apply Valuation.map_sum_lt' _ h_step_16285
      intro x hx
      apply hbound
      obtain ⟨aux_sym_8036, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < aux_sym_3336 := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at aux_sym_8036 hsum ⊢
        omega
      have e : ρ ^ aux_sym_3336 = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := aux_sym_2099 x.1 hx1
      have h2 := aux_le_lem_10105 H h_step_52304 x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (h_step_52304.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_step_52304.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := mul_lt_mul_of_pos_right h1 h_step_41784
    have hB : β ((R * h_step_7538).coeff aux_sym_3336) < β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ h_step_16285
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ aux_sym_3336 = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := aux_le_lem_10105 H R x.1
      have h2 : (β (h_step_7538.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        card_coeff_lt_of_finset_lem_2 H hρ b I h_step_39648 x.2 hx2
      have hn : 0 ≤ (β (h_step_7538.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (h_step_7538.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_step_7538.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ aux_sym_3533 (aux_decl_53 β) R 0 ρ * ((β (h_step_7538.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < aux_sym_3533 (aux_decl_53 β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 h_step_54421
        _ ≤ aux_sym_3533 (aux_decl_53 β) P 0 ρ * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ := h_step_15090
    have hfr : β ((aux_sym_4111 b r).coeff aux_sym_3336) = β (P.coeff aux_sym_3336 * h_step_52304.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := aux_le_lem_10105 H (aux_sym_4111 b r) aux_sym_3336
    rw [hfr, hc1] at hlast
    linarith
  have aux_sym_5406 : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [aux_sym_5406]
  have hS' := mul_le_mul_of_nonneg_right hS h_step_6769
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [h_step_2030])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * aux_sym_3533 (aux_decl_53 β) h_step_52304 0 ρ) := by ring
    _ ≤ ρ * aux_sym_3533 (aux_decl_53 β) (aux_sym_4111 b r) 0 ρ := hk'

end AuxNs5050

open AuxNs5050 in
theorem aux_lem_9476 : auxDef_1051 := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := sum_prod_le_lem H0 hρ (fun i => b i - c) r
  rw [eq_of_poly_lem_63 Hc H0, aux_eq_lem_1801]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end aux_sym_5167.AuxNs6225.Val
