import Proofs.CoreArithmetic.ValCoreArithmeticLe

noncomputable section

namespace Arithmetic2.Parshin.Val

namespace CoreArithmeticNs2966

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem sum_prod_le_lem_4 (H : CoeffStruct26 β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_exists_lem_126 b r) 0 ρ := by
  have hsplit := sum_prod_mem_lem_152 b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set h_prod_mem_hyp := ∏ j ∈ I, (X - C (b j)) with h_prime_mem_hyp_8
  set h_prod_mem_hyp_48 := ∏ j ∈ O, (X - C (b j)) with h_step_hyp_28434
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | h_nonempty_hyp_8
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (core_arithmetic_le_lem_5462 H _)
  have h_step_hyp_44910 : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have h_step_hyp_55358 : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 h_nonempty_hyp_8
  have core_arithmetic_prop_lem_2620 : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (h_step_hyp_44910 j hj).le, prod_const]
  have h_step_hyp_29990 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp 0 ρ = ρ ^ I.card := by rw [combinatorics_graph_eq_lem_2710 H b I, core_arithmetic_prop_lem_2620]
  have h_step_hyp_36212 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [combinatorics_graph_eq_lem_2710 H b O]
    exact prod_congr rfl fun j hj => max_eq_right (h_step_hyp_55358 j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := by
    rw [combinatorics_graph_eq_lem_2710 H b O]
  rw [core_arithmetic_prop_lem_2620, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ := by
    have h := coeff_abs_le_of_finrank_lem H P (I.card - 1)
    rwa [hP, card_coeff_sum_mem_lem_2 b r I h_nonempty_hyp_8] at h
  have hF0 := core_arithmetic_le_lem_5462 H (mvpoly_poly_exists_lem_126 b r)
  have h_mem_hyp_552 := core_arithmetic_le_lem_5462 H h_prod_mem_hyp_48
  have hP0 := core_arithmetic_le_lem_5462 H P
  have h_eq_hyp_322 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_exists_lem_126 b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have h_step_hyp_14068 := core_arithmetic_le_lem_5462 H R
    have hPQ : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (P * h_prod_mem_hyp_48) 0 ρ = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ :=
      H.mul _ _
    have val_fld_3994 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (R * h_prod_mem_hyp) 0 ρ = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, h_step_hyp_29990]
    have h_step_hyp_50370 : P * h_prod_mem_hyp_48 = mvpoly_poly_exists_lem_126 b r - R * h_prod_mem_hyp := by rw [hsplit]; ring
    have h_finrank_eq_hyp_16 : R * h_prod_mem_hyp = mvpoly_poly_exists_lem_126 b r - P * h_prod_mem_hyp_48 := by rw [hsplit]; ring
    have h1 := core_arithmetic_le_lem_4874 H (mvpoly_poly_exists_lem_126 b r) (R * h_prod_mem_hyp)
    rw [← h_step_hyp_50370, hPQ, val_fld_3994] at h1
    have h2 := core_arithmetic_le_lem_4874 H (mvpoly_poly_exists_lem_126 b r) (P * h_prod_mem_hyp_48)
    rw [← h_finrank_eq_hyp_16, hPQ, val_fld_3994, max_eq_right hlt.le] at h2
    have h_step_hyp_17100 :
        matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ * ρ ^ I.card ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := h2
    have h_step_hyp_5402 :
        matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := lt_of_le_of_lt hF0 hlt
    have h_step_hyp_61504 : 0 < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ = 0 := le_antisymm h h_step_hyp_14068
      rw [h0, zero_mul] at h_step_hyp_5402
      linarith
    have h_eq_hyp_2758 : 0 < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
      exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206
    have h_eq_hyp_7290 : 0 < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ = 0 := le_antisymm h h_mem_hyp_552
      rw [h0, mul_zero] at mvpoly_poly_tot_deg_le_lem_206
      exact lt_irrefl _ mvpoly_poly_tot_deg_le_lem_206
    have hex := mvpoly_poly_supp_exists_lem H P
    set ideal_zmod_eventually_lem := Nat.find hex with h_step_hyp_19072
    have hj0 : (β (P.coeff ideal_zmod_eventually_lem) : ℝ) * ρ ^ ideal_zmod_eventually_lem = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ := Nat.find_spec hex
    have artin_galois_exists_of_submodule_matrix_lem : ∀ i < ideal_zmod_eventually_lem, (β (P.coeff i) : ℝ) * ρ ^ i < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (coeff_abs_le_of_finrank_lem H P i) (Nat.find_min hex hi)
    have h_ne_zero_hyp_600 : ideal_zmod_eventually_lem < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff ideal_zmod_eventually_lem = 0 := coeff_sum_eq_zero_of_card_lem b r I ideal_zmod_eventually_lem h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (mvpoly_poly_exists_lem_126 b r).coeff ideal_zmod_eventually_lem = P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0 +
        ((∑ x ∈ (antidiagonal ideal_zmod_eventually_lem).erase (ideal_zmod_eventually_lem, 0), P.coeff x.1 * h_prod_mem_hyp_48.coeff x.2) +
          (R * h_prod_mem_hyp).coeff ideal_zmod_eventually_lem) := by
      rw [hsplit, coeff_add, coeff_mul P h_prod_mem_hyp_48,
        ← add_sum_erase _ _ (show (ideal_zmod_eventually_lem, 0) ∈ antidiagonal ideal_zmod_eventually_lem from mem_antidiagonal.2 (add_zero ideal_zmod_eventually_lem))]
      ring
    have h_step_hyp_1142 : 0 < ρ ^ ideal_zmod_eventually_lem := pow_pos hρ _
    have hc1 : (β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) : ℝ) * ρ ^ ideal_zmod_eventually_lem =
        matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := by
      rw [map_mul, NNReal.coe_mul, h_step_hyp_28434, coeff_prod_mem_lem, ← h_step_hyp_36212, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ ideal_zmod_eventually_lem < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ →
        β y < β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy h_step_hyp_1142.le
    have h_lt_hyp_624 : 0 < β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal ideal_zmod_eventually_lem).erase (ideal_zmod_eventually_lem, 0), P.coeff x.1 * h_prod_mem_hyp_48.coeff x.2) <
        β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
      apply Valuation.map_sum_lt' _ h_lt_hyp_624
      intro x hx
      apply hbound
      obtain ⟨coeff_ne_zero_of_val_lem, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < ideal_zmod_eventually_lem := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at coeff_ne_zero_of_val_lem hsum ⊢
        omega
      have e : ρ ^ ideal_zmod_eventually_lem = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := artin_galois_exists_of_submodule_matrix_lem x.1 hx1
      have h2 := coeff_abs_le_of_finrank_lem H h_prod_mem_hyp_48 x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (h_prod_mem_hyp_48.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_prod_mem_hyp_48.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := mul_lt_mul_of_pos_right h1 h_eq_hyp_7290
    have hB : β ((R * h_prod_mem_hyp).coeff ideal_zmod_eventually_lem) < β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ h_lt_hyp_624
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ ideal_zmod_eventually_lem = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := coeff_abs_le_of_finrank_lem H R x.1
      have h2 : (β (h_prod_mem_hyp.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        card_coeff_prod_lt_lem H hρ b I h_step_hyp_44910 x.2 hx2
      have hn : 0 ≤ (β (h_prod_mem_hyp.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (h_prod_mem_hyp.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_prod_mem_hyp.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ * ((β (h_prod_mem_hyp.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 h_step_hyp_61504
        _ ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) P 0 ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ := h_step_hyp_17100
    have hfr : β ((mvpoly_poly_exists_lem_126 b r).coeff ideal_zmod_eventually_lem) = β (P.coeff ideal_zmod_eventually_lem * h_prod_mem_hyp_48.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := coeff_abs_le_of_finrank_lem H (mvpoly_poly_exists_lem_126 b r) ideal_zmod_eventually_lem
    rw [hfr, hc1] at hlast
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [deriv_coeff_nat_deg_le_lem_6]
  have hS' := mul_le_mul_of_nonneg_right hS h_mem_hyp_552
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [h_eq_hyp_322])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) h_prod_mem_hyp_48 0 ρ) := by ring
    _ ≤ ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_exists_lem_126 b r) 0 ρ := hk'

end CoreArithmeticNs2966

open CoreArithmeticNs2966 in
theorem core_arithmetic_eq_lem_7370 : IsArtinGaloisEqPred124 := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := sum_prod_le_lem_4 H0 hρ (fun i => b i - c) r
  rw [core_arithmetic_eq_lem_6070 Hc H0, core_arithmetic_eq_lem_2600]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end Arithmetic2.Parshin.Val
