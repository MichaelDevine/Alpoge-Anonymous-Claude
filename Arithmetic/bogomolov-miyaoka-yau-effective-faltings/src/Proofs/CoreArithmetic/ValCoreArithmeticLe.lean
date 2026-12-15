import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

namespace CoreArithmeticNs2966

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem core_arithmetic_le_lem_5462 (H : CoeffStruct26 β 0 ρ) (p : k[X]) : 0 ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p 0 ρ := by
  have h := H.coeff p 0
  simp only [pow_zero, mul_one] at h
  exact le_trans (NNReal.coe_nonneg _) h

theorem coeff_abs_le_of_finrank_lem (H : CoeffStruct26 β 0 ρ) (p : k[X]) (j : ℕ) :
    (β (p.coeff j) : ℝ) * ρ ^ j ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p 0 ρ := by
  simpa [taylor_zero] using H.coeff p j

theorem mvpoly_poly_supp_exists_lem (H : CoeffStruct26 β 0 ρ) (p : k[X]) :
    ∃ j, (β (p.coeff j) : ℝ) * ρ ^ j = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p 0 ρ := by
  obtain ⟨j, hj⟩ := H.core_arithmetic_le_of_exp_norm_lem p
  exact ⟨j, by simpa [taylor_zero] using hj.symm⟩

theorem core_arithmetic_eq_lem_23358 (H : CoeffStruct26 β 0 ρ) (p : k[X]) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (-p) 0 ρ = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p 0 ρ := by
  have e : -p = C (-1) * p := by simp
  rw [e, H.mul, H.const]
  simp

theorem core_arithmetic_le_lem_4874 (H : CoeffStruct26 β 0 ρ) (p q : k[X]) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (p - q) 0 ρ ≤ max (matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p 0 ρ) (matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) q 0 ρ) := by
  rw [sub_eq_add_neg, ← core_arithmetic_eq_lem_23358 H q]
  exact H.add p (-q)

theorem combinatorics_graph_eq_lem_2710 (H : CoeffStruct26 β 0 ρ) {s : ℕ} (b : Fin s → k) (J : Finset (Fin s)) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (∏ j ∈ J, (X - C (b j))) 0 ρ = ∏ j ∈ J, max ρ (β (b j) : ℝ) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, ← C_1, H.const]
    simp
  | insert a J ha ih =>
    rw [prod_insert ha, prod_insert ha, H.mul, H.lin, ih, zero_sub, Valuation.map_neg]

theorem card_prod_lt_lem_2 (H : CoeffStruct26 β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b : Fin s → k)
    (J : Finset (Fin s)) (matrix_eq_zero_lem_168 : ∀ j ∈ J, (β (b j) : ℝ) < ρ) :
    ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (∏ j ∈ J, (X - C (b j)) - X ^ J.card) 0 ρ < ρ ^ (J.card + 1) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero, sub_self, zero_add, pow_one]
    have h0 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (0 : k[X]) 0 ρ = 0 := (H.zero 0).2 rfl
    rw [h0, mul_zero]
    exact hρ
  | insert a J ha ih =>
    have hJ' : ∀ j ∈ J, (β (b j) : ℝ) < ρ := fun j hj => matrix_eq_zero_lem_168 j (mem_insert_of_mem hj)
    have ha' : (β (b a) : ℝ) < ρ := matrix_eq_zero_lem_168 a (mem_insert_self a J)
    have ih := ih hJ'
    rw [prod_insert ha, card_insert_of_notMem ha]
    have e : (X - C (b a)) * ∏ j ∈ J, (X - C (b j)) - X ^ (J.card + 1) =
        (X - C (b a)) * (∏ j ∈ J, (X - C (b j)) - X ^ J.card) + (-C (b a)) * X ^ J.card := by
      ring
    rw [e]
    have matrixLinearDef_1242 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (X - C (b a)) 0 ρ = ρ := by
      rw [H.lin, zero_sub, Valuation.map_neg]
      exact max_eq_left ha'.le
    have h_le_hyp_13642 : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) ((X : k[X]) ^ J.card) 0 ρ = ρ ^ J.card := by
      have := combinatorics_graph_eq_lem_2710 H (fun _ : Fin J.card => (0 : k)) univ
      simp only [sub_zero, prod_const, card_univ, Fintype.card_fin, map_zero,
        NNReal.coe_zero] at this
      rw [this, max_eq_left hρ.le]
    have h1 : ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) ((X - C (b a)) * (∏ j ∈ J, (X - C (b j)) - X ^ J.card)) 0 ρ <
        ρ ^ (J.card + 1 + 1) := by
      rw [H.mul, matrixLinearDef_1242, pow_succ _ (J.card + 1)]
      nlinarith
    have h2 : ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) ((-C (b a)) * X ^ J.card) 0 ρ < ρ ^ (J.card + 1 + 1) := by
      rw [H.mul, core_arithmetic_eq_lem_23358 H, H.const, h_le_hyp_13642]
      have hp : 0 < ρ ^ J.card := pow_pos hρ _
      calc ρ * ((β (b a) : ℝ) * ρ ^ J.card) < ρ * (ρ * ρ ^ J.card) := by
            apply mul_lt_mul_of_pos_left _ hρ
            exact mul_lt_mul_of_pos_right ha' hp
        _ = ρ ^ (J.card + 1 + 1) := by ring
    have matrix_linear_le_lem_250 := H.add ((X - C (b a)) * (∏ j ∈ J, (X - C (b j)) - X ^ J.card))
      ((-C (b a)) * X ^ J.card)
    calc ρ * matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) _ 0 ρ ≤ ρ * max _ _ := mul_le_mul_of_nonneg_left matrix_linear_le_lem_250 hρ.le
      _ = max (ρ * _) (ρ * _) := mul_max_of_nonneg _ _ hρ.le
      _ < ρ ^ (J.card + 1 + 1) := max_lt h1 h2

theorem card_coeff_prod_lt_lem (H : CoeffStruct26 β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b : Fin s → k)
    (J : Finset (Fin s)) (matrix_eq_zero_lem_168 : ∀ j ∈ J, (β (b j) : ℝ) < ρ) (l : ℕ) (hl : l < J.card) :
    (β ((∏ j ∈ J, (X - C (b j))).coeff l) : ℝ) * ρ ^ l < ρ ^ J.card := by
  have h := card_prod_lt_lem_2 H hρ b J matrix_eq_zero_lem_168
  have hc := coeff_abs_le_of_finrank_lem H (∏ j ∈ J, (X - C (b j)) - X ^ J.card) l
  simp only [coeff_sub, coeff_X_pow, hl.ne, ↓reduceIte, sub_zero] at hc
  have := mul_le_mul_of_nonneg_left hc hρ.le
  rw [pow_succ] at h
  nlinarith

theorem coeff_prod_mem_lem {s : ℕ} (b : Fin s → k) (J : Finset (Fin s)) :
    (β ((∏ j ∈ J, (X - C (b j))).coeff 0) : ℝ) = ∏ j ∈ J, (β (b j) : ℝ) := by
  rw [coeff_zero_eq_eval_zero, eval_prod, map_prod, NNReal.coe_prod]
  refine prod_congr rfl fun j _ => ?_
  simp

theorem card_nat_deg_prod_mem_lem {s : ℕ} (b : Fin s → k) (J : Finset (Fin s)) :
    (∏ j ∈ J, (X - C (b j))).Monic ∧ (∏ j ∈ J, (X - C (b j))).natDegree = J.card := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j), ?_⟩
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)]
  simp

theorem card_coeff_sum_mem_lem_2 {s : ℕ} (b r : Fin s → k) (I : Finset (Fin s)) (_hI : I.Nonempty) :
    (∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j))).coeff (I.card - 1) = ∑ i ∈ I, r i := by
  rw [finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hmo, IsPolyCoeffNatDegLePred6⟩ := card_nat_deg_prod_mem_lem b (I.erase i)
  rw [coeff_C_mul, ← card_erase_of_mem hi, ← IsPolyCoeffNatDegLePred6, hmo.coeff_natDegree, mul_one]

theorem coeff_sum_eq_zero_of_card_lem {s : ℕ} (b r : Fin s → k) (I : Finset (Fin s)) (j : ℕ)
    (hj : I.card ≤ j) : (∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j))).coeff j = 0 := by
  rw [finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨_, IsPolyCoeffNatDegLePred6⟩ := card_nat_deg_prod_mem_lem b (I.erase i)
  have hc := card_erase_of_mem hi
  have hpos : 0 < I.card := card_pos.2 ⟨i, hi⟩
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem sum_prod_mem_lem_152 {s : ℕ} (b r : Fin s → k) (p : Fin s → Prop) [DecidablePred p] :
    mvpoly_poly_exists_lem_126 b r = (∑ i ∈ univ.filter p, C (r i) * ∏ j ∈ (univ.filter p).erase i, (X - C (b j))) *
        ∏ j ∈ univ.filter (fun i => ¬p i), (X - C (b j)) +
      (∑ i ∈ univ.filter (fun i => ¬p i),
          C (r i) * ∏ j ∈ (univ.filter (fun i => ¬p i)).erase i, (X - C (b j))) *
        ∏ j ∈ univ.filter p, (X - C (b j)) := by
  rw [mvpoly_poly_exists_lem_126, ← sum_filter_add_sum_filter_not univ p, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' : p i := (mem_filter.1 hi).2
    rw [mul_assoc, ← prod_filter_mul_prod_filter_not (univ.erase i) p, filter_erase, filter_erase,
      erase_eq_of_notMem (s := univ.filter fun j => ¬p j) (a := i) (by simp [hi'])]
  · refine sum_congr rfl fun i hi => ?_
    have hi' : ¬p i := (mem_filter.1 hi).2
    rw [mul_assoc, ← prod_filter_not_mul_prod_filter (univ.erase i) p, filter_erase, filter_erase,
      erase_eq_of_notMem (s := univ.filter p) (a := i) (by simp [hi'])]

theorem core_arithmetic_eq_lem_6070 {c : k} (Hc : CoeffStruct26 β c ρ) (H0 : CoeffStruct26 β 0 ρ) (p : k[X]) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (taylor c p) 0 ρ := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := Hc.core_arithmetic_le_of_exp_norm_lem p
    rw [hj]
    simpa [taylor_zero] using H0.coeff (taylor c p) j
  · obtain ⟨j, hj⟩ := H0.core_arithmetic_le_of_exp_norm_lem (taylor c p)
    rw [hj, taylor_zero]
    exact Hc.coeff p j

theorem core_arithmetic_eq_lem_2600 {s : ℕ} (b r : Fin s → k) (c : k) :
    taylor c (mvpoly_poly_exists_lem_126 b r) = mvpoly_poly_exists_lem_126 (fun i => b i - c) r := by
  have e : ∀ q : k[X], taylor c q = taylorAlgHom c q := fun q => rfl
  rw [mvpoly_poly_exists_lem_126, mvpoly_poly_exists_lem_126, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_prod, ← e, taylor_C]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [map_sub, ← e, ← e, taylor_X, taylor_C, C_sub]
  ring

end CoreArithmeticNs2966

end Arithmetic2.Parshin.Val
