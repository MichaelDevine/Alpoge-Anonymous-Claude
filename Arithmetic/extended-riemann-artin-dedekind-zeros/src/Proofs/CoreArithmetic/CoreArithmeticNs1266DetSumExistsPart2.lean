module

public import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic22Part2

@[expose] public section

open Finset Polynomial

namespace PlacedTensorLiouville.CoreArithmeticNs1266

noncomputable def det_sum_exists_lem (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem coeff_le_of_nat_deg_lem_2 {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * det_sum_exists_lem D a).coeff D = R.eval a := by
  rw [det_sum_exists_lem, mul_sum, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_mul_C]

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def tendstoCardNcardDef (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then det_sum_exists_lem D (coreArithmeticDef_22 j) else norm_le_lem_1096 j

theorem prod_mem_lem_154 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, tendstoCardNcardDef D s₀ s (j s) = (∏ s ∈ S.erase s₀, norm_le_lem_1096 (j s)) * det_sum_exists_lem D (coreArithmeticDef_22 (j s₀)) := by
  rw [← prod_erase_mul S _ h]
  congr 1
  · exact prod_congr rfl fun s hs => by rw [tendstoCardNcardDef, if_neg (ne_of_mem_erase hs)]
  · rw [tendstoCardNcardDef, if_pos rfl]

omit [DecidableEq V] in
theorem card_nat_deg_prod_le_lem_6 (S : Finset V) (j : V → Fin M) :
    (∏ s ∈ S, norm_le_lem_1096 (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans <|
    (sum_le_card_nsmul _ _ _ fun s _ => card_nat_deg_sum_le_lem (j s)).trans_eq (smul_eq_mul _ _)

theorem card_nat_deg_prod_le_lem_14 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, tendstoCardNcardDef ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤
      2 * ((S.erase s₀).card * M) := by
  rw [prod_mem_lem_154 h, two_mul, det_sum_exists_lem]
  refine natDegree_mul_le.trans (add_le_add (card_nat_deg_prod_le_lem_6 _ j) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem card_coeff_prod_mem_lem {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, tendstoCardNcardDef ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [prod_mem_lem_154 h, coeff_le_of_nat_deg_lem_2 _ (card_nat_deg_prod_le_lem_6 _ j), eval_prod]
  simp_rw [nat_deg_le_lem_208]
  rw [prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H u hu v core_arithmetic_eq_lem_15176 => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have key : ∀ w ∈ S, j w = j s₀ := fun w hw =>
    (eq_or_ne w s₀).elim (· ▸ rfl) fun e => H w (mem_erase.mpr ⟨e, hw⟩)
  rw [key u hu, key v core_arithmetic_eq_lem_15176]

theorem core_arithmetic_eq_lem_7336 {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  zify [hτ, hh] at hw ⊢
  linear_combination (-2 * ((M : ℤ) - τ)) * hw

theorem sum_mem_lem_1212 {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((norm_le_lem_1096 ρ).coeff k) * X ^ a *
        (C (coreArithmeticDef_22 ρ ^ τ) * X ^ b * Q.comp (C (coreArithmeticDef_22 ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp_rw [comp, eval₂_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  trans ∑ ρ : Fin N, C ((norm_le_lem_1096 ρ).coeff k * coreArithmeticDef_22 ρ ^ (τ + w)) * (C (Q.coeff w) * X ^ (a + b + m * w))
  · refine sum_congr rfl fun ρ _ => ?_
    simp only [mul_pow, ← C_pow, ← pow_mul, C_mul, pow_add]
    ring
  rw [← sum_mul, ← map_sum, coeff_eq_of_sum_lem_12 (by have := mem_range.mp hw; omega)]
  split_ifs <;> simp

theorem coeff_sum_eq_of_nat_deg_lem_2 {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((norm_le_lem_1096 ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (coreArithmeticDef_22 ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (coreArithmeticDef_22 ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [sum_mem_lem_1212 _ _ _ _ Q hQ, finset_sum_coeff]
  by_cases h_cont_hyp_180 : τ = h
  · subst h
    rw [if_pos rfl, sum_eq_single D]
    · have hE := core_arithmetic_eq_lem_7336 hτ hh (w := D) rfl
      rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
      rw [if_pos rfl, coeff_C_mul_X_pow, hE]
    · intro w _ hw
      rw [if_neg (by omega), coeff_zero]
    · intro hD
      rw [if_pos rfl, coeff_C_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by simp at hD; omega), ite_self]
  · rw [if_neg h_cont_hyp_180, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      have h2 := core_arithmetic_eq_lem_7336 hτ hh hw
      have hp : 0 < ((h : ℤ) - τ) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h_cont_hyp_180))
      rw [← heq] at h2
      omega
    · exact coeff_zero i

end PlacedTensorLiouville.CoreArithmeticNs1266
