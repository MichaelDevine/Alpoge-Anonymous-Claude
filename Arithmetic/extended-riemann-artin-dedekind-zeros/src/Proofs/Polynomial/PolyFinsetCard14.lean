module

public import Proofs.Polynomial.PolyFilterLog6

@[expose] public section

open Finset Polynomial

namespace aux_sym_4249.AuxNs2246

noncomputable def aux_decl_343 (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem coeff_eval_eq_of_poly_lem_4 {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) :
    (R * aux_decl_343 D a).coeff D = R.eval a := by
  rw [aux_decl_343, mul_sum, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), coeff_mul_C]

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def aux_sym_182 (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] :=
  if s = s₀ then aux_decl_343 D (aux_sym_118 j) else aux_sym_9907 j

theorem prod_eq_of_finset_lem_13 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, aux_sym_182 D s₀ s (j s) = (∏ s ∈ S.erase s₀, aux_sym_9907 (j s)) * aux_decl_343 D (aux_sym_118 (j s₀)) := by
  rw [← prod_erase_mul S _ h]
  congr 1
  · exact prod_congr rfl fun s hs => by rw [aux_sym_182, if_neg (ne_of_mem_erase hs)]
  · rw [aux_sym_182, if_pos rfl]

omit [DecidableEq V] in
theorem poly_card_le_of_finset_lem_7 (S : Finset V) (j : V → Fin M) :
    (∏ s ∈ S, aux_sym_9907 (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans <|
    (sum_le_card_nsmul _ _ _ fun s _ => poly_le_lem_81 (j s)).trans_eq (smul_eq_mul _ _)

theorem poly_card_le_of_finset_lem_8 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, aux_sym_182 ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤
      2 * ((S.erase s₀).card * M) := by
  rw [prod_eq_of_finset_lem_13 h, two_mul, aux_decl_343]
  refine natDegree_mul_le.trans (add_le_add (poly_card_le_of_finset_lem_7 _ j) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem card_coeff_eq_of_finset_lem_3 {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, aux_sym_182 ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [prod_eq_of_finset_lem_13 h, coeff_eval_eq_of_poly_lem_4 _ (poly_card_le_of_finset_lem_7 _ j), eval_prod]
  simp_rw [eval_eq_lem_98]
  rw [prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H u hu v aux_sym_6589 => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have key : ∀ w ∈ S, j w = j s₀ := fun w hw =>
    (eq_or_ne w s₀).elim (· ▸ rfl) fun e => H w (mem_erase.mpr ⟨e, hw⟩)
  rw [key u hu, key v aux_sym_6589]

theorem aux_lem_9443 {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  zify [hτ, hh] at hw ⊢
  linear_combination (-2 * ((M : ℤ) - τ)) * hw

theorem sum_eq_lem_539 {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((aux_sym_9907 ρ).coeff k) * X ^ a *
        (C (aux_sym_118 ρ ^ τ) * X ^ b * Q.comp (C (aux_sym_118 ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp_rw [comp, eval₂_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  trans ∑ ρ : Fin N, C ((aux_sym_9907 ρ).coeff k * aux_sym_118 ρ ^ (τ + w)) * (C (Q.coeff w) * X ^ (a + b + m * w))
  · refine sum_congr rfl fun ρ _ => ?_
    simp only [mul_pow, ← C_pow, ← pow_mul, C_mul, pow_add]
    ring
  rw [← sum_mul, ← map_sum, coeff_sum_eq_lem_16 (by have := mem_range.mp hw; omega)]
  split_ifs <;> simp

theorem coeff_sum_eq_of_poly_lem_31 {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((aux_sym_9907 ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (aux_sym_118 ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (aux_sym_118 ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [sum_eq_lem_539 _ _ _ _ Q hQ, finset_sum_coeff]
  by_cases h_step_37908 : τ = h
  · subst h
    rw [if_pos rfl, sum_eq_single D]
    · have hE := aux_lem_9443 hτ hh (w := D) rfl
      rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
      rw [if_pos rfl, coeff_C_mul_X_pow, hE]
    · intro w _ hw
      rw [if_neg (by omega), coeff_zero]
    · intro hD
      rw [if_pos rfl, coeff_C_mul_X_pow,
        coeff_eq_zero_of_natDegree_lt (by simp at hD; omega), ite_self]
  · rw [if_neg h_step_37908, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      have h2 := aux_lem_9443 hτ hh hw
      have hp : 0 < ((h : ℤ) - τ) ^ 2 :=
        sq_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h_step_37908))
      rw [← heq] at h2
      omega
    · exact coeff_zero i

end aux_sym_4249.AuxNs2246
