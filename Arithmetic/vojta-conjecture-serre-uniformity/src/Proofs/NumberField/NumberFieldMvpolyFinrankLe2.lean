import Proofs.NumberField.NumberFieldMvpolyFinrankEq10

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.AuxNs395.AuxNs5905
open Fintype (card)

private theorem aux_le_lem_1717 {S U d : ℝ} {g : ℕ} (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hU : U ≤ g * (g * S + g * d)) :
    1 / (((g + 1) ^ 3 : ℕ) + 1 : ℝ) * (S + U) ≤ 1 / (g + 1) * S + d := by
  push_cast
  set c : ℝ := (g : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg g
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  set T := S / (c + 1)
  have hT : 0 ≤ T := div_nonneg hS hc1.le
  have hST : S = T * (c + 1) := by simp only [T]; field_simp
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), one_div_mul_eq_div]
  change S + U ≤ (T + d) * ((c + 1) ^ 3 + 1)
  rw [hST] at hU ⊢
  nlinarith [mul_nonneg hT hc, mul_nonneg (mul_nonneg hT hc) hc, mul_nonneg hc hc,
    mul_nonneg (mul_nonneg hc hc) hc, mul_nonneg hd hc, mul_nonneg (mul_nonneg hd hc) hc,
    mul_nonneg (mul_nonneg (mul_nonneg hd hc) hc) hc]

private theorem le_of_number_field_lem_64 (hL : numberFieldDef_42) (B : ℕ) (F : Type) [Field F] [NumberField F]
:
    auxDef_26 B F + 1 ≤ auxDef_26 (B + 1) F := by
  obtain ⟨-, h⟩ := hL F
  obtain ⟨h1, hB, hmono⟩ := h B
  obtain ⟨-, hB', -⟩ := h (B + 1)
  have hm := hmono (B + 1) (Nat.le_succ B)
  rw [hB, hB']
  push_cast
  nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem aux_lem_31764 : auxDef_13436 := by
  intro hL E hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  set n := (g + 1) ^ 3 with h_step_51294
  clear_value n
  have hgn : g + 1 ≤ n := by
    rw [h_step_51294]
    exact Nat.le_self_pow (by norm_num) _
  have hn : n ≤ 2 ^ 2 ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
  have h_step_24792 : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have h_step_39170 : ∀ i, aux_sym_388 (2 ^ 2 ^ n) (aux_sym_1071 ρ p q i) := by
    rintro (i | k)
    · exact aux_sym_6714 (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
        (aux_sym_10023 aux_injective_lem_351 (hρ i))
    · exact aux_sym_6714 (hgn.trans hn) (of_mvpoly_lem_369
        (aux_sym_10023 aux_injective_lem_351 (hpq k).1) (aux_sym_10023 aux_injective_lem_351 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (aux_sym_1071 ρ p q) h_step_24792 h_step_39170 F (aux_sym_383 x u) _
    (of_mvpoly_aeval_lem_24 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · subst h_step_51294
    exact .inl ⟨H, hH, aux_sym_6714 (Nat.le_succ _) hb, hz⟩
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hsum : ∑ l, logHeight₁ (aux_sym_383 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, aux_sym_383, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  set S := ∑ l, logHeight₁ (x l)
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (x l)
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk : ∀ k, logHeight₁ (u k) ≤ g * S + g * d := by
    intro k
    have h := finrank_log_le_of_mvpoly_lem_3 x (hpq k).1 (hpq k).2 (hu k).1 (hu k).2
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h2 : d * (g * Real.log 2) ≤ g * d := by nlinarith [mul_le_mul_of_nonneg_left h_step_11388 hg]
    linarith
  have hU : ∑ k, logHeight₁ (u k) ≤ g * (g * S + g * d) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsum]
  have key := aux_le_lem_1717 hS hd hU
  have h_step_7003 := mul_le_mul_of_nonneg_left (le_of_number_field_lem_64 hL (E n) F) hd
  subst h_step_51294
  push_cast at key h_step_7003 ⊢
  linarith

end aux_sym_5167.AuxNs395
