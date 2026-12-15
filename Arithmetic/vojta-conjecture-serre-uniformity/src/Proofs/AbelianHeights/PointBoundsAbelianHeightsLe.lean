import Proofs.AbelianHeights.MatrixLinearQuotientsNsProdEq206

noncomputable section
namespace Arithmetic2.PointBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.PointBounds.MatrixLinearQuotientsNs
open Fintype (card)

private theorem abelian_heights_le_lem_222 {S U d : ℝ} {g : ℕ} (hS : 0 ≤ S) (hd : 0 ≤ d)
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

private theorem abelian_heights_le_lem_574 (hL : WittSubspaceStruct50) (B : ℕ) (F : Type) [Field F] [NumberField F]
:
    artinGaloisDef_10 B F + 1 ≤ artinGaloisDef_10 (B + 1) F := by
  obtain ⟨-, h⟩ := hL F
  obtain ⟨h1, hB, hmono⟩ := h B
  obtain ⟨-, hB', -⟩ := h (B + 1)
  have hm := hmono (B + 1) (Nat.le_succ B)
  rw [hB, hB']
  push_cast
  nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem abelian_heights_eq_lem_3092 : IsWittSubspaceEqPred1514 := by
  intro hL E hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  set n := (g + 1) ^ 3 with h_step_hyp_57984
  clear_value n
  have hgn : g + 1 ≤ n := by
    rw [h_step_hyp_57984]
    exact Nat.le_self_pow (by norm_num) _
  have hn : n ≤ 2 ^ 2 ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
  have h_card_le_hyp_198 : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have h_le_hyp_10960 : ∀ i, Bounded2 (2 ^ 2 ^ n) (mvpolyPolyMvpolyDef_34 ρ p q i) := by
    rintro (i | k)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_inj_le_lem_10 (hρ i))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (hgn.trans hn) (abelian_heights_prop_of_mvpoly_poly_lem_82
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_inj_le_lem_10 (hpq k).1) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_inj_le_lem_10 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (mvpolyPolyMvpolyDef_34 ρ p q) h_card_le_hyp_198 h_le_hyp_10960 F (extend_2 x u) _
    (matrix_linear_prop_of_mvpoly_poly_lem_352 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · subst h_step_hyp_57984
    exact .inl ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ _) hb, hz⟩
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hsum : ∑ l, logHeight₁ (extend_2 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, extend_2, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  set S := ∑ l, logHeight₁ (x l)
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (x l)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk : ∀ k, logHeight₁ (u k) ≤ g * S + g * d := by
    intro k
    have h := log_height_finrank_le_of_mvpoly_poly_lem_32 x (hpq k).1 (hpq k).2 (hu k).1 (hu k).2
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h2 : d * (g * Real.log 2) ≤ g * d := by nlinarith [mul_le_mul_of_nonneg_left h_log_eq_hyp_6 hg]
    linarith
  have hU : ∑ k, logHeight₁ (u k) ≤ g * (g * S + g * d) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsum]
  have key := abelian_heights_le_lem_222 hS hd hU
  have h_step_hyp_7972 := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_574 hL (E n) F) hd
  subst h_step_hyp_57984
  push_cast at key h_step_hyp_7972 ⊢
  linarith

end Arithmetic2.PointBounds
