module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMemPart5

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open AbelianHeightsNs306 in
theorem core_arithmetic_le_lem_3276 : IsAbelianHeightsEqPred806 := by
  intro C hC h_eq_hyp_8428 h_card_hyp_106 hY hH hE W L M N f a hΔ hL hN hMN h_mvpoly_poly_hyp_76 hf t δ hδ hinj
  push_cast
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_mvpoly_poly_hyp_76.2.1
  have prop_fld_1244 : ∀ i, δ i ∈ Gamma0 M := fun i => abelian_heights_mem_lem_6 hMN (hδ i)
  have h_eq_hyp_6730 := abelian_heights_eq_lem_2092 hE hY hH hΔ hL hM hf h_mvpoly_poly_hyp_76
  have h_step_hyp_14840 : ∀ τ : ℍ,
      derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a (matrixDetDef_74 N • τ)) =
      derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a τ) := fun τ => by
    rw [abelian_heights_eq_lem_2414 hE hM hMN hf τ]
  have h_ne_hyp_308 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a ((δ i * ρ) • τ)) =
        derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => abs_eq_lem_328 hE hY hM hf ha (prop_fld_1244 i) (prop_fld_1244 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases val_fld_3076 : 5 ≤ N
  · obtain ⟨w, h_step_hyp_35872, h_mem_hyp_4074, h_step_hyp_57582⟩ := h_eq_hyp_8428 N val_fld_3076
    obtain ⟨s, hs, h_step_hyp_45714⟩ := h_card_hyp_106 N hN
    have hbound := hC N w _ hN h_step_hyp_35872 h_eq_hyp_6730 (fun τ => h_mem_hyp_4074 _ (abelian_heights_mem_lem_112 N) τ)
      h_step_hyp_14840 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg val_fld_5594 diff_on_diff_exists_lem_8
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ coeff_ne_zero_of_val_lem
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => coeff_ne_zero_of_val_lem (by rw [h])
        exact (h_ne_hyp_308 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_step_hyp_45714 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_step_hyp_45714 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_step_hyp_57582 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_mem_hyp_4074 _ (hδ i), h_mem_hyp_4074 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have val_fld_5996 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_eq_hyp_6730 h_eq_hyp_6730 h_step_hyp_14840 h_step_hyp_14840 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg val_fld_5594 diff_on_diff_exists_lem_8)
      linarith
    · intro i j hij
      exact (h_ne_hyp_308 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries
