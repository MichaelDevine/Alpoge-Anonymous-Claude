module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Weierstrass.WeierstrassMatrixZmodMem

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open AuxNs3588 in
theorem aux_lem_15814 : auxDef_9812 := by
  intro C hC h_step_48224 h_step_32847 hY hH hE W L M N f a hΔ hL hN hMN h_step_26054 hf t δ hδ hinj
  push_cast
  have aux_sym_9176 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_step_26054.2.1
  have aux_sym_6035 : ∀ i, δ i ∈ Gamma0 M := fun i => aux_mem_lem_171 hMN (hδ i)
  have h_step_38627 := complex_of_weierstrass_lem_3 hE hY hH hΔ hL hM hf h_step_26054
  have h_step_13089 : ∀ τ : ℍ,
      weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a (aux_sym_9510 N • τ)) =
      weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a τ) := fun τ => by
    rw [aux_eq_lem_12421 hE hM hMN hf τ]
  have h_step_37739 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a ((δ i * ρ) • τ)) =
        weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => of_weierstrass_complex_lem_2 hE hY hM hf ha (aux_sym_6035 i) (aux_sym_6035 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5417 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases aux_sym_5204 : 5 ≤ N
  · obtain ⟨w, h_step_31652, h_step_52369, h_step_50958⟩ := h_step_48224 N aux_sym_5204
    obtain ⟨s, hs, h_step_40363⟩ := h_step_32847 N hN
    have hbound := hC N w _ hN h_step_31652 h_step_38627 (fun τ => h_step_52369 _ (aux_mem_lem_2148 N) τ)
      h_step_13089 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg aux_sym_9176 aux_sym_5417
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ aux_sym_8036
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => aux_sym_8036 (by rw [h])
        exact (h_step_37739 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_step_40363 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_step_40363 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_step_50958 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_step_52369 _ (hδ i), h_step_52369 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have aux_sym_9796 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_step_38627 h_step_38627 h_step_13089 h_step_13089 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg aux_sym_9176 aux_sym_5417)
      linarith
    · intro i j hij
      exact (h_step_37739 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end AuxNs3019
