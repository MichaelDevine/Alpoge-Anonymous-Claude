module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart6
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEq
public import Proofs.PolynomialRings.AbelianHeightsMatrixNormExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem matrix_card_norm_exists_lem (g : ℕ) : Fintype.card (CoreArithmeticNs3768 g 2) = 4 ^ g := by
  simp only [CoreArithmeticNs3768, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem norm_le_of_matrix_lem (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
      ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, CombinatoricsGraphNs862 σ →
        ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r ≤ C * ‖matrixDetMatrixDef_8 M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := matrix_exp_norm_le_lem_4 g hc
  obtain ⟨C₂, hθ⟩ := matrix_norm_le_lem_6 g hc
  obtain ⟨C₁, c', hc', hχ⟩ := exp_norm_le_of_matrix_lem_16 g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM h_step_hyp_8892 h4 => ?_⟩
  obtain ⟨C₃, h_lt_hyp_1176, hW⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 M (le_trans (le_max_left _ _) h_step_hyp_8892)
  have h_step_hyp_19976 : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) h_step_hyp_8892)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ matrixSumMatrixDef_2 τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have matrix_linear_eq_lem_5150 : Real.exp (-c' * matrixSumMatrixDef_2 τ) ≤ Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * matrixSumMatrixDef_2 τ / M ^ 2) = -(K * T / M ^ 2) * matrixSumMatrixDef_2 τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_19976 ht]
  have hχ' : ‖prodMatrixDef_2 M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * matrixSumMatrixDef_2 τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_step_hyp_27092 : ‖matrixDef_668 M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2)) ^ T ≤ ‖matrixDetMatrixDef_8 M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_lt_hyp_474 : 0 < C₃ ^ T := pow_pos h_lt_hyp_1176 T
  calc ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * matrixSumMatrixDef_2 τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' h_step_hyp_27092 (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖matrixDetMatrixDef_8 M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem CombinatoricsGraphNs862.conj {M : ℕ} {σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M} (hσ : CombinatoricsGraphNs862 σ)
    (e : Equiv.Perm (CoreArithmeticNs3768 g M)) (e' : Equiv.Perm (CoreArithmeticNs3768 g 2))
    (he : ∀ a s, IsCombinatoricsGraphEqPred28 a s → IsCombinatoricsGraphEqPred28 (e a) (e' s)) :
    CombinatoricsGraphNs862 fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem norm_eq_of_matrix_lem_34 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (CoreArithmeticNs3768 g M)) (e' : Equiv.Perm (CoreArithmeticNs3768 g 2))
    (hθ : ∀ a, ‖matrixDef_668 M τ a‖ = μ * ‖matrixDef_668 M τ' (e a)‖)
    (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    ‖prodMatrixDef_2 M τ σ‖ = μ ^ 4 ^ g * ‖prodMatrixDef_2 M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [prodMatrixDef_2, prodMatrixDef_2, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, matrix_card_norm_exists_lem]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem norm_le_lem_254 {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem norm_le_of_matrix_lem_22 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (CoreArithmeticNs3768 g M))
    (hW : ∀ f : Frame g M, ‖matrixDetMatrixDef_8 M τ f‖ = μ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ' (e ∘ f)‖) :
    μ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ'‖ ≤ ‖matrixDetMatrixDef_8 M τ‖ := by
  have hk : 0 < μ ^ abelianHeightsDef_282 g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem norm_le_of_matrix_lem_32 (h : IsMatrixNormExistsPred2) (g T r : ℕ) (hr : 4 ^ g + r = abelianHeightsDef_282 g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, CombinatoricsGraphNs862 σ →
        ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r ≤ C * ‖matrixDetMatrixDef_8 M τ‖ ^ T := by
  obtain ⟨c, hc, h_step_hyp_26672⟩ := h g
  obtain ⟨M₀, h_step_hyp_8892⟩ := norm_le_of_matrix_lem g hc T r
  refine ⟨M₀, fun M hM h_le_hyp_6800 h4 => ?_⟩
  obtain ⟨C, hC⟩ := h_step_hyp_8892 M hM h_le_hyp_6800 h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := h_step_hyp_26672 M hM h4 τ hτ
  have hχ := norm_eq_of_matrix_lem_34 e e' hθ σ
  have h_norm_le_hyp_48 : ‖matrixDef_668 M τ‖ ^ r ≤ μ ^ r * ‖matrixDef_668 M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_254 hμ.le e hθ) r
  have h_norm_le_hyp_174 : (μ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ'‖) ^ T ≤ ‖matrixDetMatrixDef_8 M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (norm_le_of_matrix_lem_22 hμ e hW) T
  have val_fld_5594 : 0 ≤ max C 0 := le_max_right _ _
  have h_eq_hyp_1326 := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (matrixDetMatrixDef_8 M τ')) T))
  have h_le_hyp_10830 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have h_le_hyp_13728 : 0 ≤ μ ^ (abelianHeightsDef_282 g * T) := (pow_pos hμ _).le
  calc ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖prodMatrixDef_2 M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖matrixDef_668 M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left h_norm_le_hyp_48 (mul_nonneg h_le_hyp_10830 (norm_nonneg _))
    _ = μ ^ (abelianHeightsDef_282 g * T) *
          (‖prodMatrixDef_2 M τ' fun s => e (σ (e'.symm s))‖ * ‖matrixDef_668 M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (abelianHeightsDef_282 g * T) * (max C 0 * ‖matrixDetMatrixDef_8 M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_1326 h_le_hyp_13728
    _ = max C 0 * (μ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖matrixDetMatrixDef_8 M τ‖ ^ T := mul_le_mul_of_nonneg_left h_norm_le_hyp_174 val_fld_5594

end Arithmetic2.AbelianHeights
