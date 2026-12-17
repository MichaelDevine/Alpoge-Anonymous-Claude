module
public import Proofs.Matrix.MatrixDetComplexEq23
public import Proofs.Matrix.MatrixComplexNormEq2
public import Proofs.MvPolynomial.MvpolyMatrixComplex42

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

theorem card_eq_lem_184 (g : ℕ) : Fintype.card (aux_sym_10374 g 2) = 4 ^ g := by
  simp only [aux_sym_10374, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

theorem matrix_complex_le_lem_3 (g : ℕ) {c : ℝ} (hc : 0 < c) (T r : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
      ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, AuxNs5505 σ →
        ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r ≤ C * ‖auxDef_8630 M τ‖ ^ T := by
  obtain ⟨M₁, K, hK, aux_sym_8976⟩ := matrix_complex_le_lem_15 g hc
  obtain ⟨C₂, hθ⟩ := matrix_complex_le_lem_6 g hc
  obtain ⟨C₁, c', hc', hχ⟩ := matrix_complex_le_lem_20 g hc
  refine ⟨max M₁ ⌈K * T / c'⌉₊, fun M hM h_step_7816 h4 => ?_⟩
  obtain ⟨C₃, h_step_28926, hW⟩ := aux_sym_8976 M (le_trans (le_max_left _ _) h_step_7816)
  have h_step_17673 : K * T / (M : ℝ) ^ 2 ≤ c' := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : K * T / c' ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) h_step_7816)
    have h3 : c' * (M : ℝ) ≤ c' * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc'.le
    rw [div_le_iff₀ hc'] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T, fun τ hτ σ hσ => ?_⟩
  have ht : 0 ≤ matrixComplexSumDef_3 τ := Finset.sum_nonneg fun j _ => hc.le.trans (hτ.2.2.1 j)
  have aux_sym_4200 : Real.exp (-c' * matrixComplexSumDef_3 τ) ≤ Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ^ T := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (T : ℝ) * (-K * matrixComplexSumDef_3 τ / M ^ 2) = -(K * T / M ^ 2) * matrixComplexSumDef_3 τ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right h_step_17673 ht]
  have hχ' : ‖matrixComplexProdDef_3 M τ σ‖ ≤ max C₁ 0 * Real.exp (-c' * matrixComplexSumDef_3 τ) :=
    (hχ M hM h4 τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_step_23956 : ‖matrixComplexDef_138 M τ‖ ^ r ≤ max C₂ 0 ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) ((hθ M τ hτ).trans (le_max_left _ _)) r
  have hW' : (C₃ * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2)) ^ T ≤ ‖auxDef_8630 M τ‖ ^ T :=
    pow_le_pow_left₀ (by positivity) (hW τ hτ) T
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_step_12566 : 0 < C₃ ^ T := pow_pos h_step_28926 T
  calc ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r
      ≤ max C₁ 0 * Real.exp (-c' * matrixComplexSumDef_3 τ) * max C₂ 0 ^ r :=
        mul_le_mul hχ' h_step_23956 (by positivity) (mul_nonneg hC₁ (Real.exp_pos _).le)
    _ ≤ max C₁ 0 * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ^ T * max C₂ 0 ^ r := by gcongr
    _ = max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * (C₃ * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2)) ^ T := by
        rw [mul_pow]; field_simp
    _ ≤ max C₁ 0 * max C₂ 0 ^ r / C₃ ^ T * ‖auxDef_8630 M τ‖ ^ T :=
        mul_le_mul_of_nonneg_left hW' (by positivity)

theorem AuxNs5505.conj {M : ℕ} {σ : aux_sym_10374 g 2 → aux_sym_10374 g M} (hσ : AuxNs5505 σ)
    (e : Equiv.Perm (aux_sym_10374 g M)) (e' : Equiv.Perm (aux_sym_10374 g 2))
    (he : ∀ a s, auxDef_11568 a s → auxDef_11568 (e a) (e' s)) :
    AuxNs5505 fun s => e (σ (e'.symm s)) := fun s => by
  have h := he _ _ (hσ (e'.symm s))
  rwa [Equiv.apply_symm_apply] at h

theorem norm_eq_of_matrix_complex_lem_5 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ}
    (e : Equiv.Perm (aux_sym_10374 g M)) (e' : Equiv.Perm (aux_sym_10374 g 2))
    (hθ : ∀ a, ‖matrixComplexDef_138 M τ a‖ = μ * ‖matrixComplexDef_138 M τ' (e a)‖)
    (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    ‖matrixComplexProdDef_3 M τ σ‖ = μ ^ 4 ^ g * ‖matrixComplexProdDef_3 M τ' fun s => e (σ (e'.symm s))‖ := by
  rw [matrixComplexProdDef_3, matrixComplexProdDef_3, norm_prod, norm_prod, Finset.prod_congr rfl fun s _ => hθ (σ s),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_eq_lem_184]
  congr 1
  exact Fintype.prod_equiv e' _ _ fun s => by rw [Equiv.symm_apply_apply]

theorem norm_le_of_complex_lem_44 {ι ι' : Type*} [Fintype ι] [Fintype ι'] {x : ι → ℂ} {y : ι' → ℂ} {μ : ℝ}
    (hμ : 0 ≤ μ) (e : ι → ι') (h : ∀ a, ‖x a‖ = μ * ‖y (e a)‖) : ‖x‖ ≤ μ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hμ (norm_nonneg _))).2 fun a => by
    rw [h a]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) hμ

theorem norm_le_of_matrix_complex_lem_5 {M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ} {μ : ℝ} (hμ : 0 < μ)
    (e : Equiv.Perm (aux_sym_10374 g M))
    (hW : ∀ f : Frame g M, ‖auxDef_8630 M τ f‖ = μ ^ auxDef_4242 g * ‖auxDef_8630 M τ' (e ∘ f)‖) :
    μ ^ auxDef_4242 g * ‖auxDef_8630 M τ'‖ ≤ ‖auxDef_8630 M τ‖ := by
  have hk : 0 < μ ^ auxDef_4242 g := pow_pos hμ _
  rw [← le_div_iff₀' hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk.le)).2 fun f => ?_
  rw [le_div_iff₀' hk]
  have hf : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  have h := hW (e.symm ∘ f)
  rw [hf] at h
  rw [← h]
  exact norm_le_pi_norm _ _
theorem matrix_complex_le_lem_14 (h : matrixComplexNormDef_8) (g T r : ℕ) (hr : 4 ^ g + r = auxDef_4242 g * T) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, AuxNs5505 σ →
        ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r ≤ C * ‖auxDef_8630 M τ‖ ^ T := by
  obtain ⟨c, hc, h_step_23599⟩ := h g
  obtain ⟨M₀, h_step_7816⟩ := matrix_complex_le_lem_3 g hc T r
  refine ⟨M₀, fun M hM h_step_24407 h4 => ?_⟩
  obtain ⟨C, hC⟩ := h_step_7816 M hM h_step_24407 h4
  refine ⟨max C 0, fun τ hτ σ hσ => ?_⟩
  obtain ⟨τ', μ, e, e', hτ', hμ, he, hθ, hW⟩ := h_step_23599 M hM h4 τ hτ
  have hχ := norm_eq_of_matrix_complex_lem_5 e e' hθ σ
  have h_step_14683 : ‖matrixComplexDef_138 M τ‖ ^ r ≤ μ ^ r * ‖matrixComplexDef_138 M τ'‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_complex_lem_44 hμ.le e hθ) r
  have h_step_54597 : (μ ^ auxDef_4242 g * ‖auxDef_8630 M τ'‖) ^ T ≤ ‖auxDef_8630 M τ‖ ^ T :=
    pow_le_pow_left₀ (mul_nonneg (pow_pos hμ _).le (norm_nonneg _)) (norm_le_of_matrix_complex_lem_5 hμ e hW) T
  have aux_sym_9176 : 0 ≤ max C 0 := le_max_right _ _
  have h_step_7688 := (hC τ' hτ' _ (hσ.conj e e' he)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg (auxDef_8630 M τ')) T))
  have h_step_38656 : 0 ≤ μ ^ 4 ^ g := (pow_pos hμ _).le
  have h_step_49709 : 0 ≤ μ ^ (auxDef_4242 g * T) := (pow_pos hμ _).le
  calc ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r
      ≤ μ ^ 4 ^ g * ‖matrixComplexProdDef_3 M τ' fun s => e (σ (e'.symm s))‖ *
          (μ ^ r * ‖matrixComplexDef_138 M τ'‖ ^ r) := by
        rw [hχ]; exact mul_le_mul_of_nonneg_left h_step_14683 (mul_nonneg h_step_38656 (norm_nonneg _))
    _ = μ ^ (auxDef_4242 g * T) *
          (‖matrixComplexProdDef_3 M τ' fun s => e (σ (e'.symm s))‖ * ‖matrixComplexDef_138 M τ'‖ ^ r) := by
        rw [← hr, pow_add]; ring
    _ ≤ μ ^ (auxDef_4242 g * T) * (max C 0 * ‖auxDef_8630 M τ'‖ ^ T) :=
        mul_le_mul_of_nonneg_left h_step_7688 h_step_49709
    _ = max C 0 * (μ ^ auxDef_4242 g * ‖auxDef_8630 M τ'‖) ^ T := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ max C 0 * ‖auxDef_8630 M τ‖ ^ T := mul_le_mul_of_nonneg_left h_step_54597 aux_sym_9176

end aux_sym_5167.aux_sym_6953
