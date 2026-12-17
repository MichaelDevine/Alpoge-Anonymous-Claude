import Proofs.WittVector.WittNumberFieldMvpoly54
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167

theorem aux_lem_31600 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : wittNumberFieldMvpolyDef_16 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 aux_sym_5952).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem aux_lem_18151 : auxDef_13271 := by
  intro B aux_sym_10515 hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 aux_sym_10106
  have hsq : k * k ≤ aux_sym_10515 k := by rw [← pow_two]; exact hO.1 k
  have h_step_3248 : k ≤ aux_sym_10515 k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans h_step_3248) (aux_sym_10106.trans h_step_3248)
  refine aux_lem_31600 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 aux_sym_10106 hC) ?_ ?_
  · unfold aux_decl_962
    nlinarith [Nat.zero_le (B (aux_sym_10515 k)), Nat.zero_le (aux_sym_10515 k)]
  · unfold aux_decl_962
    nlinarith [Nat.zero_le (B (aux_sym_10515 k)), Nat.zero_le (aux_sym_10515 k)]

end aux_sym_4781.AuxNs4098
