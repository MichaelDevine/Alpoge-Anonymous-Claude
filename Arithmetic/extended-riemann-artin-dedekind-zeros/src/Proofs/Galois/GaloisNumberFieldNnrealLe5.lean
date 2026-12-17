module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldZmodLe6
public import Proofs.Galois.GaloisNumberFieldZmodLe5

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135.AuxNs4320

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_8686 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : aux_sym_4209 L) (k₁ : κ), E.AuxNs2627 m a q →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁))) (E.S.aux_sym_27 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
               (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)) -
               aux_sym_6129 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁)) (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
               (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (E.ℛ.aux_sym_3555 a q (X k₁)) (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
          (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by
  intro aux_sym_6518 k
  obtain ⟨k', cr, hr⟩ := AuxNs3976.finset_le_lem_12 (L := L) aux_sym_6518 (k + 1)
  obtain ⟨cl, hl⟩ := AuxNs3976.aux_lem_33412 (L := L) aux_sym_6518
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 h_step_36126 h_step_51257 h_step_19514 hsA h_step_42946 a k₁ h_step_34073
  have h_step_36781 : cr ≤ max cr cl + k + 10 := by omega
  have aux_sym_446 : cl ≤ max cr cl + k + 10 := by omega
  have h_step_16128 : E.AuxNs2627 m (Θ (aux_sym_7739 k₁)) q := ⟨h_step_34073.1, h_step_34073.2.1, h_step_34073.2.2.1, h_step_23016 _, h_step_34073.2.2.2.2⟩
  have h1 := hr E (hE.mono h_step_36781) aux_sym_7739 m q q' X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 h_step_36126 h_step_51257 h_step_19514 hsA h_step_42946 k₁
  have h2 := hl E (hE.mono aux_sym_446) aux_sym_7739 m q q' X aux_sym_7894 hF Θ s h_step_23016 hsA h_step_42946 (Θ (aux_sym_7739 k₁)) k₁ h_step_16128
  have h3 := hl E (hE.mono aux_sym_446) aux_sym_7739 m q q' X aux_sym_7894 hF Θ s h_step_23016 hsA h_step_42946 a k₁ h_step_34073
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have aux_sym_9278 : (E.sc.T ^ E.aux_sym_2847)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.aux_sym_7415.1.1.1.trans aux_sym_9278) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ aux_sym_4786.ne'), one_mul]
  have h_step_37116 : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos h_step_1054 _) ((pow_le_pow_right₀ aux_sym_1266 (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have aux_sym_6646 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_step_1054.le _)
  have h_step_43049 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg h_step_1054.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_12450 : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.aux_sym_5516)
    have h := mul_le_mul_of_nonneg_left h_step_12450 aux_sym_6646
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end aux_sym_10207.AuxNs4135.AuxNs4320

end
