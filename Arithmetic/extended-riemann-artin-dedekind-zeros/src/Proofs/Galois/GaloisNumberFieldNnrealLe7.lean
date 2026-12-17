module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Galois.GaloisNumberFieldZmod3
public import Proofs.Galois.GaloisNumberFieldZmodEqZero
public import Proofs.Galois.GaloisNumberFieldNnrealLe5
public import Proofs.Galois.GaloisNumberFieldDistEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_794 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : aux_sym_4209 L) (k₁ : κ), E.AuxNs2627 m a q →
      E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) := by
  intro aux_sym_6518 k
  obtain ⟨aux_sym_6806, cr, hr⟩ := aux_eq_zero_lem_283 (L := L) (aux_sym_6518 + 2) (k + 1)
  obtain ⟨aux_sym_3011, co, ho⟩ := aux_sym_10207.AuxNs4135.AuxNs4320.aux_sym_8686 hH aux_sym_6518 (aux_sym_6806 + k + 3)
  obtain ⟨cs, hs⟩ := aux_sym_10207.AuxNs4135.AuxNs4320.aux_sym_16 (L := L) aux_sym_6518
  obtain ⟨cm, hm⟩ := aux_sym_10207.AuxNs4135.move (L := L) aux_sym_6518
  refine ⟨aux_sym_3011, max (max cr co) (max cs cm) + aux_sym_6518 + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 h_step_36126 h_step_51257 h_step_19514 h_step_27993 hsA h_step_42946 a k₁ h_step_34073
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_35330 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, h_step_16070, hu0, h_step_51652, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) aux_sym_7739 m q q' X aux_sym_7894 hF Θ s h_step_23016 hsA a k₁ h_step_34073
  obtain ⟨h_step_44927, h_step_54836⟩ :=
    ho E (hE.mono (by omega)) aux_sym_7739 m q q' X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 h_step_36126 h_step_51257 h_step_19514 hsA h_step_42946 a k₁ h_step_34073
  have h_step_27897 := hm E (hE.mono (by omega)) aux_sym_7739 m q q' X aux_sym_7894 hF Θ s h_step_23016 h_step_27993 hsA h_step_42946 k₁
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hZne : E.Z ≠ 0 := h_step_1054.ne'
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_45916 : 0 ≤ E.g.β := le_trans (pow_nonneg aux_sym_4786.le _) E.aux_sym_7415.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916 h_step_1054.le)]
  have h_step_36635 : aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁)))
        (E.S.aux_sym_27 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
          (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)) -
      aux_sym_6129 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁))
        (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
          (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ (E.Z ^ aux_sym_6806)⁻¹ :=
    h_step_44927.trans (inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 (by omega)))
  have h_step_45986 := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 h_step_16070 h_step_51652 hwn h_step_36635
  have hlip := E.S.aux_sym_195.dist_le_lem_147 (E.ℛ.aux_sym_3555 a q (X k₁))
    (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894))
    (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 (E.A • (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁) ⊞₂
          (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
            (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894))))
  have hdist := (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.dist_le_lem_381 E.S.aux_sym_195 _ _).trans h_step_27897
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left h_step_16070 (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have h_step_4416 := mul_le_mul_of_nonneg_left h_step_54836 E.A.coe_nonneg
  rw [mul_neg] at h_step_4416
  have h_step_12450 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.aux_sym_5516
  have aux_sym_6646 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_step_1054.le _)
  have aux_sym_4735 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_12450 aux_sym_6646) h_step_45916
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have aux_sym_8404 : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have aux_sym_2947 : (E.A : ℝ) * (E.Z ^ (aux_sym_6806 + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (aux_sym_6806 + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [aux_sym_8404]
      _ ≤ _ := aux_sym_4735
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (sq_nonneg _)
  have hZT : E.Z ^ (aux_sym_6518 + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (aux_sym_6518 + 2) * E.Z * E.Z ^ k = E.Z ^ (aux_sym_6518 + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + aux_sym_6518 + k + 10) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ ≤ E.sc.T := hE.2.1
  have h_step_53901 : (E.sc.T ^ E.aux_sym_2847)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by have := hE.1; omega))
  have h_step_45431 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ aux_sym_4786.ne'), one_mul]
  have h_step_14050 : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← h_step_45431]
    exact mul_le_mul_of_nonneg_left (E.aux_sym_7415.1.1.1.trans h_step_53901) (pow_nonneg aux_sym_4786.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.aux_sym_5686 (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have aux_sym_10106 : 6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (aux_sym_6518 + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right aux_sym_10106 aux_sym_6646
  have aux_sym_3652 : 2 * E.Z ^ (aux_sym_6518 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (aux_sym_6518 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX h_step_45916
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have h_step_42919 : E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.A • (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁) ⊞₂
          (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
            (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)))) -
      2 * E.Z ^ (aux_sym_6518 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have h_step_44631 : E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (aux_sym_6806 + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.aux_sym_3555 a q (X k₁)) (E.S.aux_sym_344 (E.A • (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁) ⊞₂
          (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
            (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_step_45916 aux_sym_6646
  linarith

end aux_sym_10207.AuxNs3964

end
