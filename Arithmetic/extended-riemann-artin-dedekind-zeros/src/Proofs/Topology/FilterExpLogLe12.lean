module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Topology.ZmodFilterExpLe
public import Proofs.Topology.ZmodFilterDistBijective
public import Proofs.Topology.FilterExpLogLe17
public import Proofs.General.Nnreal32
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

theorem nnreal_card_le_lem_3 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (AuxStruct196 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q ((auxDef_12788 η m α.2).aux_sym_3831 h η),
          Le (zmodFinsetDef_27 𝓔 N Q) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
            (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
          Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) e₁) →
      AuxNs462 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) S Λ e → AuxNs243 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) R' D o →
      aux_sym_7357.AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le zmodDef_292 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (e₁ + aux_sym_7357.aux_decl_302 sc 9)) ∧
        AuxNs462 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) S (Λ + 2) (e + aux_sym_7357.aux_decl_302 sc 9) ∧
        AuxNs243 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := AuxNs2239.exp_log_le_lem_129 hH
  obtain ⟨u₀, hU⟩ := AuxNs2239.exp_log_le_lem_43 hH
  obtain ⟨r₀, h_step_7053⟩ := AuxNs2239.exp_log_le_lem_21 hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce aux_sym_8737 cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) aux_sym_8737 cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) aux_sym_8737 cs
  obtain ⟨C₃, c₃, h₃⟩ := h_step_7053 ce (le_of_max_le_right (le_of_max_le_right hce)) aux_sym_8737 cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 aux_sym_5587 aux_sym_9345 aux_sym_7683 aux_sym_515 aux_sym_1594 aux_sym_428 AuxNs953 AuxNs3086 AuxNs825 NumberFieldMvpolyNs17
    aux_sym_9532 MvpolyMatrixNs18 IntermediateFieldNumberFieldNs25 h_step_26620 h_step_12546 h_step_12044 h_step_51495
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.fld_220.trans hS.aux_sym_4392.aux_sym_9024)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.aux_sym_4140.1
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.aux_sym_4392.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.aux_sym_1209
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 := by positivity
  have h_step_36639 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36435 hc') hpre) H1
  have h_step_7351 : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q ((auxDef_12788 η m α.2).aux_sym_3831 h η),
        Le (zmodFinsetDef_27 𝓔 N Q) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
          (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
    intro c' Q _ hk _ hlo aux_sym_10764 J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine h_step_26620 Q hk (le_trans H1 ?_) hlo aux_sym_10764 J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h_step_40384 := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_36639 c₁ (le_max_left _ _)) H2 aux_sym_5587 aux_sym_9345 aux_sym_7683 aux_sym_515 aux_sym_1594 aux_sym_428 AuxNs953 AuxNs3086 AuxNs825 NumberFieldMvpolyNs17 aux_sym_9532 MvpolyMatrixNs18 IntermediateFieldNumberFieldNs25 (h_step_7351 c₁) h_step_12546 h_step_12044 h_step_51495
  have aux_sym_10408 := h₂ B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_36639 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 aux_sym_5587 aux_sym_9345 aux_sym_7683 aux_sym_515 aux_sym_1594 aux_sym_428 AuxNs953 AuxNs3086 AuxNs825 NumberFieldMvpolyNs17 aux_sym_9532 MvpolyMatrixNs18 IntermediateFieldNumberFieldNs25
    (h_step_7351 c₂) h_step_12546 h_step_12044 h_step_51495
  have aux_sym_2561 := h₃ B x w sc h η ε Θ m κ kl aux_sym_2565 N R h_step_40384 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_36639 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 aux_sym_5587 aux_sym_9345 aux_sym_7683 aux_sym_515 aux_sym_1594 aux_sym_428 AuxNs953 AuxNs3086 AuxNs825 NumberFieldMvpolyNs17 aux_sym_9532 MvpolyMatrixNs18 IntermediateFieldNumberFieldNs25
    (h_step_7351 c₃) h_step_12546 h_step_12044 h_step_51495
  refine ⟨?_, aux_sym_10408, aux_sym_2561.1, ?_⟩
  · intro Q _ hQ aux_sym_5417 J
    refine aux_lem_29511 (A Q hQ aux_sym_5417 J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC NumberFieldMvpolyNs17
    gcongr
  · refine aux_lem_32701 aux_sym_2561.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end aux_sym_10207.Base
