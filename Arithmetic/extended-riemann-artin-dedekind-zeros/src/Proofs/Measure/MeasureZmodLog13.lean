module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureZmodExpEq3
public import Proofs.Measure.MeasureZmodExpEq2
public import Proofs.Measure.MeasureZmodLogLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {σ : Type}

def zmodDef_181 {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def zmodDef_193 {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem zmod_log_le_lem_16 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → aux_sym_2427} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s : ℝ} (θ : ℝ≥0) (u : AuxStruct302 w (∀ α, ZMod (q α))),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AuxNs149 m k₀ k₁) → (∀ α, (P' α).AuxNs149 m k₀ k₁) → (∀ α, (P α).AuxNs149 m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η K α),
      aux_sym_7087 u (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    AuxNs243 u R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η K) u lo U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₁ α) (aux_sym_9581 h η P' α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 u (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AuxNs462 u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_27043)) + 20 ≤ S₁ → D ≤ aux_sym_4890 / 10 ^ 9 →
    ∃ st : AuxStruct23 w sc h η (Sum.elim (nnrealDef_87 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log aux_sym_4890)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / h_step_27043)) + 20) (o + (20 + 4 * θ) * h_step_27043) (ε + aux_sym_7357.auxDef_10536 sc),
      st.y = aux_sym_7357.auxDef_6047 θ qx u ∧
      (∀ (aux_sym_10384 : σ → ℕ) [∀ i, NeZero (aux_sym_10384 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ aux_sym_10384 i) →
        (∀ i, lo ≤ Real.log (aux_sym_10384 i) ∧ Real.log (aux_sym_10384 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.AuxNs3805 sc (aux_sym_10384 i) (aux_sym_9581 h η P i),
          Le zmodDef_181 (AuxStruct302.aux_decl_151 fun i => (J i).toAuxStruct96.toAuxStruct302) st.y
            ((δ + aux_sym_7357.aux_decl_302 sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ h_step_42203 : ∀ i, ZmodDistLogStruct2 w sc (q₃ i) (aux_sym_9581 h η P i), (∀ i, aux_sym_7357.ZmodNnrealStruct (h_step_42203 i)) →
        Le zmodDef_193 st.y (AuxStruct302.aux_decl_151 fun i => (h_step_42203 i).toAuxStruct302)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) S +
              aux_sym_7357.aux_decl_302 sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := AuxNs3225.zmod_log_le_lem_20
  obtain ⟨c₂, h₂⟩ := AuxNs3225.zmod_log_le_lem_4
  obtain ⟨c₃, h₃⟩ := AuxNs3225.zmod_log_le_lem_19
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ aux_sym_4890 S₁ h_step_27043 s θ u
    h_step_52790 h_step_23208 h_step_53016 h_step_3487 h_step_38321 h_step_25991 h_step_44828 h_step_27050 h_step_44962 h_step_28555 h_step_54587 h_step_1329 h_step_6252 h_step_31891 h_step_7193 h_step_11512 h_step_41667 h_step_16117 h_step_41790 h_step_15052 h_step_2729 h_step_38992 h_step_48503 h_step_177 h_step_4028 aux_sym_8407 h_step_31767 h_step_9276 h_step_19433 h_step_27065 h_step_7011 aux_le_lem_5134 a32 h_step_7995 h_step_47531 h_step_1543 h_step_45400 aux_sym_6691 h_step_15098
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u h_step_52790 h_step_23208 h_step_53016 h_step_3487 h_step_38321 h_step_25991 h_step_44828 h_step_27050 h_step_44962 h_step_28555 h_step_54587 h_step_1329 h_step_6252 h_step_31891 h_step_7193 h_step_11512 h_step_41667 h_step_16117 h_step_41790 h_step_15052 h_step_2729 h_step_38992 h_step_48503 h_step_177 h_step_4028 aux_sym_8407 h_step_31767 h_step_9276 h_step_19433 h_step_27065 h_step_7011 aux_le_lem_5134 a32 h_step_7995 h_step_47531 h_step_1543 h_step_45400 aux_sym_6691 h_step_15098
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u h_step_52790 h_step_23208 h_step_53016 h_step_3487 h_step_38321 h_step_25991 h_step_44828 h_step_27050 h_step_44962 h_step_28555 h_step_54587 h_step_1329 h_step_6252 h_step_31891 h_step_7193 h_step_11512 h_step_41667 h_step_16117 h_step_41790 h_step_15052 h_step_2729 h_step_38992 h_step_48503 h_step_177 h_step_4028 h_step_31767 h_step_9276 h_step_19433 h_step_27065 h_step_7011 aux_le_lem_5134 a32 h_step_7995 h_step_47531 h_step_1543 h_step_45400 h_step_15098
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u h_step_52790 h_step_23208 h_step_53016 h_step_3487 h_step_38321 h_step_25991 h_step_44828 h_step_27050 h_step_44962 h_step_28555 h_step_54587 h_step_1329 h_step_6252 h_step_31891 h_step_7193 h_step_11512 h_step_41667 h_step_16117 h_step_41790 h_step_15052 h_step_2729 h_step_38992 h_step_48503 h_step_177 h_step_4028 h_step_31767 h_step_9276 h_step_19433 h_step_27065 h_step_7011 aux_le_lem_5134 a32 h_step_7995 h_step_47531 h_step_1543 h_step_45400 h_step_15098

end aux_sym_10207.AuxNs200
