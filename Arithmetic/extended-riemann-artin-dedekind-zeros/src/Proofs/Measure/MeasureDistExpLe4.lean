module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureExpLog
public import Proofs.Measure.MeasureZmodLogLe
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem nnreal_le_lem_66 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], AuxNs5511 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.AuxNs3805 sc (Q' α) (st α),
          AuxNs207.aux_sym_7087 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N)
            (auxDef_11928 e (fun α => (J' α).toAuxStruct96.toAuxStruct302) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := log_nnreal_le_lem_26 hS c₁
  obtain ⟨aux_sym_6769, hC⟩ := exp_log_le_lem_47 hS (cN + 1) (by omega)
  refine ⟨max cN aux_sym_6769, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu Q' _ h_step_9956 J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, aux_sym_4200, aux_sym_5417, aux_sym_3898⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_step_10179
  have hR₂' : AuxNs1240 cN sc₂ g := aux_sym_9833.AuxNs1240.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], AuxNs5511 c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have h_step_39703 : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.log_fld_21 α)
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.aux_sym_5686]) c
    exact (mul_le_mul_of_nonneg_right h_step_39703 aux_sym_4786).trans (aux_sym_4200 α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_step_10179 J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q h_step_10179) aux_sym_5417 aux_sym_3898
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H h_step_9956 J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' h_step_9956) aux_sym_5417 aux_sym_3898
  intro X hX
  calc dist _ _ ≤ dist ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y X)
          ((auxDef_11928 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u N).Y X) +
        dist ((auxDef_11928 e (fun α => (J' α).toAuxStruct96.toAuxStruct302) u N).Y X)
          ((auxDef_11928 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end aux_sym_10207.AuxNs124.AuxNs5405
