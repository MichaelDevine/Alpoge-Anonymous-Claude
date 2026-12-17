module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureExpLog
public import Proofs.Measure.MeasureZmodDist12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1255

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem zmod_dist_eq_zero_lem_5 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : aux_sym_1797 → Box Q₂) (a₂ : w.A.M.F),
          AuxNs2909 (fun o => (B' o, Z o, D o)) ∧ a₂.aux_sym_181 = 0 ∧
          aux_sym_34 (aux_sym_352 (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
              aux_sym_9505 w.A.toAuxStruct53 D) (a₂ ⊞₂ aux_sym_9505 w.A.toAuxStruct53 D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := aux_sym_10207.AuxNs124.AuxNs6707.zmod_dist_le_lem_10 hS c₁
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs124.exp_log_le_lem_47 hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS aux_sym_6769, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u hu B' Z h_step_10233 => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, aux_sym_4200, aux_sym_5417, aux_sym_3898⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_step_10179
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_39703 : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (h_step_10179.log_fld_21 α)
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.aux_sym_5686]) c
    exact (mul_le_mul_of_nonneg_right h_step_39703 aux_sym_4786).trans (aux_sym_4200 α)
  obtain ⟨D, hD, h_step_44711⟩ := aux_lem_9289 (Box Q₂) h_step_10233.1
  have hP : AuxNs2909 (aux_sym_352 D (aux_sym_352 B' Z)) := aux_sym_3104.2 ⟨hD, h_step_10233, h_step_44711⟩
  have hU : AuxNs2909 (fun o => (B' o, Z o, D o)) :=
    hP.comp (aux_lem_18682 ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have h_step_45126 := Indep.aux_sym_4519 hD h_step_44711
    (fun aux_sym_490 : Box Q × Box N => Equiv.addRight (fun α => ((aux_sym_490.1 α).val : ZMod (Q₂ α))))
  have hV : AuxNs2909 (aux_sym_352 (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    aux_sym_3104.2 ⟨h_step_45126.1, aux_sym_1069.aux_sym_10511 h_step_10233,
      Indep.mono h_step_45126.2 (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_lem_24822 (aux_sym_352 B' Z) (fun aux_sym_490 : Box Q × Box N => aux_sym_490.2))⟩
  have hW : AuxNs2909 (fun o => zmodDef_292 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp aux_lem_29417
  refine ⟨Q₂, hQ₂, D, (zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).Y
    (fun o => zmodDef_292 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).mean _ hW, ?_, ?_⟩
  · exact aux_sym_34.mono ((zmodDef_145 e (fun α => (J₂ α).toAuxStruct96.toAuxStruct302) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => zmodDef_292 p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_step_10179 J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle aux_sym_5417 aux_sym_3898 B' Z D hU

end aux_sym_10207.AuxNs124.AuxNs1255
