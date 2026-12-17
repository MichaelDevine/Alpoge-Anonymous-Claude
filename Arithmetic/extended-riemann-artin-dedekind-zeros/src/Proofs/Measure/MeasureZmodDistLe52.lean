module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasurableMeasureMatrixLe2
public import Proofs.Measure.MeasureZmodDistEqZero2
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureNnreal6
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem sqrt_le_lem_33 {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have aux_sym_9449 : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have h_step_26073 : 1 ≤ P * t := by nlinarith
  have aux_sym_4153 : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ h_step_26073
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have aux_sym_4050 : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ aux_sym_4050]
    nlinarith
  have aux_sym_7472 : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt aux_sym_7472
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left aux_sym_4153 ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one aux_sym_9449]
    linarith
  have aux_sym_10106 : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem dist_nnreal_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
        dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
            aux_sym_9505 w.A.toAuxStruct53 B')
          ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := AuxNs1255.nnreal_le_lem_31 hS (2 * c₁ + 4)
  obtain ⟨c₃, h_step_33833⟩ := AuxNs1255.zmod_dist_eq_zero_lem_5 hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_10233
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_step_10233
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, h_step_13395, hd⟩ :=
    h_step_33833 c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_step_10233
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hB' : AuxNs2909 B' := (aux_sym_3104.1 h_step_10233).1
  have hV : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) :=
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ h_step_10233
  set a := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) with h_step_1021
  have ha : a.aux_sym_181 = 0 := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).mean _ hV
  have aux_sym_8343 : aux_sym_34 (aux_sym_352 B' Z) a := by
    refine ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    show zmodDef_292 (B' ω) (Z ω) = zmodDef_292 (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z = aux_decl_921 Z (a ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') := by
    unfold auxDef_11928
    rw [AuxStruct302.aux_eq_lem_10801 _ B' Z h_step_10233]
    show aux_decl_921 Z (a ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B') = _
    rw [one_smul]
  have h_step_13266 := (aux_sym_10207.AuxNs204.dist_sqrt_le_lem w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha aux_sym_8343 ha₂ h_step_13395 hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : aux_sym_4249.aux_sym_1256.H B' ≤ sc.T ^ 2 := by
    rw [log_card_eq_lem_8 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_step_53213 : Real.sqrt (aux_sym_4249.aux_sym_1256.H B') ≤ sc.T :=
    calc Real.sqrt (aux_sym_4249.aux_sym_1256.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine h_step_13266.trans ?_
  have aux_sym_5406 : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [aux_sym_5406]
  exact sqrt_le_lem_33 hT (one_le_pow₀ aux_sym_9572) (Real.sqrt_nonneg _) h_step_53213

end aux_sym_10207.AuxNs124.AuxNs5405
