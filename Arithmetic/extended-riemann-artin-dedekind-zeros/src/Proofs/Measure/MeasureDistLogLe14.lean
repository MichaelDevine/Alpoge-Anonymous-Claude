module
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureZmodDistLe52
public import Proofs.Measure.MeasureZmodDistLe29
public import Proofs.Measure.MeasureNnrealCardLe
public import Proofs.Measure.MeasureZmodLogEq3
public import Proofs.Measure.MeasureDistExpLe4
public import Proofs.Measure.MeasureZmodDist10
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem dist_nnreal_le_lem_18 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
        dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
            aux_sym_9505 w.A.toAuxStruct53 B')
          ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z →
        |aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 - nnrealSumDef_5 sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z → ∀ B : aux_sym_788, B.Is Z → aux_sym_2804 (B.top w.A.toAuxStruct53) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, integralNnrealFinsetDef_3 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          aux_sym_6129 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (B.aux_sym_191 w.A.toAuxStruct53)) ∧
      (∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z →
        w.aux_sym_49 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], AuxNs5511 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.AuxNs3805 sc (Q' α) (st α),
          AuxNs207.aux_sym_7087 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N)
            (auxDef_11928 e (fun α => (J' α).toAuxStruct96.toAuxStruct302) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := AuxNs5405.dist_nnreal_lem_3 hS c₁
  obtain ⟨c2, h2⟩ := AuxNs5405.nnreal_le_lem_76 hS c₁
  obtain ⟨aux_sym_10146, h3⟩ := AuxNs5405.nnreal_sum_le_lem_4 hS c₁
  obtain ⟨aux_sym_10046, h4⟩ := AuxNs5405.nnreal_le_lem_41 hS c₁
  obtain ⟨aux_sym_4544, h5⟩ := AuxNs5405.nnreal_le_lem_66 hS c₁
  refine ⟨max c1 (max c2 (max aux_sym_10146 (max aux_sym_10046 aux_sym_4544))), ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem AuxNs5511.mono {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c' sc g)
    {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : AuxNs5511 c' sc g e st m l L q₀ N Q H) : AuxNs5511 c sc g e st m l L q₀ N Q H := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hR.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have aux_sym_5406 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_23672 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_17974 hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.aux_sym_6723
  refine { h with
    aux_sym_3267 := fun α => le_trans (mul_le_mul_of_nonneg_left aux_sym_5406 (by positivity)) (h.aux_sym_3267 α)
    fld_374 := fun α => le_trans (mul_le_mul_of_nonneg_left aux_sym_5406 (Nat.cast_nonneg _)) (h.fld_374 α)
    fld_981 := fun α => ?_
    fld_2502 := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_step_23672 hH) zero_le_one) (Nat.cast_nonneg _)) (h.fld_2502 π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left h_step_23672 hY) (h.fld_981 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one h_step_17974) _))
      (Nat.cast_nonneg _)

theorem log_nnreal_le_lem_44 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ZmodDistLogStruct2 w sc (N α) (st α)) (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 →
      auxDef_2464 e N (|u| * aux_sym_8064) 1 →
      AuxNs207.aux_sym_7087 (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N) (zmodDef_145 e (fun α => (ζ α).toAuxStruct302) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := AuxNs5405.log_nnreal_le_lem_24 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hR.2.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (AuxNs1240.mono hc hR) ((pow_le_pow_right₀ h_step_17974 hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end aux_sym_10207.AuxNs124
