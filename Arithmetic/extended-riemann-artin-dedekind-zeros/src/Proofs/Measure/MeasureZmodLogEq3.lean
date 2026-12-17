module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureDistLog6
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem nnreal_finset_eq_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ)
    (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N) (h : AuxNs2909 (aux_sym_352 B' Z)) :
    (auxDef_11928 e J u N).Y Z = aux_decl_921 Z (aux_sym_4518 Finset.univ (fun α => (J α).Y fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B') := by
  unfold auxDef_11928
  rw [AuxStruct302.aux_eq_lem_10801 _ B' Z h]
  rfl

theorem nnreal_le_lem_41 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : aux_sym_1797 → Box N, AuxNs2909 Z →
        w.aux_sym_49 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 J u _ Z aux_sym_5944
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hβ
  have h_step_13241 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ aux_sym_9572 hc).trans h_step_13241)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_step_10179.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (Box Q) aux_sym_5944.1
  have h_step_10233 : AuxNs2909 (aux_sym_352 B' Z) := aux_sym_3104.2 ⟨hB', aux_sym_5944, hi⟩
  have hV : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) :=
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ h_step_10233
  have hW : AuxNs2909 fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) :=
    AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) _ hV
  have hX : ∀ α, AuxNs2909 fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α := fun α =>
    of_zmod_lem_169 (X := fun α o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) α) hW α
  have hH : aux_sym_4249.aux_sym_1256.H B' ≤ sc.T ^ 2 := by
    rw [log_card_eq_lem_8 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_step_10179.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [nnreal_finset_eq_of_zmod_lem e _ u B' Z h_step_10233]
  exact MeasureDistNs7.nnreal_finset_of_card_lem w _ B' Z hB'.1 aux_sym_5944.1 hT (one_le_pow₀ aux_sym_9572) hPG hK hH he
    (fun α => (J α).toAuxStruct96.mean _ (hX α)) (fun α => (J α).toAuxStruct96.approx _ (hX α))

end aux_sym_10207.AuxNs124.AuxNs5405
