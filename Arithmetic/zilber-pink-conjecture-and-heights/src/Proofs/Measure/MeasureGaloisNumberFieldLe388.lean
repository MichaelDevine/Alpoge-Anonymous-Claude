module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.Measure.MeasureGaloisNumberField349
public import Proofs.Measure.MeasureGaloisNumberFieldEq125
public import Proofs.Measure.MeasureGaloisNumberField294
public import Proofs.Measure.MeasureZmodPrimeLe79

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_nnreal_le_lem_7 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.aux_sym_7570 N), (∀ α, K.AuxNs421 (N α)) →
    ∀ aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α), AuxNs2909 (fun o α => aux_sym_899 α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - sc.T ^ (-4 : ℤ)) ≤
        aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (aux_sym_899 α)) t) := by
  obtain ⟨c₁, h₁⟩ := AuxNs1103.alg_hom_le_lem_5 hH
  refine ⟨c₁, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K N _ hN h_step_51285 aux_sym_899 hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g aux_sym_5427 σ p κ K N hN h_step_51285 aux_sym_899 hU
  calc ∑ α, (t α : ℝ) * (integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (aux_sym_899 α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, aux_sym_6129 (t α • aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (aux_sym_899 α))) (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [aux_sym_1725, aux_sym_876]
    _ ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun α => t α • aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (aux_sym_899 α)))
          (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) :=
        aux_sym_9833.Cone.AuxNs6175.sum_le_of_finset_lem_48 _ _ _
    _ = aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (aux_sym_899 α)) t) := by
        rw [aux_sym_876]; rfl

theorem number_field_alg_hom_ne_zero_lem (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.aux_sym_7570 N), (∀ α, K.AuxNs421 (N α)) →
    ∀ (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (h_step_29613 : ℕ) [NeZero h_step_29613] (X : aux_sym_1797 → aux_sym_8728 w.D (N α₀))
      (Y : aux_sym_1797 → aux_sym_8728 w.D h_step_29613), K.AuxNs421 h_step_29613 → h_step_29613 * K.Γ ≤ N α₀ →
      AuxNs2909 (fun o => ((fun α : {α // α ≠ α₀} => aux_sym_899 α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      aux_sym_899 α₀ = w.auxDef_6287 1 X (fun o => u * w.algHomDef_175 1 Y o) →
      aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)) (aux_sym_9505 (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := alg_hom_dist_le_lem_4 hH
  obtain ⟨c₃, aux_sym_5944⟩ := AuxNs1103.alg_hom_le_lem_39 hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g aux_sym_5427 σ p κ _ _ K α₀ N _ hN h_step_51285 aux_sym_899 h_step_29613 _ X Y h_step_25476 _ hU u hu _ h_step_45126 => ?_⟩
  obtain ⟨h_step_47652, h_step_23585⟩ := AuxNs1103.ne_of_alg_hom_lem K α₀ N h_step_51285 aux_sym_899 h_step_29613 X Y h_step_25476 hU u hu h_step_45126
  have hXY : AuxNs2909 (fun o => (X o, Y o)) := AuxNs2909.snd hU
  have h_step_36681 : AuxNs2909 X := AuxNs2909.aux_decl_90 hXY
  have h_step_12431 : AuxNs2909 (fun o => fun α : {α // α ≠ α₀} => aux_sym_899 α o) := AuxNs2909.aux_decl_90 hU
  have h_step_21165 : Indep (fun o => fun α : {α // α ≠ α₀} => aux_sym_899 α o) X :=
    (AuxNs2909.aux_lem_150 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, h_step_38338, -, h_step_20687, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g aux_sym_5427 σ p κ K α₀ N hN h_step_51285 aux_sym_899 h_step_47652 X h_step_36681.1 h_step_23585
  have h0 := aux_sym_5944 c (le_of_max_le_right hc) cF w sc g aux_sym_5427 σ p κ K α₀ N hN h_step_51285 aux_sym_899 X h_step_36681 h_step_12431 h_step_21165 L₀ h_step_38338 h_step_20687
  set y := w.auxDef_6224 p (K.U.aux_sym_10815 N hN aux_sym_899)
  set y' := w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α₀ L₀))
  set F := aux_sym_9505 (w.A.res p.1.P) X
  have h_step_14260 : aux_sym_2804 F ≤ √sc.T := by
    have h1 : aux_sym_2804 F ^ 2 = Real.log (Fintype.card (aux_sym_8728 w.D (N α₀))) := by
      rw [aux_eq_lem_12804 h_step_36681.1, h_step_36681.H]
    have h2 : Real.log (Fintype.card (aux_sym_8728 w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (h_step_51285 α₀).2.2.2
      have : aux_sym_5427 ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.fld_1559]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (aux_sym_6881 F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : aux_sym_6129 F y - aux_sym_6129 F y' ≤ aux_sym_2804 F * dist y y' := dist_le_lem_5 F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [aux_sym_876 F y, aux_sym_876 F y'] at hsub
  calc aux_sym_6129 y F ≤ aux_sym_6129 y' F + aux_sym_2804 F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul h_step_14260 hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869
