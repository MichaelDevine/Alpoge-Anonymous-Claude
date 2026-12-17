module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrt15
public import Proofs.Measure.MeasureZmodLog21
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_17 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q Q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * Q ≤ aux_sym_3342 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_38513 ≤ Real.log aux_sym_3342 →
    Real.log aux_sym_3342 ≤ US → 2 * Real.log aux_sym_3342 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_38513 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      (∀ J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η),
        Le zmodDef_292 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (AuxStruct302.aux_decl_151 fun x => (J₂ x).toAuxStruct96.toAuxStruct302)
          ((C * aux_sym_7357.aux_decl_302 sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))) ∧
      Le zmodDef_292 (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (C * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ∧
      Le (fun a d => zmodDef_292 a (-d)) (auxDef_9483 h Q R₀ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
        (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (C * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

theorem aux_lem_1819 : logSqrtCardDef_17 := by
  obtain ⟨c₁, C₁, h₁⟩ := AuxNs2300.aux_lem_16370
  obtain ⟨c₂, C₂, h₂⟩ := AuxNs2300.aux_lem_29858
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q Q₂ _ _ _ R₀ hN hR h_step_31429 hQ h_step_1110 h_step_43926 hL2 aux_sym_1439 h_step_43851 h_step_3156 hY hR₁ hR₂ J
  have ho := h₁ hN (AuxNs1240.mono (le_max_left _ _) hR) h_step_31429 hQ h_step_1110 h_step_43926 hL2 aux_sym_1439 h_step_43851 h_step_3156 hY hR₁ hR₂ J
  have hp := h₂ hN (AuxNs1240.mono (le_max_right _ _) hR) h_step_31429 hQ h_step_1110 h_step_43926 hL2 aux_sym_1439 h_step_43851 h_step_3156 hR₁ hR₂ J
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
  have h_step_1224 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.aux_sym_5686]) (by norm_num)
  have hη : 0 ≤ η := hN.fld_2681.le
  have hM := Real.sqrt_nonneg (Fintype.card (aux_sym_4585 Φ β r) : ℝ)
  have h_step_8765 := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have aux_sym_9176 : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have aux_sym_9197 : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have aux_sym_2752 : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_12434 : C₂ * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤
      max (max C₁ C₂) 0 * aux_sym_7357.aux_decl_302 sc 6 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul aux_sym_2752 h_step_1224 he aux_sym_9176) hM
  refine ⟨fun J₂ => aux_lem_29511 (ho J₂) ?_, aux_lem_29511 hp.1 h_step_12434, aux_lem_29511 hp.2 h_step_12434⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right aux_sym_9197 (he.trans h_step_1224))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_9197 hη) h_step_8765)) hM

end aux_sym_10207.AuxNs200
