module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistLogLe10
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem log_nnreal_le_lem_20 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, auxDef_12108 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AuxNs3805 sc Q a) → Nonempty (w.AuxNs3805 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.AuxNs3805 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ZmodDistLogStruct2 w sc q' (fun m μ => min (a m μ) θ), ZmodNnrealStruct ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AuxNs3805 sc Q₂ a) → Nonempty (w.AuxNs3805 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_step_2587 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), ZmodNnrealStruct h_step_2587) →
    Nonempty (w.AuxNs3805 sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q fun m μ => a m μ - θ),
    aux_sym_7087 (aux_sym_1960 θ J.toAuxStruct96.toAuxStruct302) J'.toAuxStruct96.toAuxStruct302 (aux_decl_302 sc 4) := by
  obtain ⟨c, hc⟩ := log_nnreal_le_lem_50
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ h_step_49029 h_step_6214 h_step_45809 h_step_27904 hcell Q₂ _ hQ₂ h_step_24580 h_step_48062 h_step_38028 h_step_22564 h_step_23532 h_step_35483 J J'
  have h_step_38262 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.aux_sym_5686])
    have h_step_3981 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right aux_sym_2439.le aux_sym_9572) hQ
    exact le_trans (Real.log_le_log aux_sym_2439 h_step_3981) h_step_49029
  obtain ⟨ζ, h_step_37493, hζ⟩ := eq_of_log_nnreal_lem_2 hT h_step_38262 J
  obtain ⟨h_step_44586, h_step_32835, h_step_25168⟩ := eq_of_log_nnreal_lem_2 hT h_step_38262 J'
  obtain ⟨aux_sym_5531⟩ := h_step_35483
  obtain ⟨h_step_8617, -, h_step_30632⟩ := eq_of_log_nnreal_lem_2 hT h_step_38262 aux_sym_5531
  have h := hc hT hθ hdvd hq hQ h_step_49029 h_step_6214 h_step_45809 h_step_27904 hcell hQ₂ h_step_24580 h_step_48062 h_step_38028 h_step_22564 h_step_23532 hζ h_step_30632 h_step_25168
  rw [h_step_37493, h_step_32835] at h
  exact h

end aux_sym_10207.aux_sym_7357
