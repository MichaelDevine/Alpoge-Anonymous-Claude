module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureFilterNnrealEq4
public import Proofs.Measure.MeasureFilterDistEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686}

theorem of_nnreal_lem_474 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : AuxStruct302 w Γ)
    (v₁ : AuxStruct302 w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ h_step_565 : ℝ} (h₁ : Le act u (AuxStruct302.aux_sym_8746 K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 v) ≤ δ₃)
    (h₄ : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → aux_sym_6129 (u.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - h_step_565 ≤ aux_sym_6129 (u.Y X) (v.Y X)) :
    Le act u (AuxStruct302.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * h_step_565 + 2 * K * δ₃ * AuxNs207.aux_sym_1607 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := AuxNs207.aux_lem_398 (AuxNs207.aux_lem_6993 h₂ K) h₁
  have hC := AuxNs207.of_nnreal_lem_453 hA K
  have hR := AuxNs207.aux_lem_32163 hC (AuxNs2086.of_nnreal_lem_159 v₁ K)
  have hL := AuxNs207.aux_lem_9056 hR (AuxNs2086.of_nnreal_lem_360 u v K h₃ h₄)
  exact AuxNs207.aux_lem_29511 hL (le_of_eq (by ring))

end aux_sym_10207.Filter
