module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureZmodDistLe5
public import Proofs.Measure.MeasureZmodDist6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0}

theorem of_log_lem_23 (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.AuxNs3805 sc Q a)
    (J' : w.AuxNs3805 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : auxDef_12108 sc) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (zmodDef_178 Q Q') J.toAuxStruct96.toAuxStruct302 J'.toAuxStruct96.toAuxStruct302 (aux_decl_302 sc 1) := by
  exact MeasureZmodNs55.of_nnreal_lem_64 hab J J' hQ hT

theorem of_log_lem_28 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.AuxNs3805 sc Q a)
    (h_step_53617 : w.AuxNs3805 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_11747 : w.AuxNs3805 sc Q₂ a)
    {ζ : ZmodDistLogStruct2 w sc q b} (hζ : ZmodNnrealStruct ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) :
    Le (zmodDef_178 Q q) J.toAuxStruct96.toAuxStruct302 ζ.toAuxStruct302 (aux_decl_302 sc 1) := by
  exact MeasureZmodNs109.of_log_lem_31 hab J h_step_53617 hQ₂ h_step_24580 h_step_11747 hζ hQ h_step_49029 hT

theorem aux_le_lem_5506 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AuxNs3805 sc Q a)
    (_J' : w.AuxNs3805 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_11747 : w.AuxNs3805 sc Q₂ a) {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q' b}, ZmodNnrealStruct ζ → ZmodNnrealStruct ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → auxDef_12108 sc →
    Le (zmodDef_178 q q') ζ.toAuxStruct302 ζ'.toAuxStruct302 (aux_decl_302 sc 2) := by
  exact MeasureZmodNs12.log_nnreal_le_lem_9

end aux_sym_10207.aux_sym_7357
