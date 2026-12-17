module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure AuxStruct10 (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (aux_sym_8744 : aux_sym_6503) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  aux_sym_1290 : lam ≤ 1
  aux_sym_4140 : aux_sym_7357.auxDef_12108 sc
  aux_sym_7415 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  aux_sym_3831 : aux_sym_9833.AuxNs5949 sc.n p ∧ aux_sym_9833.AuxNs5949 sc.n g ∧ aux_sym_9833.AuxNs5949 sc.n g' ∧ aux_sym_9833.AuxNs5949 sc.n top
  tiles : aux_sym_8744.AuxNs4445 p ∧ aux_sym_8744.AuxNs4445 g ∧ aux_sym_8744.AuxNs4445 g' ∧ aux_sym_8744.AuxNs4445 top
  aux_sym_4026 : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  aux_sym_8089 : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  fld_766 : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  aux_sym_1786 : ∀ j μ, g j μ ≤ g' j μ
  aux_sym_6990 : ∀ j μ, p j μ ≤ lam
  aux_sym_9331 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  aux_sym_8401 : ∀ (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 sc.n a → aux_sym_8744.AuxNs4445 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q a)) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc q a, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q' a, aux_sym_7357.ZmodNnrealStruct ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  aux_sym_1981 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
