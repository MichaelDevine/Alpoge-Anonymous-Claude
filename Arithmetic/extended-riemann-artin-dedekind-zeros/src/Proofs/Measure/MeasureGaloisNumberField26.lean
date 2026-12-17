module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def AuxNs1802 (E : AuxNs3964 L) (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.AuxNs232 m r₁ F ∧ E.AuxNs232 m r₂ F' ∧
    E.algHomDef_125 (F r₁) (F' r₂)

def AuxNs2209 (E : AuxNs3964 L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.AuxNs421 m (r₁ + r₂) (q z)) ∧ ∀ z, aux_sym_7570 E.w E.sc m (q z)

end aux_sym_10207.AuxNs3964.AuxNs6805

end
