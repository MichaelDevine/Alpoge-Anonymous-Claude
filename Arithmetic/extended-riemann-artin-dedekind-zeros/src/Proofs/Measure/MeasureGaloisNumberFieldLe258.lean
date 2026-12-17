module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe262

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_5421 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a s : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → aux_sym_4209.aux_sym_7508 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → E.AuxNs421 m r E.top →
      ∀ (D D' A : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (W : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 E.υ)),
        AuxNs2909 D → AuxNs2909 (aux_sym_352 W D') → AuxNs2909 A → aux_sym_297 (fun ω => E.aux_sym_81 r D ω ≠ E.aux_sym_81 r D' ω) ≤ E.sc.τ / 8 →
        aux_sym_297 (fun ω => E.w.algHomDef_175 1 A ω ≠ E.w.algHomDef_175 1 W ω + 1 * E.w.algHomDef_175 1 D' ω) ≤ E.sc.τ / 8 →
        aux_sym_10827 m a a - (E.Z ^ k)⁻¹ ≤ aux_sym_6129 (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D) (E.aux_sym_74 a E.top A) := by
  exact aux_le_lem_2209

end aux_sym_10207.AuxNs3964.AuxNs6675

end
