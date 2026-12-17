module
public import Proofs.Derivation.DerivationMvpolyPoly35
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation22
import Proofs.MvPolynomial.MvpolyCoeffSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs6858

theorem aux_exists_lem_547 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, aux_sym_9536 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, aux_sym_6778⟩
    exact aux_sym_6778 (ht.isAlgebraic.isAlgebraic _)
  have aux_sym_5944 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at aux_sym_5944
  push Not at aux_sym_5944
  obtain ⟨H, hH, h_step_8519⟩ := aux_sym_5944
  obtain ⟨g, hg⟩ := AuxNs890.AuxNs5613.aux_lem_13398 H
  exact ⟨g, H, h_step_8519, hg, hH⟩

end AuxNs6858

theorem aux_lem_27646 : AuxNs6858 := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.aux_sym_956.AuxNs4047.aux_lem_31877 z w hz hw hgen,
    fun hz x => AuxNs6858.aux_exists_lem_547 z hz x⟩

end aux_sym_5167.aux_sym_6159
