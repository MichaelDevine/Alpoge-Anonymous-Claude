module
public import Proofs.MvPolynomial.MvpolyCoeffSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5613
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_exists_lem_547 (P : Pair) {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (b : Fin (P.M + 1)) :
    ∃ g, aux_sym_9536 g (P.x ∘ T) (P.x b) := by
  classical
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, ht⟩
    have := hT.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic (P.x b))
  have aux_sym_5944 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at aux_sym_5944
  push Not at aux_sym_5944
  obtain ⟨H, hH, aux_sym_8036⟩ := aux_sym_5944
  obtain ⟨g, hg⟩ := aux_lem_13398 H
  exact ⟨g, H, aux_sym_8036, hg, hH⟩

end aux_sym_5167.AuxNs890.AuxNs5613
