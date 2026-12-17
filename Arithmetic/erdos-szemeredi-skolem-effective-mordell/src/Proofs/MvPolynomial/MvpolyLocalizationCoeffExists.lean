module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs2554

theorem aux_exists_lem_547 {K ι : Type} [Field K] [CharZero K] {τ : ι → K} (hτ : IsTranscendenceBasis ℚ τ) (f : K) :
    ∃ g, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g τ f := by
  classical
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option ι => o.elim f τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hQ : AlgebraicIndependent ℚ (fun o : Option ι => o.elim f τ) := h.extendScalars ℚ
    have ht := (hτ.1.option_iff_transcendental f).1 hQ
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) K := hτ.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic f)
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨H, hH, h_step_8519⟩ := hnot
  refine ⟨H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs, H, h_step_8519, ⟨Nat.le_add_right _ _, ?_⟩, hH⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

end aux_sym_5167.AuxNs416.AuxNs2554
