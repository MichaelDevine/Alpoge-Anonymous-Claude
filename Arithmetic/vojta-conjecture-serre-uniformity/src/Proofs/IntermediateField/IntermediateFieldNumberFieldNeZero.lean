module
public import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2915
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790 aux_sym_5167.V Module

variable {k : Type} [Field k] {V : AuxNs4790 k}

variable [NumberField k]

theorem aux_ne_zero_lem_650 (hE : auxDef_8338) (hD : auxDef_13547) (A : V.AuxNs84)
    (h : Algebra.IsAlgebraic (intermediateFieldDef_55 A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.AuxNs6166 (m i) (s i) ∧ A.AuxNs6166 (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := aux_lem_26419 hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.AuxNs6166 m s ∧ A.AuxNs6166 m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, h_step_35209, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => h_step_35209 (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have h_step_55675 : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [h_step_55675]
  exact hu.1.comp e e.injective

end aux_sym_5167.AuxNs416.AuxNs2915
