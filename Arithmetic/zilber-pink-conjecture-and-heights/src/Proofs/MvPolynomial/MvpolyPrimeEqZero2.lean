module
public import Proofs.MvPolynomial.MvpolyLinearMapPrimeExists2
public import Proofs.MvPolynomial.MvpolyPrimeExists2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

theorem aux_decl_56 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, AuxNs172 p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : aux_sym_87 (auxDef_1572 dep) →₀ E), AuxNs5071 p K t → (∀ I (β : aux_sym_384 dep),
        p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := aux_exists_lem_163 (p := p)
  exact (aux_exists_lem_562 (dep := dep) hc K).imp fun π hπ =>
    ⟨prodDef_70 p dep c K, hπ, fun E _ _ D t ht h_step_26491 => aux_lem_477 hc D ht h_step_26491⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
