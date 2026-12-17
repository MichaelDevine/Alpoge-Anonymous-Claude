module

public import Proofs.NumberField.NumberFieldFinrankLinearMapDefs
public import Proofs.NumberField.NumberFieldLinearMapComplexNeZero
public import Proofs.NumberField.NumberFieldLinearMapComplexExists2

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem complex_exists_lem_17 :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, aux_sym_7635, aux_sym_4725, aux_sym_5959, σ, hσ, ⟨e⟩⟩ :=
    complex_exists_lem_22 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, aux_sym_7635, aux_sym_4725, aux_sym_5959, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := complex_ne_zero_lem_34 ρ hρ
  refine exists_of_complex_lem_18 ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (linearMapComplexDef_5 σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end aux_sym_10207.AuxNs5906
