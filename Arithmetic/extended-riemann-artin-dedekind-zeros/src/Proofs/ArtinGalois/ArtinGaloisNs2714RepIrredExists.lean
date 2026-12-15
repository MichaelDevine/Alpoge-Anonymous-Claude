module

public import Proofs.ArtinGalois.ArtinGaloisNs58ArtinGaloisNs1844
public import Proofs.ArtinGalois.ArtinGaloisNs2714RepNeZero
public import Proofs.ArtinGalois.ArtinGaloisNs2714ArtinGaloisExists

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem rep_irred_exists_lem :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, σ, hσ, ⟨e⟩⟩ :=
    rep_irred_exists_lem_2 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := rep_ne_zero_of_irred_lem ρ hρ
  refine artin_galois_exists_of_rep_irred_lem ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (IsRepRepPropPred σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
