module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt
public import Proofs.ArtinGalois.ArtinGaloisNs2714RepFinrankRep

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem artin_galois_eq_zero_of_rep_lem {N : RepStruct G} (hN : IsRepEqPred N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) : N V ρ = 0 := by
  have e : ρ.Equiv (ρ.prod ρ) :=
    Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (V × V))
      (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h1 := hN.1 V (V × V) ρ (ρ.prod ρ) ⟨e⟩
  have h2 := hN.2 V V ρ ρ
  omega

theorem artin_galois_eq_of_rep_irred_lem {N₁ N₂ : RepStruct G} (h₁ : IsRepEqPred N₁) (h₂ : IsRepEqPred N₂)
    (hirr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → N₁ V ρ = N₂ V ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : N₁ V ρ = N₂ V ρ := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → N₁ V ρ = N₂ V ρ from
    H _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [artin_galois_eq_zero_of_rep_lem h₁ ρ, artin_galois_eq_zero_of_rep_lem h₂ ρ]
  · by_cases hρ : ρ.IsIrreducible
    · exact hirr V ρ hρ
    · obtain ⟨V₁, V₂, i₁, m₁, f₁, i₂, m₂, f₂, ρ₁, ρ₂, hr₁, hr₂, ⟨e⟩⟩ := RepFinrankRepStruct2 ρ hρ
      have a := ih (Module.finrank ℂ V₁) (by omega) V₁ ρ₁ rfl
      have b := ih (Module.finrank ℂ V₂) (by omega) V₂ ρ₂ rfl
      rw [h₁.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩, h₂.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩,
        h₁.2 V₁ V₂ ρ₁ ρ₂, h₂.2 V₁ V₂ ρ₁ ρ₂, a, b]

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
