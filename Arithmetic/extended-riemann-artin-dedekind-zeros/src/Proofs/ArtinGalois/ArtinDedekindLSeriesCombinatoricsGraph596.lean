module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module

variable {G : Type*} [Group G] [Fintype G]

noncomputable def combinatorics_graph_prop_lem_596 (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

noncomputable def artinGaloisDef_1276 (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  combinatorics_graph_prop_lem_596 H (fun h => (ψ h : ℂ)) g

def IsSumLePred104 (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def RepSumStruct2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
      ∀ g : G, ρ.character g = ∑ i, (n i : ℂ) * artinGaloisDef_1276 (H i) (ψ i) g

def RepSumStruct : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    IsSumLePred104 θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re

def CardSumStruct2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ g : G),
    ∑ᶠ ψ : Subgroup.zpowers σ →* ℂˣ,
        starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinGaloisDef_1276 (Subgroup.zpowers σ) ψ g =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0

def FinrankStruct152 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G),
    ∑ j ∈ Finset.range (orderOf ψ), artinGaloisDef_1276 H (ψ ^ j) g =
      artinGaloisDef_1276 (ψ.ker.map H.subtype) 1 g

def CardSumStruct12 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, artinGaloisDef_1276 H ψ g = if ψ = 1 then 1 else 0

def RepFinrankCardStruct : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g = finrank ℂ ρ.invariants

def IsCardExistsPred142 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G), c * c = 1 →
    ∃ a b : ℕ, ρ.character 1 = a + b ∧ ρ.character c = a - b ∧ finrank ℂ ρ.invariants ≤ a

def RepFinrankStruct6 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      (∀ g : G, ρ.character g = combinatorics_graph_prop_lem_596 H τ.character g) ∧
        finrank ℂ ρ.invariants = finrank ℂ τ.invariants

def IsArtinGaloisEqPred1228 : Prop :=
  RepSumStruct2 ∧ RepSumStruct ∧ CardSumStruct2 ∧ FinrankStruct152 ∧ CardSumStruct12 ∧ RepFinrankCardStruct ∧ IsCardExistsPred142 ∧ RepFinrankStruct6

end ArtinDedekindLSeries
