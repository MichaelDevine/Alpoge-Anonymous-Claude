module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subgroup_complex_aux (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

noncomputable def subgroupComplexDef_12 (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  subgroup_complex_aux H (fun h => (ψ h : ℂ)) g

def complexSumDef_73 (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def subgroupComplexSumDef : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
      ∀ g : G, ρ.character g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g

def complexSumDef_67 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    complexSumDef_73 θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re

def subgroupComplexCardDef : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ g : G),
    ∑ᶠ ψ : Subgroup.zpowers σ →* ℂˣ,
        starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0

def auxDef_14089 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G),
    ∑ j ∈ Finset.range (orderOf ψ), subgroupComplexDef_12 H (ψ ^ j) g =
      subgroupComplexDef_12 (ψ.ker.map H.subtype) 1 g

def subgroupComplexCardDef_3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, subgroupComplexDef_12 H ψ g = if ψ = 1 then 1 else 0

def finrankComplexCardDef : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g = finrank ℂ ρ.invariants

def auxDef_14192 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G), c * c = 1 →
    ∃ a b : ℕ, ρ.character 1 = a + b ∧ ρ.character c = a - b ∧ finrank ℂ ρ.invariants ≤ a

def finrankSubgroupComplexDef : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      (∀ g : G, ρ.character g = subgroup_complex_aux H τ.character g) ∧
        finrank ℂ ρ.invariants = finrank ℂ τ.invariants

def auxDef_8045 : Prop :=
  subgroupComplexSumDef ∧ complexSumDef_67 ∧ subgroupComplexCardDef ∧ auxDef_14089 ∧ subgroupComplexCardDef_3 ∧ finrankComplexCardDef ∧ auxDef_14192 ∧ finrankSubgroupComplexDef

end aux_sym_10207
