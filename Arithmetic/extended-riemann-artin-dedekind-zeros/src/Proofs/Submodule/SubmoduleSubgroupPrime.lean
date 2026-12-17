module

public import Proofs.Finrank.FinrankSubgroupComplex

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module


def AuxNs6687 {G : Type*} [Group G] [Fintype G] (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
    ∀ g : G, f g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g

def AuxNs2126 (H : Type*) [Group H] : Prop :=
  ∃ (p : ℕ) (C : Subgroup H), p.Prime ∧ IsCyclic C ∧ C.Normal ∧ (Nat.card C).Coprime p ∧
    ∃ k : ℕ, C.index = p ^ k

def submoduleComplexDef_12 {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule ℂ W, (∀ h : H, ∀ u ∈ U, τ h u ∈ U) → U = ⊥ ∨ U = ⊤

end aux_sym_10207
