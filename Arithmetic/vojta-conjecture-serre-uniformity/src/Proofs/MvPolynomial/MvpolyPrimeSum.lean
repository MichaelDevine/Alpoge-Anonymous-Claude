module
public import Proofs.WittVector.WittMvpolySubmodule34
public import Proofs.MvPolynomial.MvpolyPolyRingHom54

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439
open aux_sym_4249.AuxNs4096.aux_sym_9450

def mvpolyPrimeSumDef_4 : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], auxDef_521 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ auxDef_521 S N₁ ∧ aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

end aux_sym_5167.aux_sym_10678.AuxNs3439
