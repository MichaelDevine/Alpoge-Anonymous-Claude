module
public import Proofs.Galois.GaloisNumberFieldMvpoly3
public import Proofs.WittVector.WittGaloisNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs239 MvPolynomial

def aux_sym_9076 {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure AuxNs3351 {γ Φ B : Type} {s : ℕ} (𝓖 : AuxNs400 γ s Φ B) (c : γ → ℤ) (𝓜 : AuxNs400 Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.aux_sym_4184 = 𝓜.aux_sym_4184
  poly : aux_sym_9076 c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (aux_sym_9076 c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (aux_sym_9076 c) = 𝓜.el f ∧
    (𝓖.mp f).map (aux_sym_9076 c) = 𝓜.mp f) ∧ ∀ β, aux_sym_9076 c (𝓖.P β) = 𝓜.P β
def numberFieldDef_43 : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : AuxNs400 γ s Φ B) (c : γ → ℤ) (𝓜 : AuxNs400 Empty s Φ B), AuxNs3351 𝓖 c 𝓜 →
  (𝓜.AuxNs1608 Empty.elim → 𝓖.AuxNs1608 c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), aux_sym_3563 c t 𝓖.dl = aux_sym_3563 Empty.elim t 𝓜.dl ∧
    𝓖.W.map (aux_sym_3563 c t) = 𝓜.W.map (aux_sym_3563 Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (aux_sym_3563 c t) = (𝓜.mp f).map (aux_sym_3563 Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev auxDef_35 (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def auxDef_14214 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (AuxNs400 (auxDef_35 Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, AuxNs4843 ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : AuxNs400 Empty s Φ B), auxDef_2551 X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, AuxNs3351 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def auxDef_3970 : Prop := numberFieldDef_43 → auxDef_14214 → auxDef_11461

end aux_sym_5167.aux_sym_10678.AuxNs6472
