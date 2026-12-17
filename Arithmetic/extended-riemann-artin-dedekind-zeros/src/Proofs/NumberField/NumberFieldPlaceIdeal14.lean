import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def subgroupDef_19 (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def idealSubgroupFinsetDef_4 (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  ⨅ p ∈ S, AuxNs3766.AuxNs5869.idealSubgroupDef K p k

def idealSubgroupFinsetDef_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k ⊔ AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S

def AuxNs5840 (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S

def idealFinsetDef_6 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p ∈ S, ¬ I ≤ p

def idealFinsetDef_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (ρ : Ideal (𝓞 K) → Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k) :
    Prop :=
  ∀ (I J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), I ≠ ⊥ → J ≠ ⊥ → a ≠ 0 → AuxNs5840 K S J →
    Ideal.span {a} * I = Ideal.span {b} * J → (u : K) * (a : K) = (b : K) →
      ρ I = (u : Kˣ ⧸ idealSubgroupFinsetDef_2 K n S k)

def numberFieldAlgHomDef_20 (n : ℕ) (L : Type) [Field L] [NumberField L] [Algebra K L] (G : Set Kˣ) : Prop :=
  (∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) ∧
    ∀ σ : Gal(L/K), (∀ α : L, (∃ u ∈ G, α ^ n = algebraMap K L u) → σ α = α) → σ = 1

end

end AuxNs288.AuxNs3937.AuxNs1215
