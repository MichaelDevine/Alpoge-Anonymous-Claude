import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def idealSubgroupDef (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def subgroupNormDef : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def auxDef_1900 (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (idealSubgroupDef K p k ⊔ subgroupNormDef K M).index

def subgroupDef_42 : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ placeAlgHomFinsetDef K M, 0 < embedding_of_isReal v.2 (a : K)}

def idealSubgroupFinsetDef (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), idealSubgroupDef K q 0

def idealSubgroupFinsetDef_3 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  subgroupDef_42 K M ⊓ ⨅ p ∈ S, (idealSubgroupDef K p (k p) ⊔ subgroupNormDef K M)

def idealCardDef (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def numberFieldIdealDef_4 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def aux_sym_199 (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def aux_decl_429 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end AuxNs5869

end AuxNs3766

end AuxNs288
