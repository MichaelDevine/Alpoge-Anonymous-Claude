import Mathlib
import Proofs.ZetaAndIdealCharacterConditions

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def aux_decl_111 (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

def idealComplexProdDef_2 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map fun p => (ψ (aux_decl_111 K M p) : ℂ)).prod

def idealDef_114 (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥

def placeAlgHomFinsetDef : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex

def AuxNs6473 (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ placeAlgHomFinsetDef K M, 0 < embedding_of_isReal v.2 (a : K)

def idealAlgHomDef (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), AuxNs6473 K M m a ∧ AuxNs6473 K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J

def auxDef_7421 (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}

def idealCardDef_2 (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : auxDef_7421 K m => idealAlgHomDef K M m I.1 J.1)

def idealComplexProdDef (ψ : Gal(M/K) →* ℂˣ) : Prop :=
  ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m ≤ p ↔ idealDef_114 K M p)) ∧
    ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      idealComplexProdDef_2 K M ψ (Ideal.span {a}) = ∏ v ∈ placeAlgHomFinsetDef K M, complexDef_348 (embedding_of_isReal v.2 (a : K))

def galoisNumberFieldFinrankDef_13 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ idealDef_114 K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ idealCardDef_2 K M m

def galoisNumberFieldFinrankDef_19 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (m : Ideal (𝓞 K)), m ≠ ⊥ → idealCardDef_2 K M m ≤ Module.finrank K M

end

end AuxNs3766

end AuxNs288
