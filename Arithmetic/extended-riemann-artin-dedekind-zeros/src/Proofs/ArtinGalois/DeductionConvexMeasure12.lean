import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def convexMeasureDef_12 (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

def idealIdealDef_26 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map fun p => (ψ (convexMeasureDef_12 K M p) : ℂ)).prod

def IsInfPlaceIdealIdealExistsPred (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥

def IsInfPlaceIdealExistsPred : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex

def ArtinGaloisNs2962 (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ IsInfPlaceIdealExistsPred K M, 0 < embedding_of_isReal v.2 (a : K)

def IsIdealCoprimeIdealExistsPred (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), ArtinGaloisNs2962 K M m a ∧ ArtinGaloisNs2962 K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J

def SchemesCurvesStruct150 (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}

def cardIdealDef_2 (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : SchemesCurvesStruct150 K m => IsIdealCoprimeIdealExistsPred K M m I.1 J.1)

def IsIdealProdIffPred (ψ : Gal(M/K) →* ℂˣ) : Prop :=
  ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m ≤ p ↔ IsInfPlaceIdealIdealExistsPred K M p)) ∧
    ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      idealIdealDef_26 K M ψ (Ideal.span {a}) = ∏ v ∈ IsInfPlaceIdealExistsPred K M, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K))

def GaloisIdealFinrankStruct6 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IsInfPlaceIdealIdealExistsPred K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ cardIdealDef_2 K M m

def GaloisIdealFinrankStruct8 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (m : Ideal (𝓞 K)), m ≠ ⊥ → cardIdealDef_2 K M m ≤ Module.finrank K M

end

end ArtinGaloisNs1706

end Deduction
