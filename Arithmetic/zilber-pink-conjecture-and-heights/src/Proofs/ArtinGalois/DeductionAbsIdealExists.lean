import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def IsAbsIdealExistsPred (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def idealDef_238 : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def localIndex (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (IsAbsIdealExistsPred K p k ⊔ idealDef_238 K M).index

def IsIdealAbsLtPred : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ IsInfPlaceIdealExistsPred K M, 0 < embedding_of_isReal v.2 (a : K)}

def idealIdealDef_4 (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), IsAbsIdealExistsPred K q 0

def idealIdealDef_20 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  IsIdealAbsLtPred K M ⊓ ⨅ p ∈ S, (IsAbsIdealExistsPred K p (k p) ⊔ idealDef_238 K M)

def idealCardIdealDef (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def IsIdealIdealExistsPred12 (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def sumDef_10 (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def coreArithmeticDef_100 (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
