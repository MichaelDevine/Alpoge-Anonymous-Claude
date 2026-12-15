import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def idealDef_82 (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def idealIdealDef_50 (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  ⨅ p ∈ S, ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k

def idealIdealDef_18 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  idealDef_82 K n ⊔ idealIdealDef_50 K S k ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S

def LinearRecurrenceNs148 (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S

def IsIdealIdealLePred2 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p ∈ S, ¬ I ≤ p

def IsIdealPropPred2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (ρ : Ideal (𝓞 K) → Kˣ ⧸ idealIdealDef_18 K n S k) :
    Prop :=
  ∀ (I J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), I ≠ ⊥ → J ≠ ⊥ → a ≠ 0 → LinearRecurrenceNs148 K S J →
    Ideal.span {a} * I = Ideal.span {b} * J → (u : K) * (a : K) = (b : K) →
      ρ I = (u : Kˣ ⧸ idealIdealDef_18 K n S k)

def IsArtinGaloisExistsPred444 (n : ℕ) (L : Type) [Field L] [NumberField L] [Algebra K L] (G : Set Kˣ) : Prop :=
  (∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) ∧
    ∀ σ : Gal(L/K), (∀ α : L, (∃ u ∈ G, α ^ n = algebraMap K L u) → σ α = α) → σ = 1

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
