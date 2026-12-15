import Proofs.LinearRecurrence.Torsion2DiscrFinrankPrime
import Proofs.WittSubspace.ArtinGaloisNs1054SumEqZero
import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
open Arithmetic2 Arithmetic2.Variants Arithmetic2.Variants.ExplicitInequalities Arithmetic2.Variants.ExplicitInequalities.Torsion2 NumberField Module

def IsDiscrFinrankLogExistsPred30 (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, ArtinGaloisNs1054.IsPrimeDvdPred28 m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, ArtinGaloisNs1054.IsAbelianHeightsLePred m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def IsExpCardNormExistsPred2 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, ArtinGaloisNs1054.IsAbelianHeightsLePred m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def artinGaloisDef_848 (n : ℕ) : ℕ := 2 * (n + 1) + MatrixLinearNs2016.wittSubspaceDef_212 (n + 1)

def wittSubspaceDef_190 (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def IsArtinGaloisEqPred1962 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), ArtinGaloisNs1054.DiscrPrimeStruct →
  IsDiscrFinrankLogExistsPred30 c → IsExpCardNormExistsPred2 J₀ → IsDiscrFinrankPrimeLePred (wittSubspaceDef_190 c J₀)

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
