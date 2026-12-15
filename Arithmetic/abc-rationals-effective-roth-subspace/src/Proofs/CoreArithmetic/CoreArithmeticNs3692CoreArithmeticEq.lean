import Proofs.LinearRecurrence.Torsion2DiscrFinrankPrime

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
open Arithmetic2 Arithmetic2.Variants Arithmetic2.Variants.ExplicitInequalities Arithmetic2.Variants.ExplicitInequalities.Torsion2 CountingFields

def IsCoreArithmeticEqPred990 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, ArtinGaloisNs1054.ArtinGaloisNs48.MatrixLinearNs1614 → IsDiscrFinrankPrimeLePred C → UnramifiedOutsideWith
      (linearRecurrenceDef_246 C)

def IsCoreArithmeticEqPred1974 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideWith C → DiscriminantMultiplicityWith C

def IsCoreArithmeticEqPred2012 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityWith C → NearlyLinearWith C

def IsCoreArithmeticEqPred3034 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, ArtinGaloisNs1054.ArtinGaloisNs48.IsDiscrPrimeExistsPred → UnramifiedOutsideWith C → MalleUpperWith
      C

def IsCoreArithmeticEqPred1064 : Prop := ∀ C : ℕ → ℕ → ℕ, ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs1518 →
    ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs770 →
  UnramifiedOutsideWith C → IsDiscrFinrankPrimeExistsPred6 (sumDef_232 C)

def IsCoreArithmeticEqPred70 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, IsDiscrFinrankPrimeExistsPred6 C → ClassGroupTorsionWith C

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
