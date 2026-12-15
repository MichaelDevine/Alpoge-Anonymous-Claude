module
public import Proofs.AbelianHeights.ExplicitInequalitiesMvpolyPolyLog
public import Proofs.AbelianHeights.ExplicitInequalitiesNormExistsPred22
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def IsLinearRecurrenceEqPred24 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, IsMvpolyPolyLogHeightExistsPred52 E C → IsMvpolyPolyWeightedHomogExistsPred2 → IsDiscrFinrankPrimeExistsPred4 → IsPrimeSpectrumIdealNormIdealNeZeroPred6 →
    PrimeSpectrumIdealNormIdealStruct14 50400 → LogHeightFinrankAbsStruct 9 → IsMvpolyPolyWeightedHomogExistsPred34 (sumDef_434 E) (sumDef_122 C)

def IsLinearRecurrenceEqPred236 : Prop :=
  ∀ E C : ℕ → ℕ, IsMvpolyPolyWeightedHomogExistsPred34 E C →
    IsMvpolyPolyWeightedHomogExistsPred46 (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def IsLinearRecurrenceEqPred228 : Prop := ∀ E C : ℕ → ℕ, IsMvpolyPolyWeightedHomogExistsPred34 E C → IsMvpolyPolyWeightedHomogExistsPred12

def IsLinearRecurrenceEqPred134 : Prop := ∀ E C : ℕ → ℕ, IsMvpolyPolyWeightedHomogExistsPred46 E C → IsMvpolyPolyWeightedHomogExistsPred20

def IsComputableEqPred26 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (wittSubspaceDef_474 E) ∧ Computable (wittSubspaceDef_104 C) ∧
        Computable (wittSubspaceDef_486 E) ∧ Computable (wittSubspaceDef_262 C)

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities
