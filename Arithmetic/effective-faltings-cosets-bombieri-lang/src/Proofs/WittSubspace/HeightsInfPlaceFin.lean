module
public import Proofs.LinearRecurrence.HeightsLinearRecurrence120

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open Polynomial NumberField Height Module Arithmetic2.AbelianHeightsRootsNs.Frame

def InfPlaceFinPlaceLogStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), coeffNatDegDef g ≠ 0 →
  logHeightNatDegDef g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (coeffNatDegDef_2 v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (coeffNatDegDef_2 w.1 g)

def NatDegStruct30 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * coeffNatDegDef_2 w g ∧ (IsNonarchimedean w → w (r - r') ≤ coeffNatDegDef_2 w g)

def LogHeightFinrankLogStruct2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ logHeightNatDegDef g + finrank ℚ L * Real.log 4

def IsWittSubspaceEqPred962 : Prop := InfPlaceFinPlaceLogStruct → NatDegStruct30 → LogHeightFinrankLogStruct2

def WittSubspaceNs672 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def FinPlaceFinrankLogStruct8 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def IsLogHeightFinrankEqPred2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def WittSubspaceNs938 : Prop := WittSubspaceNs672 → FinPlaceFinrankLogStruct8 → IsLogHeightFinrankEqPred2

def FinrankStruct66 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], logHeightNatDegDef (g.map (algebraMap F L)) = finrank F L * logHeightNatDegDef g) ∧
    ∀ (f : F[X]) (t : F), wittSubspaceDef_406 (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * wittSubspaceDef_406 f t

def IsWittSubspaceEqPred290 : Prop := IsLogHeightFinrankEqPred2 → FinrankStruct66

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
