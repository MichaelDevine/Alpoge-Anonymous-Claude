module
public import Proofs.WittSubspace.HeightsInfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open Polynomial NumberField Height Module Arithmetic2.AbelianHeightsRootsNs.Frame

def ProdStruct4 : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  wittSubspaceDef_32 (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def IsLogHeightFinrankInjExistsPred : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    logHeightNatDegDef (∏ j, (X - C (e j))) ≤ η → wittSubspaceDef_406 (∏ j, (X - C (e j))) 0 ≤ η →
      wittSubspaceDef_406 (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + wittSubspaceDef_406 (∏ j, (X - C (e j))) t)

def IsAbelianHeightsEqPred684 : Prop := LogHeightFinrankLogStruct2 → ProdStruct4 → IsLogHeightFinrankInjExistsPred

def CombinatoricsGraphNs338 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def CombinatoricsGraphNs840 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def AbelianHeightsNs108 : Prop :=
  IsLogHeightFinrankInjExistsPred → CombinatoricsGraphNs338 → IsLogHeightFinrankEqPred2 → FinrankStruct66 → CombinatoricsGraphNs840 → IsLogHeightFinrankSeparableExistsPred

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
