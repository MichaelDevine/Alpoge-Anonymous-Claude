module
public import Proofs.WittSubspace.Subspace2FinPlaceLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def wittSubspaceDef_416 {K : Type} [Field K] [NumberField K] (a : K) : ℝ := formHeight ![a]

def wittSubspaceDef_1046 {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := IsFinPlaceIdealNormIdealExistsPred4 ![1, u, w]

def finPlaceIdealNormIdealDef_2 {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def wittSubspaceDef_354 (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def LogHeightFinrankStruct26 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    wittSubspaceDef_416 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def LogStruct40 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    wittSubspaceDef_416 (a * b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b ∧
      wittSubspaceDef_416 (a + b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b + Real.log 2

def AbsStruct36 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), wittSubspaceDef_416 (a ^ i) = |(i : ℝ)| * wittSubspaceDef_416 a

def WittSubspaceStruct180 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    wittSubspaceDef_416 (x i / x j) ≤ affineHeight x

def WittSubspaceStruct152 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → finPlaceIdealNormIdealDef_2 a ≤ 2 * wittSubspaceDef_416 a

def IsWittSubspaceEqPred1390 : Prop := LogStruct40 ∧ AbsStruct36 ∧ WittSubspaceStruct180 ∧ WittSubspaceStruct152

def IsWittSubspaceEqPred1218 : Prop := LogHeightFinrankStruct26 → LogStruct40
def IsWittSubspaceEqPred324 : Prop := LogHeightFinrankStruct26 → AbsStruct36
def IsWittSubspaceEqPred226 : Prop := LogHeightFinrankStruct26 → WittSubspaceStruct180
def IsWittSubspaceEqPred188 : Prop := LogHeightFinrankStruct26 → WittSubspaceStruct152

def IsWittSubspaceEqPred1012 (A : ℕ → ℕ → ℕ → ℕ) : Prop := IsWittSubspaceLePred118 A → FinrankInjSumStruct4 A

def IsWittSubspaceEqPred1578 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, FinPlaceLogAbsStruct → CardSumStruct14 → IsWittSubspaceEqPred1012 A

end Arithmetic2.Roth.Subspace2
