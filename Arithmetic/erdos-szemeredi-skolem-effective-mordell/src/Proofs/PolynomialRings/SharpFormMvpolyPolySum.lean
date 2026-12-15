module
public import Proofs.MatrixLinear.SharpFormSize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Fintype (card)

def MvpolyPolySumStruct16 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.MatrixLinearNs2330 X L f → 𝒢.MatrixLinearNs2330 X' L' f) ∧
  (2 ≤ X → 𝒢.WittSubspaceNs64 X L 𝒢.D ∧ ∀ i, 𝒢.MatrixLinearNs2330 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.MatrixLinearNs2330 X L (y l)) → ConvexMeasurePermNs X (size L) P →
      𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (aeval y P)) ∧
  (∀ f, 𝒢.SchemesCurvesNs180 a X L 0 → 𝒢.MatrixLinearNs2330 X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 2 → 𝒢.MatrixLinearNs2330 X L f →
    (∀ i, 𝒢.MatrixLinearNs2330 X L (v (𝒢.T i))) → 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (v f)) ∧
  ∀ L' J, 𝒢.IsMatrixLinearPropPred40 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.IsMatrixLinearPropPred40 a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + sumDef_256 a₁ k ≤ L' → 𝒢.SchemesCurvesNs180 a₁ X L₁ k) ∧
      ∀ k, L₁ + sumDef_256 a₁ k < L' → 𝒢.SchemesCurvesNs180 a₁ (X ^ 2 ^ size L₁) L₁ k

def PolynomialRingsStruct274 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.MatrixLinearNs2330 X L f → 𝒢.MatrixLinearNs2330 X' L' f

def PolynomialRingsNs1046 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.WittSubspaceNs64 X L 𝒢.D ∧ ∀ i, 𝒢.MatrixLinearNs2330 X L (𝒢.T i)

def SumStruct22 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def MvpolyPolyStruct88 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.MatrixLinearNs2330 X L (y l)) → ConvexMeasurePermNs X (size L) P →
      𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (aeval y P)

def PolynomialRingsNs462 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.SchemesCurvesNs180 a X L 0 → 𝒢.MatrixLinearNs2330 X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def PolynomialRingsStruct362 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.MatrixLinearNs2330 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.MatrixLinearNs2330 X (L + 1) f⁻¹

def PolynomialRingsNs650 : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → Sized2 X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, ConvexMeasurePermNs X (size (L + 1)) Q ∧
      (∀ o, ConvexMeasurePermNs X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def PolynomialRingsNs1404 : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def PolynomialRingsStruct288 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.SchemesCurvesNs180 a X L 2 → 𝒢.MatrixLinearNs2330 X L f →
    (∀ i, 𝒢.MatrixLinearNs2330 X L (v (𝒢.T i))) → 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (v f)

def PolynomialRingsNs652 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.IsMatrixLinearPropPred40 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.IsMatrixLinearPropPred40 a₁ X L₁ L₁' J

def PolynomialRingsNs586 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.IsMatrixLinearPropPred40 a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + sumDef_256 a₁ k ≤ L' → 𝒢.SchemesCurvesNs180 a₁ X L₁ k) ∧
    (L₁ + sumDef_256 a₁ k < L' → 𝒢.SchemesCurvesNs180 a₁ (X ^ 2 ^ size L₁) L₁ k)

def IsPolynomialRingsEqPred1402 : Prop := IsMatrixLinearLePred80 → MvpolyPolyStruct88
def ArtinGaloisNs2406 : Prop := MatrixLinearNs2526.PolynomialRingsStruct226 → SumStruct22
def PolynomialRingsNs1396 : Prop := PolynomialRingsStruct274 → PolynomialRingsNs1046 → SumStruct22 →
  MvpolyPolyStruct88 → PolynomialRingsNs462 → PolynomialRingsStruct362 → PolynomialRingsNs650 → PolynomialRingsNs1404 → PolynomialRingsStruct288
def IsPolynomialRingsEqPred150 : Prop := MatrixLinearNs2526.PolynomialRingsStruct226 → IsMatrixLinearLePred80 → MvpolyPolySumStruct16

end Arithmetic2.V.SharpForm
