import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyDeriv
import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Height _root_.AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

def IsMvpolyPolyPropPred112 {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := IsWittSubspacePropPred8 (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => mvpolyPolyDerivDef_50 y (v a) (ξ i) / aeval y (ξ i)) V

def IsMvpolyPolyLogExistsPred18 (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ WittSubspaceNs940.IsMvpolyPolyExistsPred246 X E t

def IsMvpolyPolyPropPred28 {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (abs_eq_lem_500 : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ abs_eq_lem_500 v = abs_eq_lem_500 v' ∧ ∀ i, IsPadicNormPrimeMvpolyLePred M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |mvpolyPolyDerivDef_50 y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |mvpolyPolyDerivDef_50 y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def PolynomialRingsNs1910 : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → IsMvpolyPolyPropPred238 T ρ y → H ≠ 0 → H.vars ⊆ T →
      WittSubspaceNs940.ConvexMeasurePermNs X b H →
  aeval y H = 0 → WittSubspaceNs940.IsMvpolyPolyExistsPred246 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, WittSubspaceNs940.ConvexMeasurePermNs X ((b + 1) ^ 2) R ∧ IsMvpolyPolyPropPred238 (T.erase j) (Function.update ρ j R) y

def MatrixLinearSystemNs2 : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, WittSubspaceNs940.ConvexMeasurePermNs X b (ρ i)) →
  IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y → (∀ i, Bounded2 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, WittSubspaceNs940.ConvexMeasurePermNs X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          PolynomialRingsNs1930.AbelianHeightsNs338.ConvexMeasureConeNs6 ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = mvpolyPolyDerivDef_50 y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ x l = aeval y P

def IsInfPlaceFinPlaceFinrankNeZeroPred18 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ IsWittSubspacePropPred8 f (fun i a => V a i / f i) W) →
      PolynomialRingsNs1930.AbelianHeightsNs338.IsInfPlaceFinPlaceFinrankExistsPred4 f V (W - s ^ 2)

def AbelianHeightsNs400 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), Bounded2 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def artinGaloisDef_780 (A L : ℕ) : ℕ := PolynomialRingsNs1930.AbelianHeightsNs338.wittSubspaceDef_372 (2 ^ (4 * A + 4)) 1 (L + 2)

def IsMvpolyPolyLogHeightExistsPred24 : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, WittSubspaceNs940.ConvexMeasurePermNs X (2 ^ 2 ^ L) (ρ i)) → IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y →
      (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ IsMvpolyPolyPropPred112 ξ y v (2 * J)) ∨
        WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 (2 ^ 2 ^ artinGaloisDef_780 A L) m J (y ∘ e)

def IsCoreArithmeticLtPred80 (A : ℕ) : ℕ := tower 3 (100 * (A + 1) ^ 2)

def IsArtinGaloisExistsPred234 : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ IsCoreArithmeticLtPred80 A : ℕ) ≤ J →
    IsMvpolyPolyLogExistsPred18 m (IsCoreArithmeticLtPred80 A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ IsMvpolyPolyPropPred112 ξ y v (2 * J)

def IsMvpolyPolyLogHeightLePred4 : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (abs_eq_lem_500 : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, Bounded2 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ IsCoreArithmeticLtPred80 (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        IsMvpolyPolyLogExistsPred18 m (IsCoreArithmeticLtPred80 (3 * A + 2)) J (y ∘ t) ∨ IsMvpolyPolyPropPred28 ξ y M ((A + 1) * ρ) abs_eq_lem_500

def PolynomialRingsNs1174 : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ IsMvpolyPolyLogExistsPred18 (4 * a * (E + 2) ^ (k + 1)) E J t

def WittSubspaceNs732 : Prop := WittSubspaceNs430.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2 → IsInfPlaceFinPlaceFinrankNeZeroPred18
def AbelianHeightsNs370 : Prop := MatrixLinearSystemNs2 → IsInfPlaceFinPlaceFinrankNeZeroPred18 → PolynomialRingsNs1930.AbelianHeightsNs338.IsMatrixLePred4 → AbelianHeightsNs400
    → PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158 → IsMvpolyPolyLogHeightExistsPred24
def MatrixLinearNs2516 : Prop := PolynomialRingsNs1910 → IsMvpolyPolyLogHeightExistsPred24 → IsArtinGaloisExistsPred234
def WittSubspaceNs954 : Prop := CombinatoricsGraphNs518 → IsExpAbsExistsPred4 → IsArtinGaloisExistsPred234 → IsMvpolyPolyLogHeightLePred4

end ExplicitBounds.CountingFieldsBounds.TowerConstants
