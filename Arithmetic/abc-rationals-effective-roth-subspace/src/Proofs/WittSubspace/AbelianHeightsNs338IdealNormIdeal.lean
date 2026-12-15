import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202
import Proofs.LinearRecurrence.WittSubspaceNs940SymbolsMvpolyPolySupp

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open MvPolynomial NumberField

def IsIdealNormIdealMatrixExistsPred {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def IsInfPlaceFinPlaceFinrankExistsPred4 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, IsIdealNormIdealMatrixExistsPred q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def ConvexMeasureConeNs6 {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def IsMvpolyPolyLogHeightNeZeroPred6 (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, WittSubspaceNs940.ConvexMeasurePermNs X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef ρ) ≠ 0 → (∀ l, x l ≠ 0) → ConvexMeasureConeNs6 ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) → WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 κ m
        J fun i => x (.inl i)

def wittSubspaceDef_372 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def SumStruct158 : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  IsMvpolyPolyLogHeightNeZeroPred6 K k (2 ^ 2 ^ L) (2 ^ 2 ^ wittSubspaceDef_372 K k L) m ((m + 2) ^ 2 ^ 2 ^ wittSubspaceDef_372 K k L)

def IsMvpolyPolyFinPlaceExistsPred {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def wittSubspaceDef_38 (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def CoreArithmeticNs138 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ wittSubspaceDef_38 d ∧
  (∀ i, WittSubspaceNs940.ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    IsMvpolyPolyFinPlaceExistsPred ξ (WittSubspaceNs940.coeffDef_90 d x₀) v →
    IsInfPlaceFinPlaceFinrankExistsPred4
        (fun i : {i // aeval (WittSubspaceNs940.coeffDef_90 d x₀) (ξ i) ≠ 0} =>
            aeval (WittSubspaceNs940.coeffDef_90 d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (WittSubspaceNs940.coeffDef_90 d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - wittSubspaceDef_38 d)

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
