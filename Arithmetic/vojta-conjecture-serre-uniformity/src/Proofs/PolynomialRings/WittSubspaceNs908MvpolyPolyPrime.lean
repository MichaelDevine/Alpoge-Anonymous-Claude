import Proofs.PolynomialRings.WittSubspaceNs908FieldMvpolyPoly1040

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.E.WittSubspaceNs908 (PolynomialRingsStruct44 PolynomialRingsStruct392 coreArithmeticDef_1746 polynomialRingsDef_220 polynomialRingsDef_772 ackermannBound polynomialRingsDef_150 polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 polynomialRingsDef_592 IsMvpolyPolyLtPred4 mvpolyPolyLogDef_4)

def MvpolyPolyPrimeStruct8 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (ackermannBound n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittSubspaceNs46 p) (z' : PolynomialRingsStruct44 ι Unit s → WittSubspaceNs46 p), m * z' coreArithmeticDef_1746 = 1 →
    IsMvpolyPolyPropPred136 p n s (polynomialRingsDef_150 k) z' (relativeLogHeight n k τ E ρ u) (mvpolyPolyDef_1218 s) g (polynomialRingsDef_928 n k τ u) (polynomialRingsDef_592 k γ) →
    IsMvpolyPolyPropPred136 p n s k (fun l => m ^ ackermannBound n k τ l * z' (Sum.inl l)) ρ u g τ γ

def IsPrimeCoprimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittSubspaceNs46 p)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
