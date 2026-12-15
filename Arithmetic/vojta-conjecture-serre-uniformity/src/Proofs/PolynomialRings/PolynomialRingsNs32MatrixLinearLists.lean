import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrime
import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrimePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def MatrixLinearListsNs : Prop := MatrixLinearLinNs2 → PolynomialRingsNs1518 → WittSubspaceNs738 → IsLogLePred80 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.IsPolynomialRingsLePred6 (polynomialRingsDef_1060 ι κ Unit n s k x) (finrankDef_26 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    ∀ i : Fin s, finrankDef_26 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) ≤ polynomialRingsDef_984 k s i / constantSizeC k

def MatrixLinearNs2186 : Prop := MatrixLinearLinNs2 → MatrixLinearNs2278 → PolynomialRingsNs1518 → WittSubspaceNs738 → MvpolyPolyPrimeStruct16 → MatrixLinearListsNs → IsLogLePred80 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ)
    (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → HeightGap x dq →
    E.IsPolynomialRingsLePred6 (polynomialRingsDef_1060 ι κ Unit n s k x) (finrankDef_26 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ → IsMvpolyPolyPropPred136 p n s k z ρ pl g τ γ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
