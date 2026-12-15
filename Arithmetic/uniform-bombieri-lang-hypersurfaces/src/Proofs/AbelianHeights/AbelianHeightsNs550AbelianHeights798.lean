module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550

open AbcStatement Real Module NumberField
open scoped Classical

def abelianHeightsDef_798 {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def WittSubspaceNs690 : Prop :=
  ∀ (L : IntermediateField ℚ Algebraic2) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : Algebraic2) : ℂ)‖) ≤ finrank ℚ L * ht x

def MvpolyPolyLogHeightStruct34 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def WittSubspaceNs216 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def AbelianHeightsStruct202 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (abelianHeightsDef_798 c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def AbelianHeightsNs188 : Prop := AbelianHeightsStruct8 → AbelianHeightsStruct202

def IsDerivExistsPred16 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (abelianHeightsDef_798 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def IsAbelianHeightsEqPred312 : Prop := IsSurjIffPred2 → IsDerivExistsPred16

def IsMatrixPrimeZmodExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → IsMatrixZmodPropPred4 L j Λ A →
    ∃ (M : IntermediateField ℚ Algebraic2) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : Algebraic2) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : Algebraic2) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), matrixZmodZmodDef_12 Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (abelianHeightsDef_798 c₄ c₆).toAffine.Nonsingular x y),
          ((x : Algebraic2) : ℂ) = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∧
          ((y : Algebraic2) : ℂ) = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (abelianHeightsDef_798 c₄ c₆).toAffine.Point) = 0

def AbelianHeightsNs576 : Prop := IsDerivExistsPred16 → IsMatrixPrimeZmodExistsPred2

def IsMatrixPrimeZmodExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → IsMatrixZmodPropPred4 L j Λ A →
    ∃ (M : IntermediateField ℚ Algebraic2) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : Algebraic2) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∨ w = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a)) →
          ∃ b ∈ β, ((b : Algebraic2) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def WittSubspaceNs550 : Prop :=
  IsMatrixPrimeZmodExistsPred2 → AbelianHeightsStruct202 → IsNormEqZeroPred → IsMatrixPrimeZmodExistsPred4

def IsAbelianHeightsEqPred756 : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def AbelianHeightsNs142 : Prop := IsSurjIffPred2 → IsAbelianHeightsEqPred756

def CoreArithmeticNs3108 : Prop :=
  ∀ Λ : PeriodPair, ArtinGaloisNs2306 Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def IsAbelianHeightsEqPred576 : Prop :=
  IsNormNeZeroPred2 → IsExpNormAbsNeZeroPred → IsNormEqZeroPred → IsDerivExistsPred16 → IsAbelianHeightsEqPred756 →
    CoreArithmeticNs3108

def IsAbelianHeightsEqPred534 : Prop :=
  WittSubspaceNs690 → MvpolyPolyLogHeightStruct34 → WittSubspaceNs216 → IsMatrixPrimeZmodExistsPred4 → CoreArithmeticNs3108 →
    IsMvpolyPolyFinrankExistsPred42

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs550
