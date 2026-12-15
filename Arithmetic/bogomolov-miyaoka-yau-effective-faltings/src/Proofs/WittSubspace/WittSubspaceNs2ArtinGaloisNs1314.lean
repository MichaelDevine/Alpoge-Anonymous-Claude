import Proofs.WittSubspace.WittSubspaceNs2FinPlaceDet
import Proofs.WittSubspace.ParshinDerivSumExists

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def ArtinGaloisNs1314 (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * deriv_sum_eq_lem_42 b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def IsMvpolyPolyInfPlaceExistsPred6 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), ArtinGaloisNs1314 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, ArtinGaloisNs60 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → WittSubspaceNs8 w b u p
def WittSubspaceNs926 : Prop := IsDerivSumExistsPred4 → IsMvpolyPolyInfPlaceExistsPred6

def IsMvpolyPolyFinrankExistsPred50 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b → ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), ArtinGaloisNs1314 b u A Z ∧
      MatrixLinearNs2602 F b u (ε * (ht b + 1))
def WittSubspaceNs1114 : Prop := WittSubspaceNs188 → MatrixLinearNs30 → IsMvpolyPolyInfPlaceExistsPred6 → IsMvpolyPolyFinrankExistsPred50

def IsMvpolyPolyFinrankExistsPred10 : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p.2 b u ∧ MatrixLinearNs2602 F b u (ε * (ht b + 1))
def IsWittSubspaceEqPred514 : Prop := IsMvpolyPolyFinrankExistsPred50 → WittSubspaceVanishingNs2 → ConvexMeasureNs240 → IsMvpolyPolyFinrankExistsPred10

def IsWittSubspaceEqPred762 : Prop := WittSubspaceNs188 → IsMvpolyPolyFinrankExistsPred10 → IsContMatrixAbsExistsPred2 → Core → SchemesCurvesGaloisNs → IsAbelianHeightsExistsPred270

end Arithmetic2.Parshin.WittSubspaceNs2
