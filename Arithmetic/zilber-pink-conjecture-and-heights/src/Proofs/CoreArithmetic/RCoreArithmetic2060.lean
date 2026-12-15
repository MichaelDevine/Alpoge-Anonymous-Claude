import Proofs.PolynomialRings.RCoreArithmeticNs226
import Proofs.CombinatoricsGraph.HAbsLe1170

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.R
open PureShimura PureShimura.H PureShimuraBounds PureShimuraBounds.ArtinGaloisNs2270
open PureShimuraBounds.H (CombinatoricsGraphNs140 MatrixLinearNs942 coreArithmeticDef_2344)
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280)
def coreArithmeticDef_2060 := IsMvpolyPolyCardExistsPred10 fun h : MixedShimura.IsPrimeIffPred24 => h D
def coreArithmeticDef_2524 (c₀ : ℕ) (d : Type) [Fintype d] := IsMvpolyPolyCardExistsPred10 fun h : MixedShimura.R.IsMvpolyPolyIdealExistsPred162 => h D c₀ d
def IsCoreArithmeticEqPred2966 := IsMvpolyPolyCardExistsPred10 fun h : MixedShimura.IsArtinGaloisExistsPred198 S => h D
variable {D} (C : D.LinearRecurrenceNs6) (ζ : ℂ)
def coreArithmeticDef_754 (m n : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : MixedShimura.R.CanonicalHeights ∧ IsArtinGaloisMemPred14 C ζ ∧ H.PolynomialRingsNs2324 C => h.1 D C ζ h.2.1 m n h.2.2
def coreArithmeticDef_1462 (m₀ m c₁ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : MixedShimura.R.IsFinrankPrimeValExistsPred ∧ IsArtinGaloisMemPred14 C ζ ∧ H.PolynomialRingsNs2324 C ∧ H.IsCoreArithmeticExistsPred432 C ζ m₀ ∧ IsPolynomialRingsLtPred34 C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def coreArithmeticDef_1206 (t : Bool) (m₀ : ℕ) := norm_le_of_abs_lem_20 fun h : MixedShimura.R.MatrixLinearNs812 t ∧ IsArtinGaloisMemPred14 C ζ => h.1 D C ζ h.2 m₀
def IsMvpolyPolyIdealExistsPred54 : Prop := ∀ D R c₀ (d : Type) [Fintype d], CombinatoricsGraphNs140 D R → c₀ ≤ R → ∃ c ≤ A 200 R, coreArithmeticDef_2524 D c₀ d c
def IsMvpolyPolyTotDegExistsPred44 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ R m n, MatrixLinearNs942 R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, coreArithmeticDef_754 C ζ m n c
def IsFinrankPrimeValExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) ζ R m₀ m c₁, MatrixLinearNs942 R C ζ → IsPolynomialRingsLtPred34 C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, coreArithmeticDef_2344 C ζ m₀ c) →
  ∃ c ≤ A 320 R, coreArithmeticDef_1462 C ζ m₀ m c₁ c
def IsCoreArithmeticExistsPred242 (t : Bool) : Prop := IsWittSubspacePropPred38 fun _ C ζ => ∀ m₀ R, PolynomialRingsNs768.MatrixLinearNs942 C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ coreArithmeticDef_1206 C ζ t m₀ m c
def IsCoreArithmeticExistsPred168 : Prop := ∀ (S : WittSubspaceNs1120) D ζ R m₀, MatrixLinearNs942 R (S.C D) ζ → IsPolynomialRingsLtPred34 (S.C D) → m₀ ≤ R → (∃ c ≤ R, coreArithmeticDef_2344 (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, IsCoreArithmeticEqPred2966 S D c
end MixedShimuraBounds.R
