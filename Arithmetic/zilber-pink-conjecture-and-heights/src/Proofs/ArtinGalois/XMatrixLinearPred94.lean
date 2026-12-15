import Proofs.CoreArithmetic.JMatrixLinearNs718
import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.CoreArithmetic.CoreArithmeticNs328CoreArithmetic1390
import Proofs.MatrixLinear.MCardStruct150
import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.CoreArithmetic.HCoreArithmetic490
import Proofs.AbelianHeights.ZCardStruct40
import Proofs.MatrixLinear.MatrixLinearNs1292MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.X
open PureShimura ArtinGaloisNs2270 Matrix NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 CoreArithmeticNs3878)
open CoreArithmeticNs1450 (PolynomialRingsNs1332 CoreArithmeticNs3798 CoreArithmeticNs3170 MatrixLinearNs2330)
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsMatrixLinearPropPred94 (P : ℕ → ℕ → Prop) : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → ∃ c ≤ F R, P n c
def IsMatrixLinearEqPred320 (P : PolynomialRingsNs280 → ℕ → Prop) : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ c ≤ F R, P D c
def IsArtinGaloisIffPred72 (P : PolynomialRingsNs280 → ℕ → Prop) : Prop := ∀ D R, MatrixLinearNs1292.ArtinGaloisNs72 R D → ∃ c ≤ F R, P D c

def IsPolynomialRingsEqPred76 : Prop := ∀ R, ContainsSpecialLinear R → ArtinGaloisNs2270.IsSumExistsPred4 R
def IsPolynomialRingsNeZeroPred40 := IsMatrixLinearPropPred94 F fun n => IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.IsPolynomialRingsNeZeroPred40 => h n
def CoreArithmeticNs938 := IsMatrixLinearPropPred94 F fun n => IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.CoreArithmeticNs938 => h n
def artinGaloisDef_846 := IsMatrixLinearPropPred94 F fun n => IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.artinGaloisDef_846 => h n
def artinGaloisDef_426 := IsMatrixLinearEqPred320 F fun D => IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.artinGaloisDef_426 => h D

def MatrixLinearNs2598 : Prop := ∀ (D : PolynomialRingsNs280) R k, ArtinGaloisNs818 D R → (∀ i, D.ArtinGaloisNs1316 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, PolynomialRingsNs410 (F R) ζ ∧ IsMvpolyPolyCardExistsPred10 (fun h : H.MatrixLinearNs2598 ∧ ∀ i, D.ArtinGaloisNs1316 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def IsArtinGaloisLePred182 : Prop := ∀ D n R, MatrixLinearNs1292.ArtinGaloisNs72 R D → n ≤ R → MatrixLinearNs2236.IsCoreArithmeticExistsPred450 S D n (F R)
def IsArtinGaloisLePred22 : Prop := ∀ D n R, MatrixLinearNs1292.ArtinGaloisNs72 R D → n ≤ R → MatrixLinearNs2236.IsCoreArithmeticExistsPred478 S D n (F R)
def ArtinGaloisStruct8 : Prop := M.ArtinGaloisStruct8 F S fun b 𝒢 => ∀ g ∈ 𝒢, C.CoreArithmeticNs1386 b g
def IsDiscrPrimeValExistsPred : Prop := ∀ D R, ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ c ≤ F R, ∃ n ≤ F R, coreArithmeticDef_176 S D c n

def IsMvpolyPolyExistsPred54 {D : PolynomialRingsNs280} (p E : ℕ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, CoreArithmeticNs3878 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', PolynomialRingsNs1684.IsMvpolyPolyExistsPred54 p E' γ w δ
section
variable (D : PolynomialRingsNs280) (r₀ : ℕ) [Fact r₀.Prime]
def IsArtinGaloisExistsPred84 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) y γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y → (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ PolynomialRingsNs1684.val_iff_lem_160 c p ∧ IsMvpolyPolyExistsPred54 p (p ^ c') γ w δ
def IsAbsEqZeroPred6 (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  CoreArithmeticNs1734.GeneralPosition D U t y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ PolynomialRingsNs1684.val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ MatrixLinearNs2236.Sub c' p E U t y x γ w 𝔱
end
def IsPrimeExistsPred8 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, PolynomialRingsNs410 (F R) ζ ∧ IsArtinGaloisExistsPred84 S D r₀ c c' ζ
def IsConvexMeasureEqPred220 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, IsAbsEqZeroPred6 S D r₀ c c'
structure ArtinGaloisNs846 (D : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (R : ℕ) : Prop where
  IsCoreArithmeticExistsPred526 : Top.ArtinGaloisNs1640 D U₀
  sz : ArtinGaloisNs2270.MatrixLinearNs466 D R
  finrankDef_12 : (S.C D).r 3 ≤ R ∧ PolynomialRingsNs410 R ((S.C D).ζ 3)
  matrix_linear_ne_zero_lem_412 : ∃ c ≤ R, ∃ n ≤ R, coreArithmeticDef_176 S D c n
  abs_exists_lem_148 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs3798 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, PolynomialRingsNs410 R ζ ∧ IsArtinGaloisExistsPred84 S D r₀ c c' ζ) ∧ (CoreArithmeticNs3740.ArtinGaloisNs72 D → ∃ c, ∃ c' ≤ R, IsAbsEqZeroPred6 S D r₀ c c')
def IsArtinGaloisEqPred1364 : Prop := ∀ D U₀ R, MatrixLinearNs1292.ArtinGaloisNs1640 R D U₀ → ArtinGaloisNs846 S D U₀ (F R)

def artinGaloisDef_446 := IsArtinGaloisIffPred72 F fun D => IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.artinGaloisDef_446 ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2
def IsCardExistsPred134 := IsArtinGaloisIffPred72 F fun D => IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCardExistsPred134 S ∧ CoreArithmeticNs3740.ArtinGaloisNs72 D => h.1 D h.2
def artinGaloisDef_1054 := IsMatrixLinearEqPred320 F (CoreArithmeticNs328.coreArithmeticDef_1390 S)
def IsArtinGaloisEqPred2012 : Prop := ∀ D R, ArtinGaloisNs818 D R → CoreArithmeticNs328.IsCoreArithmeticExistsPred366 S D (F R)
def IsFinrankSubmoduleAbsExistsPred : Prop := ∀ D R, ArtinGaloisNs818 D R → H.IsCoreArithmeticExistsPred432 (F R) (S.C D)
def IsArtinGaloisEqPred1336 : Prop := ∀ D R, ArtinGaloisNs818 D R → H.ArtinGaloisNs846 S D (F R)
end PureShimuraBounds.X
