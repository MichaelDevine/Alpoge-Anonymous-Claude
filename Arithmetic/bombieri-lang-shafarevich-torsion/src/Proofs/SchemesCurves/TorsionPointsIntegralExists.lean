import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjEqPred4

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open CoreArithmeticNs2522 (SchemesCurvesNs684 ConvexMeasureNs60 IsInjEqPred4)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)

variable {K : Ground}
abbrev IsIntegralExistsPred (A : AbelianVariety K) : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K := ⟨A.X, A.grp, A.proper, A.integral⟩
def galois_mem_lem_4 (s : CoreArithmeticNs92 K) : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AbelianVariety K} {g g' : ℕ}
def Real (e : Algebraic2 →+* ℂ) (Φ : MatrixLinearNs718 A g) : Prop := ∃ F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (galois_mem_lem_4 s)) ∧
    ∀ (n : ℕ+) (m : ConvexMeasureNs60 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def CoreArithmeticNs918 {e : Algebraic2 →+* ℂ} (F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g) (F' : SchemesCurvesNs684 (IsIntegralExistsPred B) e g')
    (φ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B)) (a : Matrix (ConvexMeasureNs60 g') (ConvexMeasureNs60 g) ℤ) : Prop :=
  ∀ P (x : ConvexMeasureNs60 g → ℝ), SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((IsAbsPropPred2 ℝ a *ᵥ x) i : ℂ))

def MvpolyPolyCoeffStruct60 : Prop := ConvexMeasureNs106 fun A _ => ∀ e, ∃ Φ : MatrixLinearNs718 A A.primeSpectrumDef_2, Real e Φ
def IsMvpolyPolyDerivIffPred2 : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, ∀ (A : AbelianVariety K) e g (Φ : MatrixLinearNs718 A g), Real e Φ → MatrixLinearNs2040 χ Φ.L
def SumStruct4 : Prop := ConvexMeasureNs106 fun A B => ∀ e g g' (F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g) (F' : SchemesCurvesNs684 (IsIntegralExistsPred B) e g'),
  (∀ a, IsAbsPropPred2 ℝ a * F.complex = F'.complex * IsAbsPropPred2 ℝ a → ∃ φ, IsInjEqPred4 φ ∧ CoreArithmeticNs918 F F' φ a) ∧
    ∀ φ, IsInjEqPred4 φ → ∃ a, IsAbsPropPred2 ℝ a * F.complex = F'.complex * IsAbsPropPred2 ℝ a ∧ CoreArithmeticNs918 F F' φ a
def IsIdealPrimeSumFrequentlyPred : Prop := ConvexMeasureNs106 fun A B => ∀ e g g' (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g'), Real e Φ → Real e Φ' → ArtinGaloisNs1668 Φ.L Φ'.L
def IsSchemesCurvesEqPred294 : Prop := ConvexMeasureNs106 fun A B => ∀ e g g' (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def IsSchemesCurvesEqPred274 : Prop := ConvexMeasureNs106 fun A B => ∀ e g g' (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g') u u', Real e Φ → Real e Φ' → IsSchemesCurvesEqPred360 u → IsSchemesCurvesEqPred360 u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def IsFinrankExistsPred174 : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ e g (Φ : MatrixLinearNs718 A g) R, Real e Φ → CoreArithmeticNs1418.ContainsSpecialLinear R → g ≤ R → ∃ k : AlgClosureLoc10,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ CoreArithmeticNs1418.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : SchemesCurvesNs450 k' →* CoreArithmeticNs92 K, TensorRestricts e r → MatrixLinearNs2044 k' (Φ.L.tensorLiouvilleDef_10 r)
def IsAnalyticExistsPred8 : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ σ, (∃ e : Algebraic2 →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.IsDiffOnDiffContExistsPred σ Λ) ∧
  ∀ e g (Φ : MatrixLinearNs718 A g) Λ, Real e Φ → A.IsDiffOnDiffContExistsPred (e.comp (algebraMap K _)) Λ → ∃ P, LinearRecurrenceNs4 Λ P Φ.L.j

end TorsionPoints
