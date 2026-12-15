module
public import Proofs.SchemesCurves.SchemeSettingDefsSchemesCurves458
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
def schemesCurvesDef_790 : ℕ → ℕ := EffectiveForm.jump PolynomialRingsNs858.mvpolyPolyDef_968
def mvpolyPolyIdealDef_190 : ℕ → ℕ := EffectiveForm.jump PolynomialRingsNs858.polynomialRingsDef_126
end Arithmetic2.V.SchemeSetting

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm SchemesCurvesNs610

def IsIdealPropPred4 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesNs610 k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  IsWittSubspaceLePred70 g d.idealDef_2 (fun l => schemesCurvesDef_606 (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, QuotOfSize g (V.schemesCurvesDef_318 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def IsIdealSuppLePred2 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData)
    (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    SchemesCurvesNs636 D → (∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) → a ≤ g → IsIdealPropPred4 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsSchemesCurvesPropPred26 P V.coord y → IsSchemesCurvesPropPred26 P ω z → y 0 ≠ 0 →
        (Exceptional (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.idealDef_112 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def IsSchemesCurvesEqPred344 : Prop := IsIdealSuppLePred2 (wittSubspaceDef_390 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def IsSchemesCurvesEqPred120 : Prop := IsIdealSuppLePred2 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def IsSchemesCurvesEqPred194 : Prop := InjStruct16 → MvpolyPolyIdealStruct194 → IdealStruct12 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsLogHeightDiscrFinrankExistsPred32 G → IsMvpolyPolyIdealExistsPred186 G →
    (PolynomialRingsNs858.IsPolynomialRingsEqPred1520 G → IsSchemesCurvesEqPred344 G') ∧ (PolynomialRingsNs858.IsPolynomialRingsEqPred308 G → IsSchemesCurvesEqPred120 G')
def IsSchemesCurvesEqPred198 : Prop := IdealStruct42 → ∀ G, IsSchemesCurvesEqPred344 G → IdealFinrankSuppStruct

def IsComputableEqPred112 : Prop := (Computable schemesCurvesDef_790 ∧ IsSchemesCurvesEqPred344 schemesCurvesDef_790) ∧
  Computable mvpolyPolyIdealDef_190 ∧ IsSchemesCurvesEqPred120 mvpolyPolyIdealDef_190

end Arithmetic2.V.SchemeSetting
