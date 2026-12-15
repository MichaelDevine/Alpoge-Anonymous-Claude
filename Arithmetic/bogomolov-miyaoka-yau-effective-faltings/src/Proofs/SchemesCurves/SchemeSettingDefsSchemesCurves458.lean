module
public import Proofs.AbelianHeights.SchemeSettingIdealFinrankSupp
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
def schemesCurvesDef_458 : ℕ → ℕ := EffectiveForm.jump PolynomialRingsNs264.mvpolyPolyDef_176
def mvpolyPolyIdealDef_34 : ℕ → ℕ := EffectiveForm.jump PolynomialRingsNs264.coreArithmeticDef_2072
end Arithmetic2.V.SchemeSetting

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm SchemesCurvesNs610

section Defs
variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesNs610 k} {D : V.X.IdealSheafData}

def IsIdealSumIdealExistsPred (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def schemesCurvesDef_606 {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def IsSchemesCurvesPropPred112 (g : ℕ) (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  IsWittSubspaceLePred70 g d.idealDef_2 (fun l => schemesCurvesDef_606 (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, QuotOfSize g (V.schemesCurvesDef_318 d.θ) (u l)) ∧ IsIdealSumIdealExistsPred D u) ∧
    ∀ i, ∃ f : V.K, QuotOfSize g (V.schemesCurvesDef_318 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def IsIdealSuppLePred4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData)
    (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) → a ≤ g → IsSchemesCurvesPropPred112 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsSchemesCurvesPropPred26 P V.coord y → IsSchemesCurvesPropPred26 P ω z → y 0 ≠ 0 →
        (Exceptional (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.idealDef_112 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def IsSchemesCurvesEqPred268 : Prop := IsIdealSuppLePred4 (wittSubspaceDef_390 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def IsSchemesCurvesEqPred256 : Prop := IsIdealSuppLePred4 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def IsLogHeightDiscrFinrankExistsPred32 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (Exceptional g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def IsMvpolyPolyIdealExistsPred186 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
  (D : V.X.IdealSheafData) (d : V.CoreArithmeticNs244 D), (Exceptional g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.IsWittMvpolyPropPred12 D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 (schemesCurvesDef_662 V.M d.θ y) ≤ V.idealDef_112 D y + G g ∧
        Height.logHeight (schemesCurvesDef_662 V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def IsIdealEqPred2 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
  (D : V.X.IdealSheafData) (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), IsSchemesCurvesPropPred74 d.deriv_sum_eq_of_coeff_lem E →
    (∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) → IsSchemesCurvesPropPred112 g d T ω →
      PolynomialRingsNs264.CoreArithmeticNs2054 (g + 2 * (g + 1) ^ 2) d.idealDef_2 1 a fun i => E (ω i)
def IdealStruct42 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
  (D : V.X.IdealSheafData), SchemesCurvesNs636 D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.CoreArithmeticNs244 D) (T : Fin V.dim → Fin (V.M + 1)), IsSchemesCurvesPropPred112 g d T ω

def IsSchemesCurvesEqPred164 : Prop := ∀ G G', Lift G G' → IsLogHeightDiscrFinrankExistsPred32 G'
def IsSchemesCurvesEqPred142 : Prop := ∀ G G', Lift G G' → IsLogHeightDiscrFinrankExistsPred32 G → IsMvpolyPolyIdealExistsPred186 G'
def IsSchemesCurvesEqPred76 : Prop := IdealPrimeStruct60 → IsSumExistsPred68 → IsIdealEqPred2
def IsSchemesCurvesEqPred36 : Prop := InjStruct16 → SchemesCurvesStruct66 → MvpolyPolyIdealStruct194 → IsIdealEqPred2 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsLogHeightDiscrFinrankExistsPred32 G → IsMvpolyPolyIdealExistsPred186 G →
    (PolynomialRingsNs264.IsMvpolyPolyLogHeightLePred6 G → IsSchemesCurvesEqPred268 G') ∧ (PolynomialRingsNs264.IsWittSubspaceEqPred666 G → IsSchemesCurvesEqPred256 G')
def IsSchemesCurvesEqPred42 : Prop := IdealStruct32 → SchemesCurvesStruct244 → IdealPrimeStruct46 → ClosedStruct2 →
  ClosedSumStruct → IdealStruct42
def IsSchemesCurvesEqPred180 : Prop := IdealStruct42 → ∀ G, IsSchemesCurvesEqPred268 G → IdealFinrankSuppStruct

def IsComputableEqPred8 : Prop := (Computable schemesCurvesDef_458 ∧ IsSchemesCurvesEqPred268 schemesCurvesDef_458) ∧
  Computable mvpolyPolyIdealDef_34 ∧ IsSchemesCurvesEqPred256 mvpolyPolyIdealDef_34

end Arithmetic2.V.SchemeSetting
