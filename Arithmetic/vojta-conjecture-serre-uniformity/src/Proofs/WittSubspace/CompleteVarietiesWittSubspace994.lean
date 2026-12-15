module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

abbrev wittSubspaceDef_994 {k : Type} [Field k] (V : SchemesCurvesNs610 k) : SchemesCurvesPointsNs k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def IsIdealIdealMemPred2 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} (D' : V.SchemesCurvesNs8) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def IsWittSubspaceEqPred1520 {k : Type} [Field k] (V : SchemesCurvesNs610 k) (A : (wittSubspaceDef_994 V).SchemesCurvesNs8) : Prop :=
  ∀ b, A.IsSchemesCurvesMemPred18 (V.artin_galois_eq_lem_7100 b) (V.coord 0 / V.coord b)

def IdealSuppStruct : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (D : V.X.IdealSheafData), SchemesCurvesNs636 D →
  ∃ D' : V.SchemesCurvesNs8, IsIdealIdealMemPred2 D' D ∧ D'.IsClosedExistsPred2 ∧ D'.supp_eventually_lem = D.support

def WittSubspaceStruct148 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k),
  ∃ A, IsWittSubspaceEqPred1520 V A ∧ A.MatrixLinearNs2662

def SchemesCurvesNs132 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k) (F : Type) [Field F]
  [Algebra k F] (P : V.CoreArithmeticNs62 F), ∃ P' : (wittSubspaceDef_994 V).CoreArithmeticNs62 F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ IsUnitAt (V := wittSubspaceDef_994 V) P.pt (f i)) →
      SchemesCurvesNs610.IsSchemesCurvesPropPred26 P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.value_2 ∘ f)

def SchemesCurvesNs616 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k) (D : V.X.IdealSheafData)
  (K D' A : (wittSubspaceDef_994 V).SchemesCurvesNs8) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.IsSchemesCurvesIffPred46 ω →
  IsIdealIdealMemPred2 D' D → IsWittSubspaceEqPred1520 V A → V.IsMvpolyPolyIdealExistsPred140 D a (f • ω) →
    ∀ x, PolynomialRingsNs314 x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def FinPlaceIdealAbsStruct : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
  (D : V.X.IdealSheafData) (D' : (wittSubspaceDef_994 V).SchemesCurvesNs8) (l : (wittSubspaceDef_994 V).SchemesCurvesNs790), SchemesCurvesNs636 D →
  IsIdealIdealMemPred2 D' D → D'.IsLogAbsExistsPred14 l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (wittSubspaceDef_994 V).CoreArithmeticNs62 F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.IsPrimeSpectrumIdealPropPred D (c • fun i => P.value_2 (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.IsPrimeSpectrumIdealPropPred D (c • fun i => P.value_2 (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (Place.bound (.inr w) N)

def SchemesCurvesSchemeNs2 : Prop := SchemesCurvesNs764 → IdealSuppStruct
def SchemesCurvesNs702 : Prop := SchemesCurvesNs190 → PolynomialRingsStruct268 → AbelianHeightsStruct226 → SchemesCurvesStruct222 → WittSubspaceStruct148
def SchemesCurvesNs302 : Prop := WittSubspaceNs188 → MvpolyPolyIdealStruct54 → MatrixLinearNs2628 → WittSubspaceStruct148 → IsLogHeightDiscrMatrixLePred →
  LogHeightFinrankLogStruct4 → SchemesCurvesNs120 → FinPlaceIdealAbsStruct
def WittSubspaceNs1014 : Prop := WittSubspaceNs188 → MatrixLinearNs2628 → SuppStruct16 → SchemesCurvesStruct294 → IsLogHeightDiscrMatrixLePred → LogHeightFinrankLogStruct4 →
  SchemesCurvesNs120 → SchemesCurvesNs884 → IdealSuppStruct → WittSubspaceStruct148 → SchemesCurvesNs132 → SchemesCurvesNs616 →
    FinPlaceIdealAbsStruct → CoreArithmeticStruct320 → IdealFinrankSuppStruct

end Arithmetic2.CompleteVarieties
