module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.AbelianHeights.SchemeSettingIdealFinrankSupp
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

def LogStruct14 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s)
  (D : V.SchemesCurvesNs8) (f : Fin (q + 1) → V.K) (l : V.SchemesCurvesNs790), (∀ i, D.IsSchemesCurvesMemPred18 (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
    ∃ i, 𝒜.IsCoprimeLePred18 P w i ∧ l F P w = -Real.log (w.norm (P.value_2 (f i)))) → D.IsLogAbsExistsPred14 l

def MatrixLinearNs2628 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (D : V.SchemesCurvesNs8),
  ∃ l, D.IsLogAbsExistsPred14 l

def SchemesCurvesStruct294 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k),
  (∀ ω, ω ≠ 0 → ∃ K : V.SchemesCurvesNs8, K.IsSchemesCurvesIffPred46 ω) ∧ ∃ K : V.SchemesCurvesNs8, K.WittSubspaceNs614

def IsLogHeightDiscrMatrixLePred : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (ι : Type) [Fintype ι]
  (D : ι → V.SchemesCurvesNs8) (l : ι → V.SchemesCurvesNs790) (n : ι → ℤ) (f : V.K), (∀ i, (D i).IsLogAbsExistsPred14 (l i)) → f ≠ 0 →
  (∀ x, PolynomialRingsNs314 x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∉ Z →
      Real.log (w.norm (P.value_2 f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def LogHeightFinrankLogStruct4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (A : V.SchemesCurvesNs8)
  (l : V.SchemesCurvesNs790) (M : ℕ) (σ : Fin M → V.K), A.IsLogAbsExistsPred14 l → (∀ i, A.AbelianHeightsNs520 1 (σ i)) →
  (∀ x, ∃ i, IsUnitAt x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.value_2 (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.height_2 P - Height.logHeight (P.value_2 ∘ σ) / finrank k F| ≤ C

def SchemesCurvesStruct222 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (A : V.SchemesCurvesNs8) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.IsCoreArithmeticNeZeroPred6 m σ → A.MatrixLinearNs2662

def MatrixLinearNs2096 : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → HasNormalCrossings h

def SchemesCurvesNs764 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (D : V.SchemesCurvesNs8) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → SchemesCurvesNs636 I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.IsClosedExistsPred2

def SchemesCurvesNs816 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, PolynomialRingsNs314 x f) → f ∈ O) →
    ∃ x ∈ U.1, Dominates O (algebraMap (V.X.presheaf.stalk x) V.K)

def SchemesCurvesNs266 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (O : ValuationSubring V.K) (x y : V.X),
  Dominates O (algebraMap (V.X.presheaf.stalk x) V.K) → Dominates O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def SchemesCurvesNormsNs2 : Prop := WittSubspaceNs188 → PolynomialRingsStruct262 → SchemesCurvesNs816 → SchemesCurvesNs266 → LogStruct14
def SchemesCurvesNormsNs : Prop := PolynomialRingsStruct268 → LogStruct14 → MatrixLinearNs2628
def SchemesCurvesNs300 : Prop := SchemesCurvesNs688 → SchemesCurvesNs190 → LinIndepSumStruct12 → SchemesCurvesNs884 →
  IsSumExistsPred68 → SchemesCurvesStruct294
def SchemesCurvesValuesNs2 : Prop := WittSubspaceNs188 → PolynomialRingsStruct268 → AbelianHeightsStruct226 → PolynomialRingsStruct262 → LogAbsStruct2 →
  SchemesCurvesNs120 → ∀ G, IsCoreArithmeticLePred46 G → IsLogHeightDiscrMatrixLePred
def SchemesCurvesValuesNs : Prop := WittSubspaceNs188 → PolynomialRingsStruct268 → AbelianHeightsStruct226 → PolynomialRingsStruct262 → LogAbsStruct2 →
  SchemesCurvesNs120 → ∀ G, IsCoreArithmeticLePred46 G → LogHeightFinrankLogStruct4
def MatrixLinearNs2336 : Prop := LinIndepStruct10 → PolynomialRingsStruct268 → AbelianHeightsStruct226 → SchemesCurvesNs524 → SchemesCurvesStruct222

end Arithmetic2.CompleteVarieties
