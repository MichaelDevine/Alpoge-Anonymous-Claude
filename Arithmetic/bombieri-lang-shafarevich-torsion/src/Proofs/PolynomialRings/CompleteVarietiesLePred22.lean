module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

def IsValLePred22 (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def PolynomialRingsNs196 : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, IsValLePred22 k τ c (MvPolynomial.aeval τ q * b i)

def ArtinGaloisNs2226 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → IsValLePred22 k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def LinIndepStruct10 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, IsValLePred22 k b e (f j)) → N ≤ C * (e + 1) ^ n

def PolynomialRingsStruct268 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (ι : Type) [Finite ι]
  (D : ι → V.SchemesCurvesNs8), ∃ (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).IsSchemesCurvesMemPred18 (𝒜.U i) f

def PolynomialRingsStruct338 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (A : V.SchemesCurvesNs8), A.MatrixLinearNs2662 →
  ∃ m σ, A.IsCoreArithmeticNeZeroPred6 m σ

def PolynomialRingsStruct262 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F)
    (w : Place F), (∀ j, PolynomialRingsNs314 P.pt (t j)) → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
      PolynomialRingsNs314 P.pt f ∧ w.norm (P.value_2 f) ≤ w.bound N'

def SchemesCurvesNs852 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, PolynomialRingsNs314 y (g a) ∧ PolynomialRingsNs314 y (c a) ∧ (IsUnitAt y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → PolynomialRingsNs314 y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, PolynomialRingsNs314 y (g a ^ e * f)

def LogAbsStruct2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (D : V.SchemesCurvesNs8) (l : V.SchemesCurvesNs790)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.IsLogAbsExistsPred14 l → D.IsSchemesCurvesMemPred18 U f →
  MvpolyPolyIdealStruct80 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
    P.pt ∈ U.1 → P.pt ∉ D.supp_eventually_lem → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.value_2 f))| ≤ Real.log (w.bound N')

def SuppStruct16 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (D : V.SchemesCurvesNs8) (l : V.SchemesCurvesNs790),
  D.IsLogAbsExistsPred14 l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ D.supp_eventually_lem →
    (l F P).support.Finite

def SchemesCurvesNs120 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f) ∧
  (∀ D : V.SchemesCurvesNs8, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supp_eventually_lem ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def WittSubspaceNs834 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Place k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (Place F)), (∀ w ∈ T, ∃ v ∈ S, w.LiesOver2 v) →
    ∑ w ∈ T, w.logNorm ≤ C * finrank k F

def ArtinGaloisNs438 : Prop := PolynomialRingsNs196 → ArtinGaloisNs2226 → LinIndepStruct10
def SchemesCurvesNs148 : Prop := SchemesCurvesStruct38 → SchemesCurvesNs688 → SchemesCurvesNs190 → LinIndepSumStruct12 → PolynomialRingsStruct268
def MatrixLinearNs1138 : Prop := LinIndepStruct10 → PolynomialRingsStruct268 → AbelianHeightsStruct226 → SchemesCurvesNs524 → PolynomialRingsStruct338
def WittSubspaceNs670 : Prop := WittSubspaceNs188 → PolynomialRingsStruct262
def CoreArithmeticNs1116 : Prop := WittSubspaceNs188 → PolynomialRingsStruct262 → SchemesCurvesNs852 → LogAbsStruct2
def WittSubspaceNs196 : Prop := WittSubspaceNs188 → SuppStruct16
def WittSubspaceNs980 : Prop := WittSubspaceNs188 → WittSubspaceNs834
def CoreArithmeticNs504 : Prop := WittSubspaceNs188 → PolynomialRingsStruct268 → PolynomialRingsStruct338 → AbelianHeightsStruct226 → SchemesCurvesNs884 → InjStruct16 →
  PolynomialRingsStruct262 → LogAbsStruct2 → SchemesCurvesNs120 → ∀ G₀, IsCoreArithmeticLePred46 G₀ → ∀ G,
    (IsCoreArithmeticEqPred1300 G → CoreArithmeticStruct320) ∧ (IsCoreArithmeticEqPred2884 G → CoreArithmeticStruct510)
def CoreArithmeticNs2212 : Prop := WittSubspaceNs188 → SuppStruct16 → SchemesCurvesNs120 → WittSubspaceNs834 →
  (CoreArithmeticStruct320 → FinrankStruct140 ∧ FinrankStruct38) ∧ (CoreArithmeticStruct510 → SumStruct140)

end Arithmetic2.CompleteVarieties
