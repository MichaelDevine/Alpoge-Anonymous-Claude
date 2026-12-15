module
public import Proofs.SchemesCurves.CoreArithmeticNs2554DefsLinearRecurrence166
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AbcStatement AlgebraicGeometry NumberField Module IsLocalRing Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

def IsMvpolyPolyEqPred96 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, IsDivisorial ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def PolynomialRingsComapNs : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → IsDivisorial ℚ n O → IsDivisorial ℚ n (O.comap (algebraMap K M))

def PolynomialRingsNs346 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), IsDivisorial ℚ n O → IsDivisorial k n O

def IdealStruct68 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.SchemesCurvesNs8)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → MvpolyPolyIdealStruct80 U t →
  (∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0) → K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef τ) → K.IsSchemesCurvesMemPred18 U κ →
  IsIdealValProdExistsPred Y c W → IsSumIffPred4 Y U h → IsSumIffPred4 W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, IsDivisorial ℚ V.dim O → SchemesCurvesSchemeNs O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => deriv_sum_eq_of_coeff_lem b (u a) / u a).det ^ c.den)

def SchemesCurvesNs508 : Prop := ∀ (k : Type) [Field k] (V : SchemesCurvesPointsNs k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, IsSumIffPred4 Y U fun i : Fin m => h i

def LogAbsStruct2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (Y : V.X.IdealSheafData)
  (l : V.SchemesCurvesNs790) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), IsLogAbsExistsPred14 Y l →
  IsSumIffPred4 Y U h → MvpolyPolyIdealStruct80 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.CoreArithmeticNs62 F) (w : Place F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.value_2 (h i)))| ≤ Real.log (w.bound N')

def MatrixLinearNs2628 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (Y : V.X.IdealSheafData),
  ∃ l, IsLogAbsExistsPred14 Y l

def IdealStruct92 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (Y : V.X.IdealSheafData),
  SchemesCurvesNs636 Y → IsSchemesCurvesEqPred374 Y 1

def IdealClosedSuppStruct2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    IsPartOfParameters z ∧ ∀ i, algebraMap _ V.K (z i) ∈ IsAbsExistsPred368 Y x) → IsSchemesCurvesEqPred374 Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def IsValExistsPred16 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → e ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) →
  (∀ i, AlgOfSize g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O →
    SchemesCurvesSchemeNs O t → ∃ u i, 1 ≤ O.valuation (b i * P.matrixDetDef_90 u ^ e)) →
  ∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O t → ∃ u i, (∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) ∧ P.matrixDetDef_90 u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.matrixDetDef_90 u ^ e)

def IsValExistsPred82 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → (∀ i, AlgOfSize g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O → SchemesCurvesSchemeNs O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.matrixDetDef_90 u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial_2 g)) → ∃ u i, (∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) ∧
      P.matrixDetDef_90 u ≠ 0 ∧
        1 ≤ w.bound (factorial_2 (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.matrixDetDef_90 u)) ^ e)

def PolynomialRingsNs1562 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → PolynomialRingsNs858.PolynomialRingsStruct430 → PolynomialRingsComapNs → IsMvpolyPolyEqPred96
def SchemesCurvesNs320 : Prop := SchemesCurvesNs816 → SchemesCurvesNs884 → InjStruct16 → PolynomialRingsNs346 → IdealStruct68
def CoreArithmeticNs1116 : Prop := WittSubspaceNs188 → PolynomialRingsStruct262 → SchemesCurvesNs852 → LogAbsStruct2
def ArtinGaloisNs2334 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsMvpolyPolyEqPred96 → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsAbsMemPred12 G → PolynomialRingsNs858.IsCardExistsPred66 G → IsValExistsPred16 G'
def MatrixLinearNs2284 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → ValStruct60 G →
  IsValExistsPred16 G → IsValExistsPred82 G'
def CoreArithmeticNs3132 : Prop := WittSubspaceNs188 → AbelianHeightsStruct226 → SchemesCurvesNs884 → InjStruct16 → SchemesCurvesStruct44 → IdealStruct68 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs2880 G → IsCoreArithmeticLePred46 G → IsValExistsPred82 G → IsValExistsPred54 G →
    ArtinGaloisStruct56 G → (IsAbelianHeightsEqPred954 G → IsSchemesCurvesEqPred234 G') ∧ (IsAbelianHeightsEqPred1016 G → IsSchemesCurvesEqPred322 G')
def CoreArithmeticNs2308 : Prop := WittSubspaceNs188 → PolynomialRingsStruct268 → PolynomialRingsStruct338 → AbelianHeightsStruct226 → SchemesCurvesNs884 → InjStruct16 →
  PolynomialRingsStruct262 → CompleteVarieties.LogAbsStruct2 → SchemesCurvesNs120 → SchemesCurvesNs508 → LogAbsStruct2 → ∀ G₀, IsCoreArithmeticLePred46 G₀ →
    ∀ G, (IsSchemesCurvesEqPred234 G → IdealStruct84) ∧ (IsSchemesCurvesEqPred322 G → IdealStruct86)
def SchemesCurvesNs858 : Prop := WittSubspaceNs188 → SchemesCurvesNs688 → IdealStruct84 → IdealStruct54
def SchemesCurvesNormsNs : Prop := WittSubspaceNs188 → PolynomialRingsStruct268 → PolynomialRingsStruct262 → SchemesCurvesNs508 → MatrixLinearNs2628
def SchemesCurvesNs600 : Prop := IdealSuppStruct → SchemesCurvesStruct294 → SchemesCurvesNs688 → SchemesCurvesNs884 →
  SchemesCurvesStruct272 → IdealStruct92
def SchemesCurvesNs480 : Prop := SchemesCurvesNs578 → SchemesCurvesNs846 → SchemesCurvesNs688 → LinIndepSumStruct12 →
  IsSumExistsPred68 → MatrixLinearNs1660 → SchemesCurvesNs884 → SchemesCurvesNs508 → IdealClosedSuppStruct2

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
