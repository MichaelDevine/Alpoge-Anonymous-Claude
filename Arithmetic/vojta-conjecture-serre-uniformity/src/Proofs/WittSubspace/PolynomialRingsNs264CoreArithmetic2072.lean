module
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370
public import Proofs.AbelianHeights.AbcStatementLogHeightFinrank

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs264
def coreArithmeticDef_2072 : ℕ → ℕ := V.EffectiveForm.jump V.MatrixLinearNs768.coreArithmeticDef_2840
def mvpolyPolyDef_176 : ℕ → ℕ := V.EffectiveForm.jump V.MatrixLinearNs768.coreArithmeticDef_2614
end Arithmetic2.PolynomialRingsNs264

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

def IsMatrixLinearEqPred736 (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def IsWittSubspaceLePred192 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  IsWittSubspaceLePred70 g P T ∧ m + k + N ≤ g ∧ ∀ i, QuotOfSize g P.x (f i / P.matrixDetDef_90 (P.x ∘ T) ^ m)

def CoreArithmeticNs2054 (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, QuotOfSize g P.x (u l)) ∧ IsMatrixLinearEqPred736 P m k u f

def IsMvpolyPolyLogHeightEqPred (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs2054 g P m k f →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsWittSubspacePropPred18 (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), IsWittSubspaceLePred192 g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def Regular2 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.IsSumProdExistsPred2 m k (f i)

variable (G : ℕ → ℕ)

def IsWittSubspaceEqPred666 : Prop := IsMvpolyPolyLogHeightEqPred (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def IsMvpolyPolyLogHeightLePred6 : Prop := IsMvpolyPolyLogHeightEqPred (wittSubspaceDef_390 G) fun g m d L => m * (L / d) + G (g + d)
def LangVojtaWith : Prop :=
  IsWittSubspacePropPred18 (fun g P m f => CoreArithmeticNs2054 g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def IsWittSubspaceEqPred1030 : Prop :=
  IsWittSubspacePropPred18 (fun g P m f => CoreArithmeticNs2054 g P m 0 f) G (wittSubspaceDef_390 G) fun g d L => G g * (L / d) + G (g + d)
def BombieriLangWith : Prop :=
  IsWittSubspacePropPred18 (fun _ P m f => Regular2 P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def IsDiscrFinrankAbsLePred : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), IsWittSubspaceLePred192 g P T m 0 f →
    CoreArithmeticNs2054 g P m 0 f ∨ Regular2 P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (G g) (y ∘ T) ∧ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ≤ b}.encard ≤ G (g + b)

def IsWittSubspaceExistsPred222 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs2054 g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.FewOptimal (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDetDef_90 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDetDef_90 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → Fin n) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → Fin n),
        WittSubspaceNs1084.InfPlaceFinPlaceStruct12 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDetDef_90 (u a)))
          (fun a i => z.val (u a i)) (WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6

def MatrixLinearStruct260 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def PolynomialRingsNs1784 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), Regular2 P m k f →
  CoreArithmeticNs2054 (2 * (P.M + 1) ^ 2) P m k f
def PolynomialRingsNs1876 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∃ g T, IsWittSubspaceLePred192 g P T m k f ∧ CoreArithmeticNs2054 g P m k f
def PolynomialRingsNs464 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → HeightTransfer.NcardAbsStruct10 G → HeightTransfer.IsValExistsPred32 G →
  IsWittSubspaceExistsPred222 G'
def AbelianHeightsNs390 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → Field.IsMvpolyPolyExistsPred206 G → IsWittSubspaceExistsPred222 G →
  (CoreArithmeticNs3310.AbelianHeightsPointNs4 G → IsWittSubspaceEqPred666 G') ∧ (TensorLiouvilleTellNs.IsFinrankExistsPred64 G → IsMvpolyPolyLogHeightLePred6 G')
def AbelianHeightsNs368 : Prop := ∀ G G', Lift G G' → Lang.IsMvpolyPolyLogHeightExistsPred46 G →
  (IsWittSubspaceEqPred666 G → LangVojtaWith G') ∧ (IsMvpolyPolyLogHeightLePred6 G → IsWittSubspaceEqPred1030 G')
def PolynomialRingsNs1572 : Prop := PolynomialRingsNs1784 → ∀ G G', Lift G G' → LangVojtaWith G → BombieriLangWith G'
def AbelianHeightsNs224 : Prop := ∀ G G', Lift G G' → MatrixLinearStruct260 G'
def IsWittSubspaceEqPred952 : Prop := ∀ G G', Lift G G' → MatrixLinearStruct260 G → LangVojtaWith G → BombieriLangWith G → IsDiscrFinrankAbsLePred G'
def PolynomialRingsNs1596 : Prop := PolynomialRingsNs1876 → ∀ G, (IsWittSubspaceEqPred666 G → IsAbelianHeightsExistsPred188) ∧ (CoreArithmeticNs3170 G → IsMvpolyPolyLogHeightLePred6 G → IsAbelianHeightsExistsPred258) ∧
  (LangVojtaWith G → IsLogHeightFinrankExistsPred22)

def IsWittSubspaceEqPred4 : Prop := Computable coreArithmeticDef_2072 ∧ IsWittSubspaceEqPred666 coreArithmeticDef_2072 ∧ LangVojtaWith coreArithmeticDef_2072 ∧
  BombieriLangWith coreArithmeticDef_2072 ∧ IsDiscrFinrankAbsLePred coreArithmeticDef_2072
def MatrixLinearNs1664 : Prop := Computable mvpolyPolyDef_176 ∧ IsMvpolyPolyLogHeightLePred6 mvpolyPolyDef_176 ∧ IsWittSubspaceEqPred1030 mvpolyPolyDef_176
def ArtinGaloisNs760 : Prop := HeightTransfer.IsPolynomialRingsEqPred992 → HeightTransfer.IsPolynomialRingsEqPred126 → Lang.ArtinGaloisNs442 → IsComputableEqPred2 →
  PolynomialRingsNs1784 → PolynomialRingsNs464 → AbelianHeightsNs390 → AbelianHeightsNs368 → PolynomialRingsNs1572 → AbelianHeightsNs224 → IsWittSubspaceEqPred952 →
    (IsComputableEqPred30 → IsWittSubspaceEqPred4) ∧ (IsComputableEqPred54 → MatrixLinearNs1664)

end Arithmetic2.PolynomialRingsNs264
