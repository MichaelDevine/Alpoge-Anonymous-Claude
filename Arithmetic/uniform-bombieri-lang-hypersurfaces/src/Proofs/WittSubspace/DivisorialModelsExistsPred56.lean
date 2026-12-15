module
public import Proofs.AbelianHeights.DivisorialModelsCoreArithmetic2840
public import Proofs.PolynomialRings.DivisorialModelsRing

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Real

def IsValExistsPred56 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  IsWittSubspaceLePred70 g P T ∧ CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, AlgOfSize g (P.x ∘ T) (t j)) ∧
    AlgOfSize g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O → SchemesCurvesSchemeNs O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.matrixDetDef_90 u ^ e)

def IsFrame (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, AlgOfSize g (P.x ∘ T) (u l)) ∧ P.matrixDetDef_90 u ≠ 0

open Classical in
def IsWittSubspaceExistsPred294 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : Place F) : ℝ :=
  if ∃ v, w = .inr v ∧ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v then w.logNorm else 0

variable (G : ℕ → ℕ)

def IsValExistsPred66 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), IsValExistsPred56 g P T e t b → SchemesCurvesSchemeNs O t → IsFrame g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.matrixDetDef_90 u ^ e) ∨ ∃ u', IsFrame (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.matrixDetDef_90 u) < O.valuation (P.matrixDetDef_90 u')

def IsLinearRecurrenceExistsPred2 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → IsWittSubspaceMemPred14 (G g) E.y z → Place.bound (.inr w) (factorial_2 (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, AlgOfSize g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def IsCombinatoricsGraphExistsPred2 (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → IsValExistsPred56 g P T e t b → IsFrame g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : FinitePlace F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
    Place.bound (.inr w) (factorial_2 (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IsFrame (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.matrixDetDef_90 u')) ^ e ∨
          exp (L * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u)) ≤ w (z.val (P.matrixDetDef_90 u')))

def IsSumExistsPred82 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  IsValExistsPred56 g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F),
    IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, IsFrame (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) +
        log (w.bound (factorial_2 (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def IsWittSubspaceExistsPred48 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → (∀ i, IsValExistsPred36 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
    ∃ u, IsFrame (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w) +
        log (w.bound (factorial_2 (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def IsWittSubspaceExistsPred72 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), IsWittSubspaceLePred70 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : CoreArithmeticNs62 P.K F, IsWittSubspaceMemPred14 g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def IsWittSubspaceEqPred362 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → (∀ i, AlgOfSize (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
      let c := fun w : Place F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def IsLogHeightFinrankNeZeroPred : Prop := ∀ e err, IsFinrankLogSuppExistsPred e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → (∀ i, IsValExistsPred36 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred14 (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    Exceptional (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def PolynomialRingsNs1686 : Prop := MatrixLinearNs2156 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs748 G → CoreArithmeticNs50 G → IsValExistsPred66 G'
def PolynomialRingsNs1128 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → ValStruct60 G → IsLinearRecurrenceExistsPred2 G'
def WittSubspaceNs1068 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsLinearRecurrenceExistsPred2 G → IsValExistsPred66 G → IsCombinatoricsGraphExistsPred2 G' (· = 1)
def WittSubspaceNs1040 : Prop := WittSubspaceNs188 → ∀ G G', CoreArithmeticNs78 1 G G' → IsCombinatoricsGraphExistsPred2 G (· = 1) → IsCombinatoricsGraphExistsPred2 G' fun _ => True
def IsWittSubspaceEqPred222 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → CoreArithmeticNs2554.IsValExistsPred82 G →
  IsCombinatoricsGraphExistsPred2 G (fun _ => True) → IsSumExistsPred82 G'
def PolynomialRingsNs422 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittSubspaceEqPred362 G → CoreArithmeticNs2554.IsValExistsPred82 G →
  IsSumExistsPred82 G → IsWittSubspaceExistsPred48 G'
def IsWittSubspaceEqPred310 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → Field.IsMvpolyPolyExistsPred206 G →
  IsWittSubspaceExistsPred72 G'
def AbelianHeightsNs226 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumLePred28 G → IsWittSubspaceEqPred362 G'
def AbelianHeightsNs416 : Prop := WittSubspaceNs188 → WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittSubspaceEqPred362 G →
  IsWittSubspaceExistsPred48 G → IsLogHeightFinrankNeZeroPred G'
def AbelianHeightsNs390 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittSubspaceEqPred362 G → IsWittSubspaceExistsPred72 G → IsLogHeightFinrankNeZeroPred G →
  (IsAbelianHeightsEqPred1016 G → IsWittSubspaceEqPred666 G') ∧ (IsAbelianHeightsEqPred954 G → IsMvpolyPolyLogHeightLePred6 G')
def AbelianHeightsNs368 : Prop := ∀ G G', Lift G G' → Lang.IsMvpolyPolyLogHeightExistsPred46 G →
  (IsWittSubspaceEqPred666 G → LangVojtaWith G') ∧ (IsMvpolyPolyLogHeightLePred6 G → IsWittSubspaceEqPred1030 G')
def PolynomialRingsNs1572 : Prop := SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → CoreArithmeticNs2554.PolynomialRingsNs346 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → LangVojtaWith G → SchemeSetting.BombieriLangWith G'

end Arithmetic2.DivisorialModels
