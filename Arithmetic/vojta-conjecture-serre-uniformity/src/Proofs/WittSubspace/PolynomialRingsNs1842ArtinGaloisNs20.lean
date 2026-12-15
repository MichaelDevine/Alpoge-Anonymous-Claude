module
public import Proofs.ArtinGalois.PolynomialRingsNs1842ArtinGalois874
public import Proofs.PolynomialRings.PolynomialRingsNs1842MatrixDetSum

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels Real

structure ArtinGaloisNs20 (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : CoreArithmeticNs62 P.K F) : Prop where
  generic : IsWittSubspaceMemPred14 s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, AlgOfSize s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : Place F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : Place F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, IsFrame s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def IsCombinatoricsGraphExistsPred2 : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), IsPolynomialRingsLePred166 a P T → IsValExistsPred56 g P T e t b → IsFrame g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : FinitePlace F), ArtinGaloisNs20 s N E P T z →
    Place.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IsFrame s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.matrixDetDef_90 u')) ^ e ∨
        exp (L * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u)) ≤ w (z.val (P.matrixDetDef_90 u')))

def IsWittSubspaceExistsPred76 : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), IsPolynomialRingsLePred166 a P T → IsPolynomialRingsPropPred58 g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F), ArtinGaloisNs20 s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, IsFrame s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.matrixDetDef_90 u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.matrixDetDef_90 u)) ^ e)

def IsSumExistsPred82 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), IsPolynomialRingsLePred166 a P T → IsValExistsPred56 g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F), ArtinGaloisNs20 s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, IsFrame s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def IsWittSubspaceExistsPred48 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsPolynomialRingsLePred166 a P T → IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T →
  (∀ i, IsValExistsPred36 P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F), ArtinGaloisNs20 s N E P T z →
    ∃ u, IsFrame s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def IsWittSubspaceEqPred362 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  IsPolynomialRingsLePred166 a P T → IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → (∀ i, AlgOfSize (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
      let c := fun w : Place F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def IsLogHeightFinrankNeZeroPred2 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsPolynomialRingsLePred166 a P T → IsWittSubspaceLePred192 g P T m k f → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T →
  (∀ i, IsValExistsPred36 P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), ArtinGaloisNs20 s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def WittSubspaceWeightsNs : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), IsPolynomialRingsLePred166 a P T →
  IsWittSubspaceLePred70 g P T → (∀ i, AlgOfSize g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, ArtinGaloisNs2378 (g + 1) G ∧ IsWittSubspaceEqPred362 (g + 1) G ∧ IsLogHeightFinrankNeZeroPred2 (g + 1) G ∧ WittSubspaceWeightsNs (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def IsAbsExistsPred316 (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), IsPolynomialRingsLePred166 (g + 1) P T → IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : CoreArithmeticNs62 P.K F, z.val ∘ P.x = y ∧
        ArtinGaloisNs20 (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def WittSubspaceNs1040 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → IsValExistsPred66 a G → IsCombinatoricsGraphExistsPred2 a G'
def PolynomialRingsNs686 : Prop := WittSubspaceNs188 → ∀ a G G', CoreArithmeticNs24 a G G' → IsValExistsPred34 a G → IsWittSubspaceExistsPred76 a G'
def IsWittSubspaceEqPred222 : Prop := WittSubspaceNs188 → ∀ a G G', CoreArithmeticNs24 a G G' → IsWittSubspaceExistsPred76 a G → IsCombinatoricsGraphExistsPred2 a G → IsSumExistsPred82 a G'
def PolynomialRingsNs422 : Prop := WittSubspaceNs188 → ∀ a G G', CoreArithmeticNs24 a G G' → IsWittSubspaceEqPred362 a G → IsWittSubspaceExistsPred76 a G → IsSumExistsPred82 a G →
  IsWittSubspaceExistsPred48 a G'
def AbelianHeightsNs226 : Prop := WittSubspaceNs188 → ∀ a G G', CoreArithmeticNs24 a G G' → IsWittSubspaceEqPred362 a G'
def AbelianHeightsNs286 : Prop := WittSubspaceNs188 → WittSubspaceNs1084.IsFinrankAbsSumExistsPred2 → ∀ a G G', CoreArithmeticNs24 a G G' → IsWittSubspaceEqPred362 a G →
  IsWittSubspaceExistsPred48 a G → IsLogHeightFinrankNeZeroPred2 a G'
def PolynomialRingsNs1688 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → WittSubspaceWeightsNs a G'
def AbelianHeightsNs390 : Prop := ConvexMeasureNs2232 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  IsAbsExistsPred316 s N e err → WittSubspaceNs612 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def AbelianHeightsNs368 : Prop := ConvexMeasureNs2232 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  IsAbsExistsPred316 s N e err → IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def PolynomialRingsNs1200 : Prop := SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → CoreArithmeticNs2554.PolynomialRingsNs346 →
  ∀ A e err, IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) A e err →
    IsArtinGaloisEqPred1506 (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end Arithmetic2.PolynomialRingsNs1842
