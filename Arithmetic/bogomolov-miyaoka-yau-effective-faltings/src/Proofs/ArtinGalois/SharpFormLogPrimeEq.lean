import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
import Proofs.CoreArithmetic.SharpFormCoreArithmeticNs2792
import Proofs.MatrixLinear.SharpFormSize
import Proofs.CoreArithmetic.SharpFormFiveExponentials
import Proofs.WittSubspace.SharpFormContradictionPlaquetteAnd

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open AbcStatement (tower)
open Fintype (card)

def IsLogPrimeEqPred (N : ℕ+) (S : ℕ) : ℕ+ := (N * factorial_2 (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def matrixSumDef_8 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def IsAbsExistsPred330 (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = schemesCurvesDef_680 (matrixSumDef_8 D (t ∘ I)) L h}

def IsValExistsPred114 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, SchemesCurvesSchemeNs O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * abelianHeightsDef_608 D u)
end

def Germ.IsLogExistsPred50 {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : Place F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ abelianHeightsDef_608 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (abelianHeightsDef_608 𝒢.D u))) - IsAbelianHeightsExistsPred190 w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def LogHeightDiscrFinrankStruct12 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.SchemesCurvesNs180 a 2 L 3 → 2 ^ (L + sumDef_256 a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.MatrixLinearNs2330 2 L u) → Exceptional (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : Place F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.IsLogExistsPred50 Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def ArtinGaloisStruct590 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.SchemesCurvesNs180 a X L 3 → (∀ l, 𝒢.MatrixLinearNs2330 X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, Sized2 X L 𝒢.T f → 𝒢.MatrixLinearNs2330 X L f

def NcardAbsStruct10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | AlgOfSize g T f}.Finite ∧ {f | AlgOfSize g T f}.ncard ≤ size (sumDef_256 g 2)

def NcardStruct : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.SchemesCurvesNs180 a X L 4 → s ≤ a → (∀ j, 𝒢.MatrixLinearNs2330 X L (t j)) → 𝒢.MatrixLinearNs2330 X L h → (IsAbsExistsPred330 𝒢.D t h).Finite ∧
    (IsAbsExistsPred330 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ IsAbsExistsPred330 𝒢.D t h, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 4) u

def ValStruct60 : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.SchemesCurvesNs180 a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.MatrixLinearNs2330 2 L (y i)) → (∀ j, 𝒢.MatrixLinearNs2330 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, SchemesCurvesSchemeNs O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : Place F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (IsLogPrimeEqPred N (size (L + sumDef_256 a 4))) * w.norm (𝒢.z.val (b j))

def ArtinGaloisStruct414 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.SchemesCurvesNs180 a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.MatrixLinearNs2330 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, SchemesCurvesSchemeNs O (t i)) →
    ∀ w : Place F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (IsLogPrimeEqPred 1 (size (L + sumDef_256 a 5)))

def ArtinGaloisStruct518 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : Place F) (N : ℕ+), 𝒢.SchemesCurvesNs180 a 2 L 3 → (∀ j, 𝒢.MatrixLinearNs2330 2 L (t j)) → 𝒢.MatrixLinearNs2330 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * IsLogPrimeEqPred N (size (L + sumDef_256 a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.MatrixLinearNs2330 2 L u) → IsValExistsPred114 𝒢.D Φ t b →
      𝒢.IsLogExistsPred50 Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.logNorm)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, SchemesCurvesSchemeNs O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * matrix_linear_eq_lem_128 𝒢.D (t ∘ I))) →
      𝒢.IsLogExistsPred50 (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def ArtinGaloisStruct56 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.SchemesCurvesNs180 a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.MatrixLinearNs2330 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.MatrixLinearNs2330 2 L (f i)) → (∀ l, 𝒢.MatrixLinearNs2330 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), SchemesCurvesSchemeNs O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : Place F → Fin q) (N : ℕ+),
    (∀ (w : Place F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + sumDef_256 a 3) * ((∑ᶠ w : Place F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (IsLogPrimeEqPred N (size (L + sumDef_256 a 5)) : ℕ)))

def SchemesCurvesNs394 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (F : Type) [Field F] [Algebra k F]
  (P : V.CoreArithmeticNs62 F), ∃ z : Arithmetic2.V.CoreArithmeticNs62 V.K F, z.val = P.value_2 ∧ (∀ f, f ∈ z.A ↔ PolynomialRingsNs314 P.pt f) ∧ MatrixLinearNs768.MatrixLinearNs82 z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def ValStruct54 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, SchemesCurvesSchemeNs O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.SchemesCurvesNs8) (φ κ : V.K), K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ) → K.IsSchemesCurvesMemPred18 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, SchemesCurvesSchemeNs O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * matrix_linear_eq_lem_128 deriv_sum_eq_of_coeff_lem (𝒜.t i ∘ I))) ∧
      ∀ (D : V.SchemesCurvesNs8) (h : V.K), D.IsClosedExistsPred2 → D.IsSchemesCurvesMemPred18 (𝒜.U i) h →
        IsValExistsPred114 deriv_sum_eq_of_coeff_lem (IsAbsExistsPred330 deriv_sum_eq_of_coeff_lem (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.SchemesCurvesNs8) (m : ℕ) (f σ : V.K), A.IsSchemesCurvesMemPred18 (𝒜.U i) f → A.AbelianHeightsNs520 m σ →
      ∀ O : ValuationSubring V.K, SchemesCurvesSchemeNs O (𝒜.t i) → σ * f ^ m ∈ O

def artinGaloisDef_780 (g j : ℕ) : ℕ := 2 ^ sumDef_256 g 5 + (Nat.log 2 (j + 1) + 1)

def IsArtinGaloisEqPred808 : Prop := ∀ e err, IsMvpolyPolyInfPlaceLePred2 e err →
  CoreArithmeticNs2792 (fun g j d => e g (artinGaloisDef_780 g j) d + tower 3 (sumDef_256 g 3))
    fun g j d L => err g (artinGaloisDef_780 g j) d L + (d * tower 4 (sumDef_256 g 4) : ℕ)

def AbelianHeightsNs548 : Prop := WittSubspaceNs188 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → WittSubspaceStruct6 → ∀ e err, IsMvpolyPolyInfPlaceLePred2 e err → LogHeightDiscrFinrankStruct12 e err
def IsArtinGaloisEqPred1944 : Prop := MvpolyPolySumStruct8 → WittSubspaceStruct6 → ArtinGaloisStruct590
def PolynomialRingsNs1420 : Prop := MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → NcardStruct
def WittSubspaceNs268 : Prop := WittSubspaceNs188 → MvpolyPolySumStruct8 → IsMvpolyPolyExistsPred72 → ValStruct60
def CoreArithmeticNs1180 : Prop := WittSubspaceNs188 → MvpolyPolySumStruct8 → ValStruct60 → ArtinGaloisStruct414
def WittSubspaceNormsNs : Prop := WittSubspaceNs188 → MvpolyPolySumStruct8 → IsWittTeichmullerMvpolyEqPred → ValStruct60 → ArtinGaloisStruct518
def PolynomialRingsNs1220 : Prop := WittSubspaceNs188 → IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → MatrixLinearNs1300 Lang.AbelianHeightsNs158 → MvpolyPolySumStruct8 → WittSubspaceStruct6 →
  ValStruct60 → ArtinGaloisStruct56
def MatrixLinearNs2812 : Prop := SchemesCurvesNs524 → SchemesCurvesNs884 → InjStruct16 → SchemesCurvesStruct44 → SchemesCurvesStruct272 →
  ValStruct54
def PolynomialRingsNs1440 : Prop := WittSubspaceNs188 → AbelianHeightsStruct226 → MvpolyPolySumStruct8 → SchemesCurvesNs394 → ValStruct54 → ArtinGaloisStruct590 → NcardAbsStruct10 →
  NcardStruct → ArtinGaloisStruct414 → ArtinGaloisStruct518 → ArtinGaloisStruct56 → (∀ e err, IsMvpolyPolyInfPlaceLePred2 e err → LogHeightDiscrFinrankStruct12 e err) →
  IsArtinGaloisEqPred808
def PolynomialRingsNs980 : Prop := WittSubspaceNs188 → AbelianHeightsStruct226 → SchemesCurvesNs394 → ValStruct54 → ArtinGaloisStruct414 → IsCoreArithmeticLePred46 fiveExponentials
def CoreArithmeticNs3326 : Prop := IsArtinGaloisEqPred808 → IsWittSubspaceEqPred314 → IsCoreArithmeticLePred46 fiveExponentials → IsCoreArithmeticEqPred600 ∧ IsCoreArithmeticEqPred2234
def AbelianHeightsNs200 : Prop := MvpolyPolySumStruct8 → MatrixLinearStruct268 → MvpolyPolyStruct328 → WittSubspaceStruct6 → IsWittSubspaceEqPred314 →
  MatrixLinearNs768.IsMvpolyPolyInfPlaceLePred wittSubspaceDef_714 wittSubspaceDef_714
def WittSubspaceNs90 : Prop := CombinatoricsGraphNs518 → IsWittSubspaceEqPred314 → MatrixLinearNs768.IsFinPlaceLogHeightDiscrExistsPred2 wittSubspaceDef_714 wittSubspaceDef_714

end Arithmetic2.V.SharpForm
