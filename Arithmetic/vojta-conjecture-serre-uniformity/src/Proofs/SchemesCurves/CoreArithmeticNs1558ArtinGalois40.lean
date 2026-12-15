import Proofs.SchemesCurves.CoreArithmeticNs1558SchemesCurves308
import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement AlgebraicGeometry NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties
open Arithmetic2.CompleteVarieties.CoreArithmeticNs2554 Arithmetic2.PolynomialRingsNs1842 SchemesCurvesPointsNs Real

def artinGaloisDef_40 (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def schemesCurvesDef_834 (g : ℕ) : ℕ := size (artinGaloisDef_40 g + sumDef_256 (g + 1) 2)
def schemesCurvesDef_362 (g n : ℕ) : ℕ := schemesCurvesDef_834 g + (Nat.log 2 (n + 1) + 1)
def inj_exists_of_matrix_lem (g : ℕ) : ℕ := 2 ^ (schemesCurvesDef_834 g + 1)
def schemesCurvesDef_864 (g : ℕ) : ℕ+ := IsLogPrimeEqPred 1 (size (g + 1 + sumDef_256 (g + 1) 5))
def schemesCurvesDef_738 (g : ℕ) : ℕ+ := IsLogPrimeEqPred (schemesCurvesDef_864 g) (size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 4)) *
  (schemesCurvesDef_864 g ^ (g + 1) * IsLogPrimeEqPred (schemesCurvesDef_864 g) (size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 5))) *
    IsLogPrimeEqPred (schemesCurvesDef_864 g) (size (g + 1 + sumDef_256 (g + 1) 5))
def schemesCurvesDef_520 (g n : ℕ) : ℕ := tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] g (schemesCurvesDef_362 g n) + 1) ^ 5)

def IsSchemesCurvesPropPred108 {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, SchemesCurvesSchemeNs O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * abelianHeightsDef_608 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ abelianHeightsDef_608 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def IsIdealExistsPred34 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.SchemesCurvesNs8) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.PolynomialRingsNs10 g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) → K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ) → AlgOfSize g 𝒜.τ φ →
  𝒜.MvpolyPolyStruct58 g K i κ → IsIdealValProdExistsPred Y c W → c.num + c.den ≤ g → IsSumIffPred4 Y (𝒜.U i) h →
  IsSumIffPred4 W (𝒜.U i) j → (∀ l, AlgOfSize g 𝒜.τ (h l) ∧ AlgOfSize g 𝒜.τ (j l)) →
    IsSchemesCurvesPropPred108 deriv_sum_eq_of_coeff_lem {f | AlgOfSize (size (artinGaloisDef_40 g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def NcardStruct10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : Place F) (N : ℕ+), 𝒢.SchemesCurvesNs180 a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.MatrixLinearNs2330 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  IsSchemesCurvesPropPred108 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.IsLogExistsPred50 Φ (IsLogPrimeEqPred N (size (L + sumDef_256 a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.logNorm))

def IsSchemesCurvesEqPred122 : Prop := ∀ e err, LogHeightDiscrFinrankStruct12 e err →
  CoreArithmeticNs1558.CoreArithmeticNs2792 (fun g n d => e g (schemesCurvesDef_362 g n) d + size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3))
    fun g n d L => err g (schemesCurvesDef_362 g n) d L + d * (1 + 2 * log (schemesCurvesDef_738 g : ℕ))

def IsSchemesCurvesLePred48 : Prop := ∀ g n d, let c := size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3) + 2 * Nat.log 2 (schemesCurvesDef_738 g) + 4
  schemesCurvesDef_520 g n + c ≤ schemesCurvesDef_308 g n ∧ wittSubspaceDef_220 (g + d) (schemesCurvesDef_362 g n) + (d + 1) * c ≤ schemesCurvesDef_308 (g + d) n ∧
    schemesCurvesDef_308 (g + d) g ≤ schemesCurvesDef_872 (g + d)

def PolynomialRingsNs1722 : Prop := IdealStruct68 → DivisorialModels.ConvexMeasureNs2232 → IsPolynomialRingsLtPred100 →
  (∀ g, IsValExistsPred34 (g + 1) (abelian_heights_le_lem_190 (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → IsIdealExistsPred34
def CoreArithmeticNormsNs : Prop := WittSubspaceNs188 → MvpolyPolySumStruct8 → SharpForm.ValStruct60 → NcardStruct10
def CoreArithmeticNs3898 : Prop := WittSubspaceNs188 → AbelianHeightsStruct226 → MvpolyPolySumStruct8 → SchemesCurvesNs394 → ValStruct54 → ArtinGaloisStruct590 →
  PolynomialRingsNs1842.NcardAbsStruct10 → ArtinGaloisStruct414 → SharpForm.ArtinGaloisStruct518 → SharpForm.ArtinGaloisStruct56 → IsIdealExistsPred34 → NcardStruct10 →
  IsSchemesCurvesEqPred122
def CoreArithmeticNs2816 : Prop := WittSubspaceNs66.IsCoreArithmeticLePred296 → IsSchemesCurvesLePred48
def CoreArithmeticNs1736 : Prop := IsSchemesCurvesLePred48 →
  ((CoreArithmeticNs1558.CoreArithmeticNs2792 (fun g n d => wittSubspaceDef_220 (g + d) (schemesCurvesDef_362 g n) + size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3))
      fun g n d L => L + wittSubspaceDef_220 (g + d) (schemesCurvesDef_362 g n) + d * (1 + 2 * log (schemesCurvesDef_738 g : ℕ))) →
    CoreArithmeticNs1558.IsCoreArithmeticEqPred600 ∧ IsSchemesCurvesEqPred234 schemesCurvesDef_872) ∧
  ((CoreArithmeticNs1558.CoreArithmeticNs2792 (fun g n _ => schemesCurvesDef_520 g n + size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3)) fun g n d L =>
      schemesCurvesDef_520 g n * (d * (1 + log d) ^ schemesCurvesDef_520 g n + L) + d + d * (1 + 2 * log (schemesCurvesDef_738 g : ℕ))) →
    IsLogEqPred4)
def CoreArithmeticNs2886 : Prop := WittSubspaceNs188 → CompleteVarieties.PolynomialRingsStruct268 → PolynomialRingsStruct338 → AbelianHeightsStruct226 → SchemesCurvesNs884 →
  InjStruct16 → PolynomialRingsStruct262 → CompleteVarieties.LogAbsStruct2 → SchemesCurvesNs120 → SchemesCurvesNs508 →
  CoreArithmeticNs2554.LogAbsStruct2 → ∀ G₀, IsCoreArithmeticLePred46 G₀ → IsLogEqPred4 → IdealStruct46
def CoreArithmeticNs652 : Prop := WittSubspaceNs66.IsCoreArithmeticLePred296 → ∀ g j, polynomialRingsDef_964 g j ≤ threeFold g j

end Arithmetic2.CoreArithmeticNs1558
