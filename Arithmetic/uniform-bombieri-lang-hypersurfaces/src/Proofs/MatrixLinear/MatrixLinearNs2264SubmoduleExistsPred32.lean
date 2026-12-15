module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.ArtinGalois.PolynomialRingsNs14Subst
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12 Arithmetic2.V.CoreArithmeticNs144
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (WittSubspaceNs188)
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2 IsSumEqZeroPred26 SumProdStruct22 MatrixLinearNs58)
open Fintype (card)
variable (G : ℕ → ℕ)

def IsSubmoduleExistsPred32 : Prop := ∀ (X : ComplexAnalyticNs64) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.SchemesCurvesNs180 g (G e) J → X.IsSubmoduleMemPred18 g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.MatrixLinearNs220 (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.CombinatoricsGraphNs372 e Φ → X.IsMatrixDetExistsPred60 E Φ v Λ → X.IsMatrixDetExistsPred60 E Φ v' Λ

def MatrixDetStruct34 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), IsSumEqZeroPred26 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ a b) (x l)).det ≠ 0

def IsMatrixLinearEqZeroPred20 : Prop := ∀ (X : ComplexAnalyticNs64) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.PolynomialRingsNs10 g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize g X.y (u a (X.T i))) → AlgOfSize g X.y x →
    AlgOfSize (G g) X.y (abs_sum_exists_of_deg_lem u x)

def IsMatrixLinearExistsPred338 : Prop := ∀ (X : ComplexAnalyticNs64) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.PolynomialRingsNs10 g →
  X.MatrixLinearNs220 g v → k ≤ g → X.IsMatrixLinearExistsPred284 (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, IsSumEqZeroPred26 v (power_2 (k := k) (X.T ∘ i))

def IsMvpolyPolyTotDegExistsPred50 : Prop := ∀ (X : ComplexAnalyticNs64) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.PolynomialRingsNs10 g → X.MatrixLinearNs220 g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, AlgOfSize (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ Bounded2 (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b)

def IsSumExistsPred72 : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : ComplexAnalyticNs64) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.MatrixLinearNs220 g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, padicNormAbsPrimeDef w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b)) = 0

def IsPrimeLePred60 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v →
    X.IsMatrixDetExistsPred60 E Φ v Λ → X.convex_measure_eq_lem_7024 E Φ v ≤ r * Λ + G r

def IsMatrixPrimeExistsPred4 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v → FewOptimal g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.CombinatoricsGraphNs372 (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, padicNormAbsPrimeDef w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        padicNormAbsPrimeDef w (X.z.val (abs_sum_exists_of_deg_lem (fun j => ∑ b, c (a j) b • v b) x)) * X.IsMatrixDetPrimeMemPred E Φ v w ^ 2 ^ m ≤
          X.IsMatrixDetPrimeMemPred E Φ' v w ^ 2 ^ m

def SumStruct36 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : CoreArithmeticNs62 K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, abs_sum_exists_of_deg_lem (v ∘ a) h ∈ z.A ∧ (∀ j b, abs_sum_exists_of_deg_lem (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, abs_sum_exists_of_deg_lem (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (abs_sum_exists_of_deg_lem (v ∘ a) (x l))

def IsPrimeSumExistsPred10 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.SchemesCurvesNs180 g (G g) J →
  X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.IsMatrixDetExistsPred60 E Φ v (-Λ) →
  (∀ w b, padicNormAbsPrimeDef w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.CombinatoricsGraphNs372 (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.convex_measure_eq_lem_7024 E Φ' v - X.convex_measure_eq_lem_7024 E Φ v) + G g

def MatrixLinearNs2156 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ), X.PolynomialRingsNs10 g →
  (∀ ξ : Fin X.s → X.K, (∀ i, AlgOfSize g X.y (ξ i)) → abelianHeightsDef_608 X.D ξ ≠ 0 → ∃ D, IsArtinGaloisPropPred130 X.κ D ξ ∧ X.MatrixLinearNs220 (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, AlgOfSize g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, MatrixLinearNs2526.TorusFourierNs6 X.κ D t ∧ X.MatrixLinearNs220 (G g) D

def IsInjExistsPred32 : Prop := ∀ (X : ComplexAnalyticNs64) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.PolynomialRingsNs10 g → b + r = X.s → MatrixLinearNs2526.TorusFourierNs6 X.κ D t → X.MatrixLinearNs220 g D → X.MatrixLinearNs220 g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ AlgOfSize (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), IsArtinGaloisPropPred130 X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ artinGaloisDef_1028 X.κ t) →
        (abelianHeightsDef_608 D τ * abelianHeightsDef_608 v (ξ ∘ B')) ^ 2 = (Δ * abelianHeightsDef_608 X.D ξ * abelianHeightsDef_608 (D' ∘ B) τ) ^ 2

open Classical in
def IsLogPrimeExistsPred2 (X : ComplexAnalyticNs64) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 D τ))) -
    w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def IsPrimeSuppSumNeZeroPred : Prop := ∀ (X : ComplexAnalyticNs64) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.IsMatrixLinearPropPred40 G g J → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
  MatrixLinearNs2526.TorusFourierNs6 X.κ D t → (∀ w, abelianHeightsDef_608 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ artinGaloisDef_1028 X.κ t ∧ AlgOfSize g X.y (τ w k)) →
    (Function.support fun w => IsLogPrimeExistsPred2 X D (τ w) w).Finite ∧ ∑ᶠ w, IsLogPrimeExistsPred2 X D (τ w) w ≤ J / (g + 1)

def IsLogPrimeExistsPred : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → MatrixLinearNs2526.TorusFourierNs6 X.κ D t → X.MatrixLinearNs220 g D →
  X.MatrixLinearNs220 g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, abelianHeightsDef_608 D τ ≠ 0 ∧
    (∀ k, τ k ∈ artinGaloisDef_1028 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧
      Real.log (X.IsMatrixDetPrimeMemPred E Φ X.D w) + Real.log (padicNormAbsPrimeDef w Δ) ≤ Real.log (X.IsMatrixDetPrimeMemPred E Φ v w) + IsLogPrimeExistsPred2 X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def IsMatrixLinearEqPred348 : Prop := SumStruct56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsSumExistsPred128 G →
  IsSubmoduleExistsPred32 G'
def IsMatrixLinearEqPred1350 : Prop := MatrixLinearNs58 → MatrixDetStruct34
def IsMatrixLinearEqPred1122 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMatrixLinearEqZeroPred20 G'
def IsMatrixLinearEqPred1804 : Prop := SumStruct56 → MatrixDetStruct34 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsMatrixLinearEqZeroPred20 G → IsMatrixLinearExistsPred338 G'
def IsMatrixLinearEqPred210 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred128 G → IsMvpolyPolyTotDegExistsPred50 G'
def IsMatrixLinearEqPred638 : Prop := ∀ G G', Lift G G' → SchemesCurvesNs258 G → IsSumExistsPred128 G → IsMvpolyPolyTotDegExistsPred50 G → IsSumExistsPred72 G'
def IsMatrixLinearEqPred1102 : Prop := WittSubspaceNs188 → CoreArithmeticNs2636 → ∀ G G', Lift G G' → IsPrimeExistsPred50 G → IsPrimeLePred60 G'
def IsMatrixLinearEqPred1778 : Prop := WittSubspaceNs188 → IsLogCardExistsPred6 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsSumExistsPred128 G →
  IsPrimeExistsPred50 G → IsMatrixLinearEqZeroPred20 G → IsMatrixPrimeExistsPred4 G'
def IsMatrixLinearEqPred706 : Prop := WittSubspaceNs188 → SumStruct36 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsSumExistsPred128 G →
  IsPrimeExistsPred50 G → IsMatrixLinearEqZeroPred20 G → IsMatrixPrimeExistsPred4 G → IsPrimeSumExistsPred10 G'
def IsMatrixLinearEqPred1478 : Prop := MatrixDetStruct34 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsPrimeExistsPred50 G →
  IsMatrixLinearEqZeroPred20 G → IsSubmoduleExistsPred32 G → IsMatrixLinearExistsPred338 G → IsSumExistsPred72 G → IsPrimeLePred60 G → IsPrimeSumExistsPred10 G →
  IsMatrixLinearLtPred18 G'
def IsMatrixLinearEqPred406 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → SumStruct56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → MatrixLinearNs2156 G'
def IsMatrixLinearEqPred386 : Prop := SumStruct56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsInjExistsPred32 G'
def IsMatrixLinearEqPred1132 : Prop := IsWittSubspaceLePred140 → AbelianHeightsStruct214 → PolynomialRingsStruct144 → IsFinPlaceIdealNormIdealExistsPred2 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  SchemesCurvesNs258 G → HeightTransfer.NcardAbsStruct10 G → PolynomialRingsNs14.IsSumEqPred18 G → IsWittSubspaceExistsPred102 G → IsPrimeSuppSumNeZeroPred G'
def IsMatrixLinearEqPred1842 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsSumExistsPred128 G → IsPrimeExistsPred50 G →
  MatrixLinearNs2156 G → IsInjExistsPred32 G → HeightTransfer.WittSubspaceSizeNs G → IsLogPrimeExistsPred G'
def AbelianHeightsNs288 : Prop := IsWittSubspaceLePred140 → WittSubspaceNs188 → ∀ G G', Lift G G' → SchemesCurvesNs258 G → IsPrimeExistsPred50 G → MatrixLinearNs2156 G →
  IsPrimeSuppSumNeZeroPred G → IsLogPrimeExistsPred G → ArtinGaloisNs1686 G'

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
