import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLogPart2
import Proofs.CoreArithmetic.Bounded2FinrankLog6Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

def ConvexMeasureNs1442 (A : ConvexMeasureReductionNs) : Prop := MatrixStruct70 A.B ∧ MatrixLogPrimeStruct A.dg

def logPrimeDef_4 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.primePrimeDef_26 q S n

def finrankLogDef_12 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * idealFinrankLogDef F + 2 * (coreArithmeticDef_2634 m + m * (1 + Real.log (Module.finrank ℚ F)))

def IsWittSubspaceExistsPred232 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def IsWittSubspaceExistsPred234 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def MatrixCoprimeStruct : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ ConvexMeasureNs2026.matrixDef_770 (s, Q) e =
      ConvexMeasureNs2026.matrixDef_770 ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * ConvexMeasureNs2026.matrixDef_328 Q (-s) e = ConvexMeasureNs2026.matrixDef_328 (1 : R) 0 e * t e

def CoreArithmeticNs2130 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * ConvexMeasureNs2026.matrixDef_328 Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def ConvexMeasureNs1316 : Prop := ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 → A.ConvexMeasureReductionNs2 y →
  ConvexMeasureNs2026.ConvexMeasureNs836 y R → A.logPrimeDef_12 q n y = -∑ j ∈ Finset.range (2 * R),
      logPrimeDef_4 A q n (y.step ((R : ℝ) - j))

def CoreArithmeticGraphNs : Prop := ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (q : Nat.Primes) (n : A.X q),
    (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 →
  ∑ v, -A.logPrimeDef_12 q n (E.z v) - 720 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤
      logPrimeDef_4 A q n (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248))

def IsLogPrimeCoprimeLePred2 : Prop := ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (s : A.CoreArithmeticNs16) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), ConvexMeasureNs1442 A →
  A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
  logPrimeDef_4 A q n (S.map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    logPrimeDef_4 A q n S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log Q + finrankLogDef_12 A.F (2 * e + 1) e

def IsPrimeCoprimeLePred2 : Prop := ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (s : A.CoreArithmeticNs16) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), ConvexMeasureNs1442 A → A.B.IsStable q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toConvexMeasureNs210.ConvexMeasureNs104 S → q ∉ 𝔓 → let t := ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)
  logPrimeDef_4 A q n S - logPrimeDef_4 A q n (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : A.M.Sub Unit)) -
      logPrimeDef_4 A q n (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.primeMatrixPrimeDef ℓ t S).toReal ≤
    j * Real.log Q * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : A.M.Sub Unit) + finrankLogDef_12 A.F (j + 2) 1

def matrixPrimeDef_2 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.IsPolynomialRingsExistsPred102 ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o

def IsPadicValPrimeMonoNeZeroPred : Prop := ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (Z i)) 0) ≤
        (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (matrixPrimeDef_2 A ℓ a Z r)

def IsMatrixPrimeSumLePred : Prop := ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.CoreArithmeticNs16)
    (Y : Fin k → (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit)
  (X : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => IsWittSubspaceExistsPred232 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (Y v) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) X

def IsPrimeLePred6 : Prop := ∀ (A : ConvexMeasureReductionNs) {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (ℓ : Nat.Primes)
    (s a : A.CoreArithmeticNs16) (Q e : ℕ) (v : Fin k),
  IsWittSubspaceExistsPred234 ℓ a (s - N v * Q) → A.B.op ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) e) (A.B.IsPolynomialRingsExistsPred102 ℓ (C.E.polynomialRingsDef_1168 e)) ≤
    matrixPrimeDef_2 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def IdealLogPrimeStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ IsWittSubspaceExistsPred234 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => IsWittSubspaceExistsPred232 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      logNorm (u v) - k * X ≤ x ∧ x ≤ logNorm (u v)

def ConvexMeasureNs868 : Prop := ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R' R : ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 y R' →
    ConvexMeasureNs2026.ConvexMeasureNs836 z R →
  (R' + y.integrable_integral_eq_of_tendsto_lem) * (R - z.integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (ConvexMeasureNs826.matrixLinearDef_900 (y.step ((R' : ℝ) - j)) - ConvexMeasureNs826.matrixLinearDef_900 (z.step ((R : ℝ) - i))) 0

def CoreArithmeticNs2498 : Prop := ∀ (A : ConvexMeasureReductionNs) {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.ConvexMeasureReductionNs2 (coreArithmeticDef_210 C s Q) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (coreArithmeticDef_210 C s Q) (k * R) ∧ (coreArithmeticDef_210 C s Q).integrable_integral_eq_of_tendsto_lem = ∑ v, (z v).integrable_integral_eq_of_tendsto_lem ∧
  (∀ j : ℕ, C.E.polynomialRingsDef_1168 (j + 1) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.polynomialRingsDef_1168 j).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_328 (Q : A.CoreArithmeticNs16) (-s) j)) ∧
    (C.E.polynomialRingsDef_1168 (j + 1)).map (matrixLinearDef_18 (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1))) =
        (coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (ConvexMeasureNs826.matrixLinearDef_900 (C.E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900
      ((coreArithmeticDef_210 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s Q) ^ 2 - (k * R : ℝ) ^ 2

def IsLogPrimeCoprimeExistsPred : Prop := ∀ (A : ConvexMeasureReductionNs) {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16) (Q : ℕ),
    ConvexMeasureNs1442 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, logNorm (s - (N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        logNorm (s - (N v : A.CoreArithmeticNs16) * (Q : A.CoreArithmeticNs16))) ∧
    ∑ v, x v * ((k * R + (coreArithmeticDef_210 C s Q).integrable_integral_eq_of_tendsto_lem) * (R - (z v).integrable_integral_eq_of_tendsto_lem) - norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s Q).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem
        (z v).matrix_linear_eq_lem_3254) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.primeMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 (s, (Q : A.CoreArithmeticNs16)) (j + 1)) (C.E.polynomialRingsDef_1168 (j + 1))).toReal

def WittSubspaceNs460 : Prop := ∀ (A : ConvexMeasureReductionNs) {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z),
    ∃ (f : A.CoreArithmeticInjNs2 → ℝ) (g : Nat.Primes → ℝ),
  A.Below f g ∧ IsPadicValLogPrimeLePred g (2 * (k * R) * (∑ v, A.D (z v) + logDef_84 2000 k R H)) ∧
  ∀ (P : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16) (Q : ℕ) (σ : WittSubspaceNs46 P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : WittSubspaceNs46 P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : WittSubspaceNs46 P.1))) → dist (A.primeDef_126 P (coreArithmeticDef_210 C s Q))
      (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v)) (coeffDef_52 σ)) ^ 2 ≤
               4 * (k * R) * f P

def WittSubspaceNs206 : Prop := MatrixCoprimeStruct → CoreArithmeticNs2130 → IsLogPrimeCoprimeLePred2
def CoreArithmeticNs3246 : Prop := MatrixCoprimeStruct → IsPrimeCoprimeLePred2
def WittSubspaceNs994 : Prop := IsPadicValPrimeMonoNeZeroPred → IsMatrixPrimeSumLePred → IsPrimeLePred6 → IdealLogPrimeStruct →
    ConvexMeasureNs868 → CoreArithmeticNs2498 →
  IsLogPrimeCoprimeExistsPred
def WittSubspaceNs506 : Prop := ConvexMeasureNs1316 → CoreArithmeticGraphNs → IsLogPrimeCoprimeLePred2 → IsPrimeCoprimeLePred2 →
    CoreArithmeticNs2498 →
  IsLogPrimeCoprimeExistsPred → WittSubspaceNs460 → ∀ A : ConvexMeasureReductionNs, ConvexMeasureNs1442 A → PrimeCoprimeStruct A 2000

theorem witt_subspace_eq_lem_2810 (h : IsMatrixLinearExistsPred522) (witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ A : ConvexMeasureReductionNs, ConvexMeasureNs1442 A → PrimeCoprimeStruct A 2000) :
    IsCoreArithmeticExistsPred510 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, witt_subspace_eq_of_mvpoly_poly_lem_350 _ ⟨h₁, h₂⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
