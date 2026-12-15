module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
open NumberField Filter CoreArithmeticNs144 WittSubspaceNs58

def IsPolynomialRingsEventuallyPred4 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 i w (f k)) ∧ abelianHeightsDef_608 v f ≠ 0 ∧
        X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w = padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 i w (f k)) →
        padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 v f))) ≤ X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w) ∧
    (Function.support fun w => Real.log (X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w)| ≤ C * 𝒮.J i

def IsLogSuppAbsNeZeroPred : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (padicNormAbsPrimeDef w x)).Finite ∧
  ∑ᶠ w, Real.log (padicNormAbsPrimeDef w x) = 0 ∧ ∑ᶠ w, |Real.log (padicNormAbsPrimeDef w x)| ≤ 2 * AbcStatement.ht x

def MatrixLinearNs2156 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮),
  (∀ ξ : Fin X.s → X.K, abelianHeightsDef_608 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, IsArtinGaloisPropPred130 X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, MatrixLinearNs2526.TorusFourierNs6 X.κ D t

def IsInjExistsPred32 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → MatrixLinearNs2526.TorusFourierNs6 X.κ D t →
  X.MatrixLinearNs220 v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    IsArtinGaloisPropPred130 X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ artinGaloisDef_1028 X.κ t) →
      (abelianHeightsDef_608 D τ * abelianHeightsDef_608 v (ξ ∘ B')) ^ 2 = (Δ * abelianHeightsDef_608 X.D ξ * abelianHeightsDef_608 (E ∘ B) τ) ^ 2

open Classical in
def IsPrimeSuppSumNeZeroPred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → MatrixLinearNs2526.TorusFourierNs6 X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ artinGaloisDef_1028 X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ abelianHeightsDef_608 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def IsLogPrimeExistsPred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.CombinatoricsGraphNs372 Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → MatrixLinearNs2526.TorusFourierNs6 X.κ D t → X.MatrixLinearNs220 v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ artinGaloisDef_1028 X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, abelianHeightsDef_608 D τ ≠ 0 ∧
      Real.log (X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 X.D) i w) + Real.log (padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.IsMatrixDetPrimeMemPred Φ (X.primeDef_174 v) i w) + (Real.log (padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 D τ)))) -
          w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def IsPolynomialRingsEqPred320 : Prop := SchemesCurvesNs258 → SumStruct56 → IsLogSuppAbsNeZeroPred → IsPolynomialRingsEventuallyPred4
def IsMatrixLinearEqPred406 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2156
def IsMatrixLinearEqPred386 : Prop := SumStruct56 → IsInjExistsPred32
def IsMatrixLinearEqPred1132 : Prop := AbelianHeightsStruct214 → PolynomialRingsStruct144 → IsLogPrimeSumEventuallyPred → IsPrimeSuppSumNeZeroPred
def IsMatrixLinearEqPred1842 : Prop :=
  SchemesCurvesNs258 → IsPolynomialRingsEventuallyPred16 → IsPolynomialRingsEventuallyPred4 → MatrixLinearNs2156 → IsInjExistsPred32 → ArtinGaloisStruct666 → IsLogPrimeExistsPred
def CoreArithmeticNs2392 : Prop := SchemesCurvesNs258 → IsPolynomialRingsEventuallyPred4 → IsLogSuppAbsNeZeroPred → MatrixLinearNs2156 → IsPrimeSuppSumNeZeroPred → IsLogPrimeExistsPred → ArtinGaloisNs1686

theorem polynomial_rings_prop_lem_92 (dual : MatrixLinearNs2526.PolynomialRingsStruct130) (submodule_exists_of_sum_prod_lem : AbelianHeightsStruct214) (values : SchemesCurvesNs258) (points : IsPolynomialRingsEventuallyPred16)
    (expansion : SumStruct56) (val_fld_1434 : PolynomialRingsStruct144) (contDef_14 : ArtinGaloisStruct666) (gate : IsLogPrimeSumEventuallyPred)
    (product : IsLogSuppAbsNeZeroPred) (volume : IsPolynomialRingsEqPred320) (core_arithmetic_eq_lem_14346 : IsMatrixLinearEqPred406) (split : IsMatrixLinearEqPred386)
    (sub : IsMatrixLinearEqPred1132) (loc : IsMatrixLinearEqPred1842) (sum : CoreArithmeticNs2392) : ArtinGaloisNs1686 :=
  sum values (volume values expansion product) product (core_arithmetic_eq_lem_14346 dual) (sub submodule_exists_of_sum_prod_lem val_fld_1434 gate)
    (loc values points (volume values expansion product) (core_arithmetic_eq_lem_14346 dual) (split expansion) contDef_14)

end Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686
