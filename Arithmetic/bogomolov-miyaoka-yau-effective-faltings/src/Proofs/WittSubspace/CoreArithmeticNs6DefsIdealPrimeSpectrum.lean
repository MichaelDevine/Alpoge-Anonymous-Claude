import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32
import Proofs.WittSubspace.FlatExt
import Proofs.CoreArithmetic.FlatAllFieldsAt

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def idealPrimeSpectrumDef (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure CoreArithmeticValuesNs (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ idealDef_192 F ∧ b ∈ idealDef_192 F
  le : logHeightFinrankDef_2 a ≤ θ ∧ logHeightFinrankDef_2 b ≤ θ ∧ logHeightFinrankDef_2 (a + b) ≤ θ ∧ idealFinrankLogDef_2 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def matrixDef_458 {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : CoreArithmeticNs2806 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure ArtinGaloisNs2626 {r : ℕ} (f : WittSubspaceNs76 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, SumStruct134 2 (t i) ∧ logHeightFinrankDef_2 (t i) ≤ f.mvpolyPolyIdealDef i * θ
  rel : aeval (matrixDef_458 a b t) f.mvpolyPolyAbsDef_2 = 0
  form : ∀ s, aeval (matrixDef_458 a b t) (f.sum_eq_lem_32 s) ≠ 0 ∧ logHeightFinrankDef_2 (aeval (matrixDef_458 a b t) (f.sum_eq_lem_32 s)) ≤ f.polynomialRingsDef_520 s * θ
def infPlacePrimeSpectrumDef {r : ℕ} (f : WittSubspaceNs76 r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  nat_deg_exists_lem v (aeval (matrixDef_458 a b t) (f.sum_eq_lem_32 s))
def logInfPlaceDef {r : ℕ} (f : WittSubspaceNs76 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.polynomialRingsDef_520 s * θ - Real.log (v ((aeval (matrixDef_458 a b t) (f.sum_eq_lem_32 s) : 𝓞 F) : F))
end Defs
def MatrixLinearNs364 {r : ℕ} (f : WittSubspaceNs76 r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def IsLogPrimeEqPred {r : ℕ} (f : WittSubspaceNs76 r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def WittSubspaceNs28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, CoreArithmeticValuesNs x (AbcStatement.ht x + idealFinrankLogDef_2 2 F) a b
def CoreArithmeticNs3694 : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : WittSubspaceNs76 r) (y : ℕ), f.matrixDef_10 = j ∧ MatrixLinearNs364 f m δ y ∧
  r * IsLogPrimeEqPred f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def WittSubspaceNs124 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * mass_2 v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * finrankExpDef_4 F * Real.exp ν
def PrimeSpectrumStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : WittSubspaceNs76 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), CoreArithmeticValuesNs x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10) = nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + m v ∧
    MatrixLinearNs364 f (m v) (idealPrimeSpectrumDef v) (y v)) → ∃ t, ArtinGaloisNs2626 f θ a b t ∧ ∀ v ∈ S,
    f.WittSubspaceStruct284 (infPlacePrimeSpectrumDef f a b t v) (infPlacePrimeSpectrumDef f a b t v 0 + infPlacePrimeSpectrumDef f a b t v 1 - IsLogPrimeEqPred f (m v) (idealPrimeSpectrumDef v) (y v)) ∧
    ∑ s, infPlacePrimeSpectrumDef f a b t v s ≤ 6 * nat_deg_exists_lem v (a * b * (a + b)) + 3 * IsLogPrimeEqPred f (m v) (idealPrimeSpectrumDef v) (y v)
def WittSubspaceNs308 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → CoreArithmeticValuesNs x θ a b → ∃ t, ArtinGaloisNs2626 (.inr j : WittSubspaceNs76 r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := logInfPlaceDef (.inr j : WittSubspaceNs76 r) θ a b t v
    WittSubspaceNs76.WittSubspaceStruct284 (.inr j : WittSubspaceNs76 r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def WittSubspaceNs128 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), CoreArithmeticValuesNs x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, nat_deg_exists_lem v (![a, b, a + b] i) ≤ nat_deg_exists_lem v (![a, b, a + b] (j v))) ∧
    nat_deg_exists_lem v (![a, b, a + b] (j v)) = nat_deg_exists_lem v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - AbcStatement.ht x - 4) ≤ ∑ v ∈ S, nat_deg_exists_lem v (![b, a, a] (j v)) * mass_2 v ∧
  finrank ℚ F * (3 * AbcStatement.ht x - 8) ≤ ∑ v ∈ S, m v * mass_2 v + P ∧
  ∑ v ∈ S, nat_deg_exists_lem v (a * b * (a + b)) * mass_2 v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * mass_2 v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧
  ∑ v ∈ S, idealPrimeSpectrumDef v * mass_2 v ≤ finrank ℚ F * discrFinrankLogDef_4 F

def power_2 (r : ℕ) : ℕ := 10 ^ 5 * r
def wittSubspaceDef_764 (r : ℕ) : ℕ := (power_2 r * wittSubspaceDef_864 r + 1) ^ 6
def IsTensorLiouvilleExistsPred : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  CoreArithmeticValuesNs x θ a b → θ ≤ 500 * AbcStatement.ht x → 40 * r ^ 2 ≤ AbcStatement.ht x →
  AbcStatement.logarithmicRadical x + (1 + 2 / r) * discrFinrankLogDef_4 F ≤ (1 / 2 - 4 / r) * AbcStatement.ht x →
  ∃ c : CombinatoricsGraphNs30 F 2 (wittSubspaceDef_764 r) (CoreArithmeticNs2806 r) (WittSubspaceNs76 r) (WittSubspaceNs76 r) (Fin 6 → Fin (power_2 r * wittSubspaceDef_864 r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], wittSubspaceDef_764 r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (P : ConvexMeasureNs280 p 2 (CoreArithmeticNs2806 r)), (∀ v, IsCoreArithmeticExistsPred338 (B v) (A v)) →
      (∀ f : WittSubspaceNs76 r, mvpoly_poly_finrank_eq_zero_lem (B f.matrixDef_10) (A f.matrixDef_10) (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) = P) → c.IsArtinGaloisMemPred54 p (P ^ power_2 r)
def IsConvexMeasureLePred64 (t : ℕ) : ℕ := 30 * (t + 1)
def wittSubspaceDef_248 (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (wittSubspaceDef_764 (IsConvexMeasureLePred64 t)) (wittSubspaceDef_764 (IsConvexMeasureLePred64 t)) + 40 * IsConvexMeasureLePred64 t ^ 2

def IsCoreArithmeticEqPred2348 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceNs28
def IsWittSubspaceEqPred338 : Prop := InfPlaceIdealNormIdealStruct10 → WittSubspaceNs124
def WittSubspaceNs1198 : Prop := AbelianHeightsStruct108 → SchemesCurvesNs710 → AbelianHeightsNs228 → WittSubspaceNs124 → PrimeSpectrumStruct14
def IsWittSubspaceEqPred1126 : Prop := AbelianHeightsStruct108 → SchemesCurvesNs710 → AbelianHeightsNs228 → InfPlaceIdealNormIdealStruct18 → WittSubspaceNs308
def WittSubspaceNs382 : Prop := SchemesCurvesNs710 → AbelianHeightsNs228 → CoreArithmeticNs3694 → PrimeSpectrumStruct14 → WittSubspaceNs308 → WittSubspaceNs128 → WittSubspaceNs872 →
  WittSubspaceNs278 → WittSubspaceNs590 → IsTensorLiouvilleExistsPred
def PolynomialRingsNs306 : Prop := ArtinGaloisNs432 → WittSubspaceNs28 → IsTensorLiouvilleExistsPred → ArtinGaloisNs2698 → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → FinrankLogPrimeStruct E 2 a (C a)) → SlopeTwoWith (wittSubspaceDef_248 C) E

end Arithmetic2.Flat.CoreArithmeticNs6
