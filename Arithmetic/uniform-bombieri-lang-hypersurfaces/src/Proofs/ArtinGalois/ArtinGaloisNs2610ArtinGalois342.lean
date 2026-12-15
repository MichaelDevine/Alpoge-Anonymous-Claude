import Proofs.ArtinGalois.ArtinGaloisNs2610SubmoduleMatrixStruct2
import Proofs.ConvexMeasure.ArtinGaloisNs2610CoreArithmeticNs186

noncomputable section

open Polynomial Function
open scoped Classical

namespace Arithmetic2.ArtinGaloisNs2610

open Arithmetic2.V.SchemeSetting

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def artinGaloisDef_342 (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def IsConvexMeasureLePred [NeZero n] (Z : MatrixLinearNs1942 K e n) (D : Fin e → Derivation k K K) : K :=
  matrixDetDerivDef_4 Z.f (fun i => artinGaloisDef_342 (D i) Z.f) / (Z.sumDef_10 - 1)
def TorusFourierNs6 (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure PolynomialRingsNs74 (k : Type) [Field k] [Algebra k K] (Z : MatrixLinearNs1942 K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : HasTrdeg k K e
def Over (Z : MatrixLinearNs1942 K e n) (Z' : CoreArithmeticPointsNs (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def ConvexMeasureNs240 (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def ArtinGaloisNs2148 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → HasTrdeg k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def ArtinGaloisCoreNs : Prop := ArtinGaloisNs2148 fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), ConvexMeasureNs240 k O z i₀
def WittSubspacePointsNs4 : Prop := ArtinGaloisNs2148 fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  ConvexMeasureNs240 k O z i₀ → ∃ D : Fin e → Derivation k K K, TorusFourierNs6 z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := ArtinGaloisNs2148 fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), ArtinGaloisNs2378 v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ TorusFourierNs6 z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def IsMatrixDetSumExistsPred : Prop := ArtinGaloisNs2148 fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, TorusFourierNs6 z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, IsDivisorial k e O → ∃ z D, (∀ i, z i ∈ O) ∧ TorusFourierNs6 z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → IsGeneralType k K e

def ArtinGaloisStruct320 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], MatrixLinearNs1942 K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : MatrixLinearNs1942 K e n),
    PolynomialRingsNs74 k Z → P k K e n Z

def ConvexMeasureNs30 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → SubmoduleMatrixStruct2 k (e + 1) n f → ∃ Z : MatrixLinearNs1942 K e n, PolynomialRingsNs74 k Z
def IsArtinGaloisNeZeroPred18 : Prop := ArtinGaloisStruct320 fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), TorusFourierNs6 z D →
  matrixDetDerivDef_4 Z.f (fun i => artinGaloisDef_342 (D i) Z.f) ≠ 0
def IsArtinGaloisNePred8 : Prop := ArtinGaloisStruct320 fun _ _ _ _ _ _ _ _ Z => Z.sumDef_10 ≠ 1
def ArtinGaloisNs1996 : Prop := ArtinGaloisStruct320 fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def IsSubmoduleExpLePred : Prop := ArtinGaloisStruct320 fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → IsMatrixLinearExistsPred472 e n S →
  ∀ O : ValuationSubring K, IsDivisorial k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ TorusFourierNs6 z D ∧ IsConvexMeasureLePred Z D ^ (mvpolyPolyIdealDef e n * (mvpolyPolyIdealDef e n + 1)) * Z.val_exists_lem S ^ (mvpolyPolyIdealDef e n + 1) ∈ O ∧
    ∀ a, IsConvexMeasureLePred Z D ^ (mvpolyPolyIdealDef e n * (mvpolyPolyIdealDef e n + 1)) * Z.val_exists_lem S ^ (mvpolyPolyIdealDef e n + 1) * Z.x a ∈ O

def PolynomialRingsNs18 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def IsMvpolyPolyCoeffExistsPred46 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def IsMvpolyPolyCoeffExistsPred20 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure WittSubspaceNs1034 : Prop where
  measurable_det_deriv_subset_lem : ConvexMeasureNs706
  val_fld_6144 : ConvexMeasureNs706 → IsConvexMeasureEqPred186
  core_arithmetic_eq_lem_5498 : IsConvexMeasureEqPred186 → ArtinGaloisNs68
  matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106
  steps : PolynomialRingsNs106 → CoreArithmeticNs908
  val_fld_6560 : PolynomialRingsNs106 → WittSubspaceAtPrimeNs → IsValAbsExistsPred8
  classes : PolynomialRingsNs106 → WittSubspaceAtPrimeNs
  dual : Dual
  val_exists_of_prime_spectrum_lem_2 : Dual → IsSumZmodExistsPred
  edge : WittSubspaceNs68
  trace : MatrixLinearNs86
  lift : PolynomialRingsNs106 → Lift
  back : PolynomialRingsNs106 → WittSubspaceNs68 → MatrixLinearNs86 → Lift → FinPlaceStruct16
  val_fld_374 : ArtinGaloisNs68 → PolynomialRingsNs106 → WittSubspaceAtPrimeNs → Dual → WittSubspaceNs68 → MatrixLinearNs86 → Lift → IsConvexMeasureEqPred178
  below : PolynomialRingsNs106 → WittSubspaceAtPrimeNs → Dual → WittSubspaceNs68 → MatrixLinearNs86 → Lift → Below
  isometric : IsValAbsExistsPred8 → IsSumZmodExistsPred → WittSubspaceNs68 → FinPlaceStruct16 → IsConvexMeasureEqPred178 → Below → IsSumEqZeroPred
  minor : MatrixDetStruct
  covolume : Dual → MatrixLinearNs86 → IsSumEqZeroPred → MatrixDetStruct → IsMatrixDetDegLePred
  val_fld_4292 : IsMatrixDetDegLePred → IsCoeffZmodLePred
  smooth : ArtinGaloisNs68 → MatrixDetStruct → Smooth2
  count : Count2
  log_le_lem_564 : PolynomialRingsNs106 → Count2 → IsConvexMeasureLePred16
  cases : PolynomialRingsNs106 → CoreArithmeticNs908 → WittSubspaceAtPrimeNs → IsConvexMeasureLePred16 → IsConvexMeasureExistsPred
  theta : PolynomialRingsNs106 → CoreArithmeticNs908 → IsConvexMeasureLePred16 → IsConvexMeasureExistsPred → ConvexMeasureNs86
  extra : PolynomialRingsNs106 → CoreArithmeticNs908 → IsConvexMeasureLePred16 → Variants
  regular : PolynomialRingsNs106 → CoreArithmeticNs908 → IsConvexMeasureLePred16 → IsConvexMeasureExistsPred → ConvexMeasureNs86 → Variants → Regular2
  val_fld_5720 : IsConvexMeasureExistsPred144
  discrete : ArtinGaloisCoreNs
  polynomial_rings_prop_lem_2038 : WittSubspacePointsNs4
  frame : ArtinGaloisCoreNs → WittSubspacePointsNs4 → Frame
  convex_measure_prop_lem_264 : IsMatrixDetSumExistsPred
  prime_val_lt_lem_2 : ConvexMeasureNs30
  val_fld_6610 : IsArtinGaloisNeZeroPred18
  val_fld_5724 : Smooth2 → IsArtinGaloisNeZeroPred18 → IsArtinGaloisNePred8
  generic : ArtinGaloisNs1996
  val_fld_272 : PolynomialRingsNs106 → IsCoeffZmodLePred → Smooth2 → Regular2 → Frame → IsArtinGaloisNeZeroPred18 → IsArtinGaloisNePred8 → ArtinGaloisNs1996 → IsSubmoduleExpLePred
  core_arithmetic_eq_of_mono_lem_4 : IsConvexMeasureExistsPred144 → IsMatrixDetSumExistsPred → ConvexMeasureNs30 → IsArtinGaloisNeZeroPred18 → IsArtinGaloisNePred8 → ArtinGaloisNs1996 → IsSubmoduleExpLePred → GeneralType
  dimension : PolynomialRingsNs18
  val_fld_5070 : BombieriLang → GeneralType → PolynomialRingsNs18 → IsMvpolyPolyCoeffExistsPred46
  val_fld_2574 : IsMvpolyPolyCoeffExistsPred46 → IsMvpolyPolyCoeffExistsPred20
  val_fld_204 : AbcStatement.IsMvpolyPolyNeZeroPred2 → IsMvpolyPolyCoeffExistsPred20 → MvpolyPolyStruct348
  nat_deg_ne_zero_of_coeff_lem : WittSubspaceNs60
  card_exists_fld : Exists
  dense : ConvexMeasureNs58

theorem WittSubspaceNs1034.core_arithmetic_eq_lem_9130 (h : WittSubspaceNs1034) : GeneralType ∧ WittSubspaceNs60 ∧ Exists := by
  have hr := h.core_arithmetic_eq_lem_5498 (h.val_fld_6144 h.measurable_det_deriv_subset_lem)
  have hg := h.matrix_linear_dvd_of_ideal_prime_lem
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.val_fld_6560 hg hc) (h.val_exists_of_prime_spectrum_lem_2 h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.val_fld_374 hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.val_fld_4292 (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.log_le_lem_564 hg h.count
  have hca := h.cases hg hs hc hra
  have core_arithmetic_eq_of_has_deriv_lem_2 := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have coeff_ne_zero_of_val_lem := h.val_fld_5724 hm h.val_fld_6610
  exact ⟨h.core_arithmetic_eq_of_mono_lem_4 h.val_fld_5720 h.convex_measure_prop_lem_264 h.prime_val_lt_lem_2 h.val_fld_6610 coeff_ne_zero_of_val_lem h.generic
    (h.val_fld_272 hg ht hm core_arithmetic_eq_of_has_deriv_lem_2 (h.frame h.discrete h.polynomial_rings_prop_lem_2038) h.val_fld_6610 coeff_ne_zero_of_val_lem h.generic), h.nat_deg_ne_zero_of_coeff_lem, h.card_exists_fld⟩

theorem WittSubspaceNs1034.artin_galois_prop_lem_664 (h : WittSubspaceNs1034) (hB : BombieriLang) (hM : AbcStatement.IsMvpolyPolyNeZeroPred2) :
    MvpolyPolyStruct348 ∧ ConvexMeasureNs58 :=
  ⟨h.val_fld_204 hM (h.val_fld_2574 (h.val_fld_5070 hB h.core_arithmetic_eq_lem_9130.1 h.dimension)), h.dense⟩

end Arithmetic2.ArtinGaloisNs2610
