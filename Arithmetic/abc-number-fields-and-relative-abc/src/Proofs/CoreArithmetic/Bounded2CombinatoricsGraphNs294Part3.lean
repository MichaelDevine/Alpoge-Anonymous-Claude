import Proofs.CoreArithmetic.Bounded2CoreArithmeticStruct174Part3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n) (dep : ι → ℕ)
  (τ : ι → ℝ≥0)
structure CombinatoricsGraphNs294 : Prop where
  combinatorics_graph_mem_of_ideal_lem_6 : ∀ l, 1 ≤ core_arithmetic_le_lem_14 K τ l ∧ core_arithmetic_le_lem_14 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ core_arithmetic_le_lem_14 K τ l ∧
      core_arithmetic_le_lem_14 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  core_arithmetic_eq_lem_23774 : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → IsConvexMeasureEqZeroPred14 K dep β i = IsConvexMeasureEqZeroPred14 K dep β' i' →
      β = β' ∧ i = i'
  prop_fld_1906 : ∀ β β' i, IsConvexMeasureEqZeroPred14 K dep β i ≠ .inr (β', true)
  prop_fld_210 : ∀ x : CoreArithmeticStruct12 K dep, IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  prop_fld_2016 : ∀ β i, i ≤ K.Q ^ 13 + 1 → matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β i) = K.val_fld_610 + i * K.L
  prop_fld_1684 : ∀ β i j, i ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep β i, j) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i j
  prop_fld_16 : ∀ β j, absDef_20 K dep τ (ArtinGaloisStruct12 K dep τ (β, false), j) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j
  abs_lt_lem_508 : ∀ (β : WittSubspaceNs122 dep) i, IsConvexMeasureLePred8 (IsWittSubspaceLePred124 (n := n) (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1)) (IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i)
  kind : (∀ β i, WittSubspaceNs18.int (IsConvexMeasureEqZeroPred14 K dep β i) = false) ∧ ∀ α, WittSubspaceNs18.int (ArtinGaloisStruct12 K dep τ α) = WittSubspaceNs18.int α
  inj_eq_lem_582 : Function.Injective (ArtinGaloisStruct12 K dep τ)
  prop_fld_1930 : ∀ ω, (∀ α j, absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ α, j) = mvpolyPolyDef_720 K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (ArtinGaloisStruct12 K dep τ) → absSumDef_18 K dep τ ω x = 0
  card : Fintype.card (MatrixLinearNs1568 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (CoreArithmeticStruct12 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 15
  size : ∀ x, K.PolynomialRingsNs10 (WittSubspaceNs18.int x) (matrix_linear_le_lem_4 K dep x) ∧ K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep x
  sum : ∑ x, (IsAbsLePred194 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (absAbsDef_14 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (mvpolyPolyDef_720 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure CoreArithmeticStruct216 : Prop where
  prop_fld_1738 : ∀ z v, coreArithmeticDef_1942 K dep τ z v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
      coreArithmeticDef_356 K dep z (v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id)
  prop_fld_1944 : ∀ y v x c, coreArithmeticDef_2810 K dep y v (.inl x, c) = v (.inl x, c)
  prop_fld_1424 : ∀ u y v, artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) (coreArithmeticDef_2810 K dep y v) ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id =
    coreArithmeticDef_356 K dep (fun l I => y l I * u ^ core_arithmetic_le_lem_14 K τ l)
            (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u) v ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id)
  prop_fld_1210 : ∀ u β, ∃ f : (CoreArithmeticStruct12 K dep → ℤ) → ℤ, ∀ v, absSumDef_8 K dep τ u v (ArtinGaloisStruct12 K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (.inr (β, false))
structure CoreArithmeticStruct482 : Prop where
  coreArithmeticDef_324 : tac_step_4 K.S (absDef_20 K dep τ) (absAbsDef_14 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * tac_step_4 K.S (absDef_20 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  prop_fld_182 : ∀ ω, tac_step_4 K.S (mvpolyPolyDef_720 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  prop_fld_766 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    tac_step_4 K.S (mvpolyPolyDef_720 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
        7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  prop_fld_1080 : ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    tac_step_4 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x,
        (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def IsCoreArithmeticEqPred2832 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → CombinatoricsGraphNs294 K dep τ
def CoreArithmeticNs600 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → CoreArithmeticStruct216 K dep τ
def IsCoreArithmeticEqPred3006 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → CoreArithmeticStruct482 K dep τ
def IsCoreArithmeticExistsPred104 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : MatrixLinearNs1568 K dep × Fin n → ℝ≥0,
    (∀ α j, a (ArtinGaloisStruct12 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
        (∀ x, x.1 ∉ Set.range (ArtinGaloisStruct12 K dep τ) → a x = 0) ∧
    tac_step_4 K.S a 0 ≤ N * (K.Q * K.lam) ∧ N *
        (K.affineHeight (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) (G.wt dep s t) - 2 * K.coreArithmeticDef_1504 10 * K.lam * K.J) ≤
      ℓ * polynomialRingsDef_1168 K.S (fun x => (a x : ℝ)) fun x => (absDef_20 K dep τ x : ℝ)
def IsCoreArithmeticEqPred2534 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → WittSubspaceNs8 K dep τ → Nonempty (CoreArithmeticLawsNs K dep τ)
def IsPrimeLePred98 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) (q : Nat.Primes) (M : A.CoreArithmeticNs16) : Prop :=
  ∀ (u : A.CoreArithmeticNs16) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - K.S.artinGaloisDef_1300) ≤
      padicValFinrankLogDef q (u ^ G)
def CombinatoricsGraphNs148 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (abs_ne_zero_lem_284 : List (ι → ℝ≥0)) (M : A.CoreArithmeticNs16), abs_ne_zero_lem_284.length ≤
      K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m ∧ IsPrimeLePred98 K q M ∧ ∀ ω ∈ abs_ne_zero_lem_284,
      R.CoreArithmeticNs130 q ω
def CoreArithmeticNs376 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (q : Nat.Primes) (Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52) (pt : A.X q) (u : ℤ)
      (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) →
    CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep β i) u)) p δ) →
  CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def CoreArithmeticNs3910 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m → R.IsPrimePrimeEqPred q m ∧
  (∀ g : SchemesCurvesNs400, MatrixLinearNs2764 (convexMeasureDef_90 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ≤ m * (3 * K.coreArithmeticDef_1504 60)) ∧
  IsLogLePred8 K q (R.IsConvexMeasureExistsPred2 q m)
def ConvexMeasureNs1380 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) (g : SchemesCurvesNs400),
  MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
          K.S.WittSubspaceNs64 R.I R.F g (10 * K.π) 1
def CoreArithmeticNs2754 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b T (R.IsConvexMeasureExistsPred2 q m) ≤
      K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def CoreArithmeticNs3960 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
  K.S.WittSubspaceWeightsNs R.I (fun y => -A.logPrimeDef_12 q (R.IsConvexMeasureExistsPred2 q m) y) (fun l : Fin K.j₀ => R.h l) (K.coreArithmeticDef_1504 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.coreArithmeticDef_1504 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def CoreArithmeticNs2804 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      IsCoreArithmeticLePred394 K q (R.IsConvexMeasureExistsPred2 q m) R.F
def IsPrimeEqPred66 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      IsLogLePred16 K q (R.IsConvexMeasureExistsPred2 q m) R.F (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)
def IsPrimeEqPred110 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      IsLogExistsPred28 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) (R.IsConvexMeasureExistsPred2 q m) R.F
def IsPrimeEqZeroPred4 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m → ∀ ω : ι → ℝ≥0,
      (∀ l, ω l = τ l ∨ ω l = 0) → R.CoreArithmeticNs130 q ω →
  IsLogLePred22 K q (R.IsConvexMeasureExistsPred2 q m) R.F ω (R.primePrimeDef_28 q m ω)
def IsLogPrimeEqZeroPred6 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : SchemesCurvesNs400), (∀ l, ω l ≠ τ l → z l = 0) →
  MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π →
          Real.log (q : ℕ) * dist (g • R.primePrimeDef_28 q m ω) (R.primePrimeDef_28 q m ω) ≤ K.coreArithmeticDef_1504 10 * K.J
def IsLogPrimeExistsPred4 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ), CoreArithmeticNs3170 R q m →
      (∀ l, τ l * K.J ≤ (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → SchemesCurvesNs400, mv 0 = 1 ∧
  ∀ z, IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z →
    MatrixLinearNs2764 (convexMeasureDef_90 (mv z) R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π ∧
            MatrixLinearNs2764 (convexMeasureDef_90 (mv z) R.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) R.F) K.π
def IsExpAbsExistsPred8 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → WittSubspaceNs8 K dep τ → ∀ (abs_ne_zero_lem_284 : List (ι → ℝ≥0)) (M : A.CoreArithmeticNs16), abs_ne_zero_lem_284.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J →
  ∃ a : CoreArithmeticLawsNs2 K dep τ, IsPrimeLePred98 K a.q M ∧ ∀ ω ∈ abs_ne_zero_lem_284, (∀ l, ω l = τ l ∨ ω l = 0) → a.IsLogExistsPred52 ω

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
