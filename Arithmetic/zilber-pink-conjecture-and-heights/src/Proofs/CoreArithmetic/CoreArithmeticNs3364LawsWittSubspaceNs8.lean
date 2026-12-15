import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticNs104
import Proofs.ConvexMeasure.HeightsConvexMeasureLePart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure WittSubspaceNs8 (K : CoreArithmeticNs104 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  prop_fld_1332 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q

def IsWittSubspaceLePred124 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_step_hyp_6914
variable (K : CoreArithmeticNs104 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev CoreArithmeticStruct12 : Type := WittSubspaceNs122 dep × Fin (K.Q ^ 13 + 1)
abbrev MatrixLinearNs1568 : Type := CoreArithmeticStruct12 K dep ⊕ MatrixLinearNs1586 dep
def core_arithmetic_le_lem_14 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def IsConvexMeasureEqZeroPred14 (β : WittSubspaceNs122 dep) : ℕ → MatrixLinearNs1568 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def matrix_linear_le_lem_4 : MatrixLinearNs1568 K dep → ℝ
  | .inl x => K.val_fld_610 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.val_fld_610
  | .inr (_, true) => K.val_fld_6270
def IsAbsLePred194 (x : CoreArithmeticStruct12 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1.1) then IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def absDef_20 : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred194 K dep τ (x, j)
  | (.inr _, _) => 0
def absAbsDef_14 : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred194 K dep τ (x, j)
  | (.inr (β, false), j) => IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) 0 j
  | (.inr (_, true), _) => 0
def ArtinGaloisStruct12 : MatrixLinearNs1586 dep → MatrixLinearNs1568 K dep
  | (β, false) => IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  | (β, true) => .inr (β, true)
def mvpolyPolyDef_720 (ω : ι → ℝ≥0) : MatrixLinearNs1586 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) then IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j else 0
  | ((_, false), _) => 0
def absSumDef_18 (ω : ι → ℝ≥0) : MatrixLinearNs1568 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => mvpolyPolyDef_720 K dep τ ω (x, j)
def absSumDef_8 (u : ℤ) (v : MatrixLinearNs1568 K dep → ℤ) : MatrixLinearNs1568 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (IsConvexMeasureEqZeroPred14 K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def coreArithmeticDef_1942 (z : ι → ℤ) : (MatrixLinearNs1568 K dep → ℤ) → MatrixLinearNs1568 K dep → ℤ :=
  sumDef_428 (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
def coreArithmeticDef_2810 (y : ι → ℤ) : (MatrixLinearNs1568 K dep → ℤ) → MatrixLinearNs1568 K dep → ℤ :=
  sumDef_428 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true)) fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)

structure CoreArithmeticLawsNs where
  I : Finset CombinatoricsGraphNs16
  I' : Finset CombinatoricsGraphNs16
  Z : MatrixLinearNs1568 K dep → convexMeasureDef_52
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  lin_indep_submodule_disjoint_exists_lem : Disjoint I I'
  prop_fld_648 : ∀ x, DependsOn (Z (.inl x)) (I : Set CombinatoricsGraphNs16)
  prop_fld_2392 : ∀ x, DependsOn (Z (.inr x)) (I' : Set CombinatoricsGraphNs16)
  val_fld_160 : ConvexMeasureNs2086 Z (matrix_linear_le_lem_4 K dep) 0
  val_fld_3420 : ConvexMeasureNs2086 (Z ∘ ArtinGaloisStruct12 K dep τ) (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) 0
  val_fld_2600 : K.CoreArithmeticNs3162 (Z ∘ Sum.inl) (IsAbsLePred194 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1
  val_fld_4074 : K.CoreArithmeticNs3162 Z (absDef_20 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1
  detDef_6 : K.TensorLiouvilleNs118 yp ∧ K.CoreArithmeticNs3162 Z (absAbsDef_14 K dep τ) yp (K.coreArithmeticDef_1504 60) 100 1
  prop_fld : ∀ ω, K.CoreArithmeticNs3162 (Z ∘ ArtinGaloisStruct12 K dep τ) (mvpolyPolyDef_720 K dep τ ω) (Θ ω) (K.coreArithmeticDef_1504 60) 100 1
  prop_fld_1918 : ∀ ω, K.CoreArithmeticNs3162 Z (absSumDef_18 K dep τ ω) (Θ ω) (K.coreArithmeticDef_1504 60) 100 1
variable {K dep τ}
def CoreArithmeticLawsNs.F (R : CoreArithmeticLawsNs K dep τ) : MatrixLinearNs1586 dep → convexMeasureDef_52 := R.Z ∘ ArtinGaloisStruct12 K dep τ
def CoreArithmeticLawsNs.IsConvexMeasureExistsPred2 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).nu_2 ((m : ℝ≥0) • R.y₀)
def CoreArithmeticLawsNs.primePrimeDef_28 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).nu_2 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure CoreArithmeticNs3170 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.val_fld_6270
  step : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → CombinatoricsGraphNs820 (A := A) (q := q) R.Z ((A.pl q).nu_2 ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (IsConvexMeasureEqZeroPred14 K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59)
def CoreArithmeticLawsNs.CoreArithmeticNs130 (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.suppSumDef q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def CoreArithmeticLawsNs.IsPrimePrimeEqPred (R : CoreArithmeticLawsNs K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  CombinatoricsGraphNs820 R.Z (R.IsConvexMeasureExistsPred2 q m) (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_step_hyp_6914

section Laws
variable (K : CoreArithmeticNs104 d n) {dep : ι → ℕ} (q : Nat.Primes) (CombinatoricsGraphNs978 : ι → ℕ) (Λ : A.X q) (F : MatrixLinearNs1586 dep → convexMeasureDef_52)
def IsExpAbsLePred8 (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def IsExpAbsExistsPred16 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ CombinatoricsGraphNs978 l
def IsLogLePred8 : Prop := Real.log (q : ℕ) * dist Λ Chain2.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def IsCoreArithmeticLePred394 : Prop := ∀ (y : A.M.F) (e : ℝ), K.CoreArithmeticNs2922 y → 0 ≤ e → CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -logPrimeDef_12 d q Λ y ≤ K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.coreArithmeticDef_1504 40 * K.J
def IsLogLePred16 (IsMatrixLinearExistsPred640 : MatrixLinearNs1586 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.CoreArithmeticNs3162 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight IsMatrixLinearExistsPred640 (G.wt dep s t) - K.coreArithmeticDef_1504 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def IsLogExistsPred28 : Prop := ∀ z, IsExpAbsExistsPred16 K q CombinatoricsGraphNs978 z →
  ∃ h : SchemesCurvesNs400, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.coreArithmeticDef_1504 10 * K.J ∧ MatrixLinearNs2764 (convexMeasureDef_90 h F) (G.matrix_linear_exists_lem dep z F) K.π
def IsLogLePred22 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.CoreArithmeticNs3162 F (G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) x (K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + K.coreArithmeticDef_1504 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure CoreArithmeticLawsNs2 (K : CoreArithmeticNs104 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : MatrixLinearNs1586 dep → convexMeasureDef_52
  IsMatrixLinearExistsPred640 : MatrixLinearNs1586 dep → ℝ
  CombinatoricsGraphNs978 : ι → ℕ
  mv : (ι → ℤ) → SchemesCurvesNs400
  mem : q ∈ K.S.W
  convex_measure_eq_lem_7024 : (A.pl q).convex_measure_eq_lem_7024 Λ = 0
  val_fld_160 : ConvexMeasureNs2086 F IsMatrixLinearExistsPred640 0
  size : ∀ α, IsMatrixLinearExistsPred640 α ∈ K.S.sizes ∧ K.val_fld_6270 ≤ IsMatrixLinearExistsPred640 α
  abelian_heights_eq_lem_3072 : ∀ β, IsMatrixLinearExistsPred640 (β, true) + K.val_fld_6270 ≤ IsMatrixLinearExistsPred640 (β, false)
  IsMatrixLinearLePred76 : ∀ l, τ l * K.J ≤ CombinatoricsGraphNs978 l * Real.log (q : ℕ) ∧ CombinatoricsGraphNs978 l * Real.log (q : ℕ) ≤ 2 * K.J
  convex_measure_eq_zero_lem_490 : mv 0 = 1
  prop_fld_1470 : ∀ z, IsExpAbsLePred8 K q CombinatoricsGraphNs978 z → MatrixLinearNs2764 (convexMeasureDef_90 (mv z) F) (G.matrix_linear_exists_lem dep z F) K.π
  IsSumZmodLePred8 : IsLogLePred8 K q Λ
  top : IsCoreArithmeticLePred394 K q Λ F
  wittSubspaceDef_534 : IsLogLePred16 K q Λ F IsMatrixLinearExistsPred640
  small : IsLogExistsPred28 K q CombinatoricsGraphNs978 Λ F

def absZmodZmodDef_6 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → towerBound → ZMod N) : MatrixLinearNs1586 dep → towerBound → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * E (β, true) ω
abbrev coreArithmeticDef_328 (A : MatrixLinearNs110) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → towerBound → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def IsCoreArithmeticExistsPred358 {dep : ι → ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace CoreArithmeticLawsNs2
variable {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)
abbrev ConvexMeasureNs1540 (z : ι → ℤ) : Prop := IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 z
def IsLogExistsPred52 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).convex_measure_eq_lem_7024 p = 0 ∧ IsLogLePred22 K a.q a.Λ a.F ω p ∧
  ∀ z, a.ConvexMeasureNs1540 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.coreArithmeticDef_1504 10 * K.J
def ConvexMeasureSitesNs2 (x : G.CoreArithmeticModNs dep (ι → ℤ)) : Prop := a.ConvexMeasureNs1540 x.y ∧ IsCoreArithmeticExistsPred358 x.s x.t
def coreArithmeticDef_44 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := MatrixLinearNs1182 d a.q (a.mv z • a.Λ) T
def abs_sum_eq_lem_10 (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ) : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep) :=
  fun P E => (K.S.ζ' P (absZmodZmodDef_6 a.q a.CombinatoricsGraphNs978 z E) (G.wt dep s t)).step b
def MatrixLinearNs310 (T : A.M.Sub Unit) (U : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.ConvexMeasureNs104 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.ConvexMeasureNs2124 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) a.F E (90 * K.π) → ConvexMeasureNs2062.convexMeasureDef_34 (A.red P T) (U P E) ≤ ϱ
def IsCoreArithmeticMemPred4 (U : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, MatrixLinearNs1134 (fun ω α => E α ω) →
  ∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure CoreArithmeticLawsNs8 where
  x : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → A.M.F
  core_arithmetic_eq_of_matrix_lem_476 : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.ConvexMeasureReductionNs2 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.TensorLiouvilleNs118 (x s t) ∧ K.CoreArithmeticNs3162 a.F (G.wt dep s t) (x s t) (K.coreArithmeticDef_1504 60) 100 1 ∧
    d.D (x s t) ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem (x s t).matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
    logPrimeDef_12 d a.q a.Λ (x s t) ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J
  coreArithmeticDef_804 : ∀ s t b, b * K.sig ≤ core_arithmetic_eq_of_matrix_lem_476 s t b ∧ core_arithmetic_eq_of_matrix_lem_476 s t b ≤ b * K.sig + 2 * K.coreArithmeticDef_1504 4
  matrix_linear_eq_zero_lem_1696 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.coreArithmeticDef_1504 4 * K.J) ≤ MatrixLinearNs1182 d a.q a.Λ ((x s t).step (core_arithmetic_eq_of_matrix_lem_476 s t b))
variable {a}
def CoreArithmeticLawsNs8.val (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → ℤ)) : A.M.Sub Unit :=
  convexMeasureDef_344 A (a.mv x.y) ((V.x x.s x.t).step (V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β))
def CoreArithmeticLawsNs8.coreArithmeticDef_826 (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → ℤ)) : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep) := a.abs_sum_eq_lem_10 x.y x.s x.t (V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β)
end CoreArithmeticLawsNs2

end Arithmetic2.E.CoreArithmeticNs3364
