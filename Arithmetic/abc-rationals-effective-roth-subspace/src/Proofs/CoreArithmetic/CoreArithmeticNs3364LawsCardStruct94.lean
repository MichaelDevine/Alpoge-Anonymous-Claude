import Proofs.CoreArithmetic.CoreArithmeticNs3364CombinatoricsGraphNs514
import Proofs.ConvexMeasure.HeightsConvexMeasureLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.CoreArithmetic.CoreArithmeticNs60DisjointExistsPred2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure CardStruct94 (K : CombinatoricsGraphNs514 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  prop_fld_90 : ∀ l, 0 < dep l ∧ dep l ≤ n
  prop_fld_1948 : ∀ l, τ l ≤ 1
  card_le_fld_12 : Fintype.card (WittSubspaceNs122 dep) ≤ K.Q

def coreArithmeticDef_1952 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_step_hyp_6914
variable (K : CombinatoricsGraphNs514 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev CoreArithmeticStruct266 : Type := WittSubspaceNs122 dep × Fin (K.Q ^ 13 + 1)

abbrev CoreArithmeticStruct32 : Type := CoreArithmeticStruct266 K dep ⊕ MatrixLinearNs1586 dep

def absDef_128 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def IsConvexMeasureEqZeroPred14 (β : WittSubspaceNs122 dep) : ℕ → CoreArithmeticStruct32 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def absDef_426 : CoreArithmeticStruct32 K dep → ℝ
  | .inl x => K.val_fld_486 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.coreArithmeticDef_2540
  | .inr (_, false) => K.val_fld_486
  | .inr (_, true) => K.val_fld_3760

def IsAbsLePred112 (x : CoreArithmeticStruct266 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1.1) then
    coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def absDef_320 : CoreArithmeticStruct32 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred112 K dep τ (x, j)
  | (.inr _, _) => 0

def absAbsDef_18 : CoreArithmeticStruct32 K dep × Fin n → ℝ≥0
  | (.inl x, j) => IsAbsLePred112 K dep τ (x, j)
  | (.inr (β, false), j) => coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) 0 j
  | (.inr (_, true), _) => 0

def absAbsDef_20 : MatrixLinearNs1586 dep → CoreArithmeticStruct32 K dep
  | (β, false) => IsConvexMeasureEqZeroPred14 K dep β (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  | (β, true) => .inr (β, true)

def IsAbsAbsLePred6 (ω : ι → ℝ≥0) : MatrixLinearNs1586 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) then coreArithmeticDef_1952 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) j
    else 0
  | ((_, false), _) => 0

def absSumDef_16 (ω : ι → ℝ≥0) : CoreArithmeticStruct32 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => IsAbsAbsLePred6 K dep τ ω (x, j)

def IsConvexMeasureLePred18 (u : ℤ) (v : CoreArithmeticStruct32 K dep → ℤ) : CoreArithmeticStruct32 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (IsConvexMeasureEqZeroPred14 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def coreArithmeticDef_1618 (z : ι → ℤ) : (CoreArithmeticStruct32 K dep → ℤ) → CoreArithmeticStruct32 K dep → ℤ :=
  coreArithmeticDef_1782 (fun β : WittSubspaceNs122 dep => absAbsDef_20 K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)

def coreArithmeticDef_2176 (y : ι → ℤ) : (CoreArithmeticStruct32 K dep → ℤ) → CoreArithmeticStruct32 K dep → ℤ :=
  coreArithmeticDef_1782 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : CoreArithmeticStruct32 K dep)) (fun β => .inr (β, true))
    fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)

structure CoreArithmeticLawsNs4 where
  I : Finset CombinatoricsGraphNs16
  I' : Finset CombinatoricsGraphNs16
  Z : CoreArithmeticStruct32 K dep → convexMeasureDef_228
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  lin_indep_submodule_disjoint_exists_lem : Disjoint I I'
  prop_fld_648 : ∀ x, DependsOn (Z (.inl x)) (I : Set CombinatoricsGraphNs16)
  prop_fld_2392 : ∀ x, DependsOn (Z (.inr x)) (I' : Set CombinatoricsGraphNs16)
  val_fld_160 : IsConvexMeasureLePred44 Z (absDef_426 K dep) 0
  val_fld_3420 : IsConvexMeasureLePred44 (Z ∘ absAbsDef_20 K dep τ) (absDef_426 K dep ∘ absAbsDef_20 K dep τ) 0
  val_fld_2600 : K.CoreArithmeticNs3568 (Z ∘ Sum.inl) (IsAbsLePred112 K dep τ) y₀ (K.mvpolyPolyFinrankDef 60) 100 1
  val_fld_4074 : K.CoreArithmeticNs3568 Z (absDef_320 K dep τ) y₀ (K.mvpolyPolyFinrankDef 60) 100 1
  detDef_6 : K.CoreArithmeticNs540 yp ∧ K.CoreArithmeticNs3568 Z (absAbsDef_18 K dep τ) yp (K.mvpolyPolyFinrankDef 60) 100 1
  prop_fld : ∀ ω, K.CoreArithmeticNs3568 (Z ∘ absAbsDef_20 K dep τ) (IsAbsAbsLePred6 K dep τ ω) (Θ ω) (K.mvpolyPolyFinrankDef 60) 100 1
  prop_fld_1918 : ∀ ω, K.CoreArithmeticNs3568 Z (absSumDef_16 K dep τ ω) (Θ ω) (K.mvpolyPolyFinrankDef 60) 100 1

variable {K dep τ}

def CoreArithmeticLawsNs4.matrixDef_10 (R : CoreArithmeticLawsNs4 K dep τ) : MatrixLinearNs1586 dep → convexMeasureDef_228 := R.Z ∘ absAbsDef_20 K dep τ

def CoreArithmeticLawsNs4.submodule_eq_lem_8 (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).nu_2 ((m : ℝ≥0) • R.y₀)

def CoreArithmeticLawsNs4.primeDef_110 (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).nu_2 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure CoreArithmeticNs1506 (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.IsDisjointAbsPrimeEventuallyPred
  pos : 0 < m
  lo : K.coreArithmeticDef_2540 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 - K.val_fld_3760
  step : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) →
    CoreArithmeticNs650 (A := A) (q := q) R.Z ((A.pl q).nu_2 ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (IsConvexMeasureEqZeroPred14 K dep β (i + 1))
        (v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (IsConvexMeasureEqZeroPred14 K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.mvpolyPolyFinrankDef 59)

def CoreArithmeticLawsNs4.IsPrimePrimeLePred2 (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.suppSumDef q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def CoreArithmeticLawsNs4.IsPrimePrimeEqPred2 (R : CoreArithmeticLawsNs4 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  CoreArithmeticNs650 R.Z (R.submodule_eq_lem_8 q m) (IsConvexMeasureLePred18 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152))

end h_step_hyp_6914

section Laws
variable (K : CombinatoricsGraphNs514 d n) {dep : ι → ℕ} (q : Nat.Primes) (CombinatoricsGraphNs978 : ι → ℕ) (Λ : A.X q)
  (F : MatrixLinearNs1586 dep → convexMeasureDef_228)

def IsExpAbsLePred10 (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def IsExpAbsExistsPred14 (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ CombinatoricsGraphNs978 l

def IsLogLePred62 : Prop := Real.log (q : ℕ) * dist Λ Chain2.o ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J

def IsCoreArithmeticLePred196 : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.PolynomialRingsNs1056 y → 0 ≤ e →
    CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -CoreArithmeticNs2618.logPrimePrimeDef d q Λ y ≤ K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 11 *
        K.coreArithmeticDef_152 * K.J * e +
      K.mvpolyPolyFinrankDef 40 * K.J

def IsLogLePred16 (IsMatrixLinearExistsPred640 : MatrixLinearNs1586 dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.CoreArithmeticNs3568 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.mvpolyPolyFinrankDef 50) 10 (K.Q ^ 10) →
    N * (K.logHeightFinrankDef_6 IsMatrixLinearExistsPred640 (G.wt dep s t) - K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def IsLogExistsPred36 : Prop :=
  ∀ z, IsExpAbsExistsPred14 K q CombinatoricsGraphNs978 z → ∃ h : SchemesCurvesNs400,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.mvpolyPolyFinrankDef 10 * K.J ∧ IsConvexMeasureExistsPred96 (convexMeasureDef_894 h F) (G.matrix_linear_exists_lem dep z
        F) K.π

def IsLogLePred18 (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.CoreArithmeticNs3568 F (G.wt dep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) x (K.mvpolyPolyFinrankDef 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 + K.mvpolyPolyFinrankDef 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * tensorLiouvilleDef_126 v.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 - K.mvpolyPolyFinrankDef 10 * K.J * norm_integral_eq_of_measurable_lem v.matrix_linear_eq_lem_3254 ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure CoreArithmeticLawsNs2 (K : CombinatoricsGraphNs514 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : MatrixLinearNs1586 dep → convexMeasureDef_228
  infPlaceAbsInfPlaceDef : MatrixLinearNs1586 dep → ℝ
  val_fld_5054 : ι → ℕ
  move : (ι → ℤ) → SchemesCurvesNs400
  mem : q ∈ K.level.IsDisjointAbsPrimeEventuallyPred
  convex_measure_eq_lem_7024 : (A.pl q).convex_measure_eq_lem_7024 Λ = 0
  val_fld_160 : IsConvexMeasureLePred44 frame infPlaceAbsInfPlaceDef 0
  size : ∀ α, infPlaceAbsInfPlaceDef α ∈ K.level.sizes ∧ K.val_fld_3760 ≤ infPlaceAbsInfPlaceDef α
  abelian_heights_eq_lem_3072 : ∀ β, infPlaceAbsInfPlaceDef (β, true) + K.val_fld_3760 ≤ infPlaceAbsInfPlaceDef (β, false)
  log_le_fld_40 : ∀ l, τ l * K.J ≤ val_fld_5054 l * Real.log (q : ℕ) ∧
    val_fld_5054 l * Real.log (q : ℕ) ≤ 2 * K.J
  combinatorics_graph_eq_lem_5764 : move 0 = 1
  combinatorics_graph_eq_lem_1886 : ∀ z, IsExpAbsLePred10 K q val_fld_5054 z →
    IsConvexMeasureExistsPred96 (convexMeasureDef_894 (move z) frame) (G.matrix_linear_exists_lem dep z frame) K.π
  IsSumZmodLePred8 : IsLogLePred62 K q Λ
  top : IsCoreArithmeticLePred196 K q Λ frame
  wittSubspaceDef_534 : IsLogLePred16 K q Λ frame infPlaceAbsInfPlaceDef
  small : IsLogExistsPred36 K q val_fld_5054 Λ frame

def absZmodZmodDef_8 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ)
    (E : MatrixLinearNs1586 dep → towerBound → ZMod N) : MatrixLinearNs1586 dep → towerBound → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * E (β, true) ω

abbrev primeZmodDef_32 (A : MatrixLinearNs110) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → towerBound → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def IsCoreArithmeticExistsPred78 {dep : ι → ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace CoreArithmeticLawsNs2
variable {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ)

abbrev MatrixLinearNs106 (z : ι → ℤ) : Prop := IsExpAbsLePred10 K a.q a.val_fld_5054 z

def IsLogExistsPred40 (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).convex_measure_eq_lem_7024 p = 0 ∧ IsLogLePred18 K a.q a.Λ a.frame ω p ∧
    ∀ z, a.MatrixLinearNs106 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.mvpolyPolyFinrankDef 10 * K.J

def IsCoreArithmeticEqPred2242 (x : G.CoreArithmeticModNs dep (ι → ℤ)) : Prop := a.MatrixLinearNs106 x.y ∧ IsCoreArithmeticExistsPred78 x.s x.t

def logPrimeDef_4 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := CoreArithmeticNs2618.logPrimeDef_4 d a.q (a.move z •
    a.Λ) T

def coreArithmeticDef_2120 (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ) : primeZmodDef_32 A n (MatrixLinearNs1586 dep) :=
  fun P E => (K.level.prime_eq_fld P (absZmodZmodDef_8 a.q a.val_fld_5054 z E) (G.wt dep s t)).step b

def CombinatoricsGraphNs180 (T : A.M.Sub Unit) (U : primeZmodDef_32 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.ConvexMeasureNs104 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.CoreArithmeticNs3990 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ConvexMeasureNs634 ((P : ℕ) ^ n) a.frame E (90 * K.π) → ConvexMeasureNs2062.convexMeasureDef_34 (A.red P T) (U P E) ≤ ϱ

def IsCoreArithmeticNePred10 (U : primeZmodDef_32 A n (MatrixLinearNs1586 dep)) : Prop :=
  ∀ P ∈ K.level.IsDisjointAbsPrimeEventuallyPred, P ≠ a.q → ∀ E, MatrixLinearNs1134 (fun ω α => E α ω) →
    ∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure CoreArithmeticNs64 where
  rep : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → A.M.F
  level : (WittSubspaceNs122 dep → ℝ≥0) → (WittSubspaceNs122 dep → ℝ≥0) → ℝ → ℤ
  prop_fld_796 : ∀ s t, A.ConvexMeasureReductionNs2 (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.CoreArithmeticNs540 (rep s t) ∧
    K.CoreArithmeticNs3568 a.frame (G.wt dep s t) (rep s t) (K.mvpolyPolyFinrankDef 60) 100 1 ∧
    d.D (rep s t) ≤
      K.logHeightFinrankDef_6 a.infPlaceAbsInfPlaceDef (G.wt dep s t) + K.mvpolyPolyFinrankDef 60 * K.coreArithmeticDef_152 * K.J ∧
    norm_integral_eq_of_measurable_lem (rep s t).matrix_linear_eq_lem_3254 ≤ K.Q * K.coreArithmeticDef_152 ∧
    CoreArithmeticNs2618.logPrimePrimeDef d a.q a.Λ (rep s t) ≤ 2 * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 * K.J
  prop_fld_656 : ∀ s t b, b * K.coreArithmeticDef_1074 ≤ level s t b ∧
    level s t b ≤ b * K.coreArithmeticDef_1074 + 2 * K.mvpolyPolyFinrankDef 4
  prop_fld_106 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.mvpolyPolyFinrankDef 4 * K.J) ≤ CoreArithmeticNs2618.logPrimeDef_4 d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def CoreArithmeticNs64.matrixDef_172 (V : a.CoreArithmeticNs64) (x : G.CoreArithmeticModNs dep (ι → ℤ)) : A.M.Sub Unit :=
  CoreArithmeticNs2618.primeDef_246 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def CoreArithmeticNs64.coreArithmeticDef_1966 (V : a.CoreArithmeticNs64) (x : G.CoreArithmeticModNs dep (ι → ℤ)) :
    primeZmodDef_32 A n (MatrixLinearNs1586 dep) :=
  a.coreArithmeticDef_2120 x.y x.s x.t (V.level x.s x.t x.β)

end CoreArithmeticLawsNs2

end ExplicitBounds.CoreArithmeticNs3364
