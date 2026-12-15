module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618WittSubspaceNs1120

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsConvexMeasureIffPred8 : Prop :=
  (∀ p : ℕ, PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1122 p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ PlacedTensorLiouville.MatrixLinearNs370.lo η l ∧ PlacedTensorLiouville.MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ p

def ConvexMeasureNs224 (A : MatrixLinearNs110) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).nu_2 z) ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254

def IsPrimeMemPred4 (A : MatrixLinearNs110) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.IsAbsExistsPred4, ∀ U' ∈ A.IsAbsExistsPred4, A.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') = A.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.IsPolynomialRingsExistsPred102 ℓ U'

def core_arithmetic_prop_lem_2 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p).indicator γ

def ConvexMeasureNs1910 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def core_arithmetic_prop_of_matrix_lem (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def primeZmodDef_20 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ n)) : W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range n) fun m => S.G (core_arithmetic_prop_lem_2 p (a m - a (m + 1))) n (m + 1) E

def polynomial_rings_ne_zero_of_card_lem (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def ConvexMeasureNs634 {m : ℕ} [NeZero m] (τ : ℝ) (E : towerBound → ZMod m) (V : towerBound → ℤ) : Prop :=
  MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V ω) ≤ τ

def primeDef_222 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def IsPrimeLePred18 (x y : ℝ) : Finset Nat.Primes := (primeDef_222 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def CoreArithmeticNs3990 (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (IsPrimeLePred18 x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ IsPrimeLePred18 x y, Real.log P

def convexMeasureDef_644 (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure ConvexMeasureNs10 where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  val_fld_550 : 0 < Λ
  prop_fld_2172 : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  artin_galois_eq_of_sum_lem_26 : ∑ P ∈ S, w P = 1
  log_card_sum_le_lem_54 : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace ConvexMeasureNs10

def ConvexMeasureNs78 (ω : ConvexMeasureNs10) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def CoreArithmeticNs198 (ω : ConvexMeasureNs10) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def ConvexMeasureNs2124 (ω : ConvexMeasureNs10) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end ConvexMeasureNs10

structure CombinatoricsGraphNs232 where
  A : MatrixLinearNs110
  d : ConvexMeasureNs62 A
  witt_subspace_eq_of_mvpoly_poly_lem_350 : d.IsLogLePred30 2000
  exact : IsPrimeMemPred4 A
  matrix_linear_mem_lem_64 : IsConvexMeasureIffPred8
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, ConvexMeasureNs90 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 (digits P)

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

def cone_2 (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h) n a E) else 0

def zmod_eq_of_measurable_lem_2 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : towerBound → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).convexMeasureDef_4 ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e)

def ConvexMeasureNs14 (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def WittSubspaceNs1054 (ω : ConvexMeasureNs10) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : towerBound → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.ConvexMeasureNs2124 ε fun P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 X) → dist (w.A.primeDef_126 P x) (w.cone_2 P n a E) ≤ e

structure ArtinGaloisNs814 (ω : ConvexMeasureNs10) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (towerBound → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, MatrixLinearNs1134 X → (Y X).integrable_integral_eq_of_tendsto_lem = 0
  fix : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (Y X)
  approx : ∀ X, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (Y X) R B e
  names : ∀ X, MatrixLinearNs1134 X → w.WittSubspaceNs1054 ω n a X (Y X) e τ ε

end CombinatoricsGraphNs232

end AnalyticZeroFree
