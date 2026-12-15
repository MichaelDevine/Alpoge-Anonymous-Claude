import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime
import Proofs.CoreArithmetic.TensorLiouvilleNs26Only
import Proofs.ConvexMeasure.HeightsSumMem720
import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

structure CoreArithmeticNs1672 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  schemesCurvesDef_788 : ℝ
  finrank_lt_lem_104 : d.IsLogLePred30 schemesCurvesDef_788
  IsDisjointAbsPrimeEventuallyPred : Finset Nat.Primes
  val_fld_3292 : ℕ
  val_fld_5290 : ℝ
  log_le_fld_32 : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, val_fld_3292 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ val_fld_5290
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  prop_fld_2326 : 0 ≤ κ
  coreArithmeticDef_684 : ℝ
  IsAbsExistsPred204 : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  prime_eq_fld : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  prop_fld_56 : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, ZmodZmodStruct (IsAbsExistsPred204 P) κ κ₁ lam
  prop_fld_2242 : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    MatrixLinearNs1134 (fun ω α => E α ω) → IsAbsExistsPred204 P (fun α ω => β α * E α ω) a = IsAbsExistsPred204 P E a
  isExact : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, MatrixLinearNs1650.PolynomialRingsNs34 (prime_eq_fld P) κ'
  prop_fld_1700 : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (prime_eq_fld P E a) (IsAbsExistsPred204 P E a) ≤ coreArithmeticDef_684 * ∑ q, (a q : ℝ)
  cardDef_28 : ℕ → ℝ → ℝ
  polynomialRingsDef_430 : ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ val_fld_3292 → IsPolynomialRingsEqPred228 (IsAbsExistsPred204 P) κ α γ a k (cardDef_28 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  prop_fld_598 : ∀ z ∈ sizes, 0 ≤ z
  zmodDef_356 : ℕ
  coreArithmeticDef_1112 : ℝ
  coreArithmeticDef_672 : ℝ
  coreArithmeticDef_864 : ℝ
  val_fld_6478 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.ConvexMeasureReductionNs2 (lift z j) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (lift z j) zmodDef_356 ∧
    d.D (lift z j) ≤ (1 + coreArithmeticDef_1112) * ((j : ℕ) + 1) * κ * z + coreArithmeticDef_672 ∧
    ∀ P ∈ IsDisjointAbsPrimeEventuallyPred, ∃ E, ConvexMeasureNs634 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E val_fld_6478 ∧
      dist (A.primeDef_126 P (lift z j)) (IsAbsExistsPred204 P E (Pi.single ((), j) 1)) ≤ coreArithmeticDef_864
  core_arithmetic_le_lem_1038 : ℕ
  abelianHeightsDef_622 : ℝ
  η : ℝ
  prop_fld_876 : 1 ≤ core_arithmetic_le_lem_1038
  val_fld_6058 : 0 < η

namespace CoreArithmeticNs1672
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n)

def ArtinGaloisNs2078 (y : A.M.F) : Prop := A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y S.core_arithmetic_le_lem_1038 ∧ d.D y ≤ S.abelianHeightsDef_622

def coreArithmeticDef_304 : ℝ := 4 * (S.abelianHeightsDef_622 + S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2) / S.η

def coreArithmeticDef_2036 : ℝ := √(8 * S.core_arithmetic_le_lem_1038 * S.η)

def primeDef_160 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.val_fld_5290))

def CoreArithmeticNs3990 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, P ∉ B → q P

end CoreArithmeticNs1672

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

structure CardStruct30 (S : CoreArithmeticNs1672 d n) (b : ℕ) (J t : ℝ) : Prop where
  card_le_fld_8 : J ^ 9 / 2 ≤ S.IsDisjointAbsPrimeEventuallyPred.card
  prop_fld_260 : ∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  val_fld_3292 : J ^ 10 ≤ S.val_fld_3292
  val_fld_5290 : S.val_fld_5290 = 11 * t
  schemesCurvesDef_788 : S.schemesCurvesDef_788 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  artinGaloisDef_72 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  coreArithmeticDef_684 : 0 ≤ S.coreArithmeticDef_684 ∧ S.coreArithmeticDef_684 ≤ √(2 * n) * S.lam / t ^ 2
  cardDef_28 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.cardDef_28 k s ∧ S.cardDef_28 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  zmodDef_356 : (S.zmodDef_356 : ℝ) ≤ t ^ (b + 5)
  coreArithmeticDef_1112 : S.coreArithmeticDef_1112 = 3 / √(t)
  coreArithmeticDef_672 : 0 ≤ S.coreArithmeticDef_672 ∧ S.coreArithmeticDef_672 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  coreArithmeticDef_864 : S.coreArithmeticDef_864 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  val_fld_6478 : 0 ≤ S.val_fld_6478 ∧ S.val_fld_6478 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  core_arithmetic_le_lem_1038 : S.core_arithmetic_le_lem_1038 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  abelianHeightsDef_622 : S.abelianHeightsDef_622 = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ExplicitBounds
