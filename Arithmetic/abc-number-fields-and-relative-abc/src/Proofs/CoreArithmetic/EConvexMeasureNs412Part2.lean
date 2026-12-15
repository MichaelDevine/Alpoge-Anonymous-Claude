import Proofs.ConvexMeasure.EConvexMeasure52Part2
import Proofs.CoreArithmetic.EContainsSpecialLinearPart2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime
import Proofs.CoreArithmetic.TensorLiouvilleNs26Only
import Proofs.ConvexMeasure.HeightsSumMem720
import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

structure ConvexMeasureNs412 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  c₀ : ℝ
  hA : d.IsLogLePred30 c₀
  W : Finset Nat.Primes
  pmin : ℕ
  artinGaloisDef_1300 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ artinGaloisDef_1300
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  prop_fld_2326 : 0 ≤ κ
  zmodDef_180 : ℝ
  ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  convex_measure_prop_lem_1608 : ∀ P ∈ W, ZmodZmodStruct (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), MatrixLinearNs1134 (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, MatrixLinearNs1650.PolynomialRingsNs34 (ζ' P) κ'
  sum_ne_zero_of_abs_lem : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ zmodDef_180 * ∑ q, (a q : ℝ)
  val_fld_3810 : ℕ → ℝ → ℝ
  IsCoreArithmeticLtPred24 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        IsPolynomialRingsEqPred228 (ζ P) κ α γ a k (val_fld_3810 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  prop_fld_598 : ∀ z ∈ sizes, 0 ≤ z
  val_fld_2806 : ℕ
  hL : ℝ
  galoisPrimeDef_2 : ℝ
  eL : ℝ
  val_fld_44 : ℝ
  lift : ℝ → Fin n → A.M.F
  prop_fld_586 : ∀ z ∈ sizes, ∀ j : Fin n, A.ConvexMeasureReductionNs2 (lift z j) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (lift z j) val_fld_2806 ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + galoisPrimeDef_2 ∧
    ∀ P ∈ W, ∃ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E val_fld_44 ∧
      dist (A.primeDef_126 P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  CombinatoricsGraphNs470 : ℕ
  AbelianHeightsNs490 : ℝ
  η : ℝ
  one_le : 1 ≤ CombinatoricsGraphNs470
  val_fld_6058 : 0 < η

namespace ConvexMeasureNs412
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n)

def AbelianHeightsNs112 (y : A.M.F) : Prop := A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y S.CombinatoricsGraphNs470 ∧ d.D y ≤ S.AbelianHeightsNs490
def coreArithmeticDef_1400 : ℝ := 4 * (S.AbelianHeightsNs490 + S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) / S.η
def mvpoly_poly_eq_lem_4 : ℝ := √(8 * S.CombinatoricsGraphNs470 * S.η)
def coreArithmeticDef_620 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.artinGaloisDef_1300))
def ConvexMeasureNs2124 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end ConvexMeasureNs412

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}
structure CombinatoricsGraphNs (S : ConvexMeasureNs412 d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  coreArithmeticDef_804 : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  artinGaloisDef_1300 : S.artinGaloisDef_1300 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  ackermannBound : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  zmodDef_180 : 0 ≤ S.zmodDef_180 ∧ S.zmodDef_180 ≤ √(2 * n) * S.lam / t ^ 2
  val_fld_3810 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.val_fld_3810 k s ∧ S.val_fld_3810 k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  val_fld_2806 : (S.val_fld_2806 : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  galoisPrimeDef_2 : 0 ≤ S.galoisPrimeDef_2 ∧ S.galoisPrimeDef_2 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  val_fld_44 : 0 ≤ S.val_fld_44 ∧ S.val_fld_44 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  CombinatoricsGraphNs470 : S.CombinatoricsGraphNs470 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  AbelianHeightsNs490 : S.AbelianHeightsNs490 = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic2.E
