module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def artinGaloisDef_72 (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def tau_2 (S : ℝ) : ℝ := S⁻¹ ^ 20

def ConvexMeasureNs2052 (ω : ConvexMeasureNs10) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def CombinatoricsGraphNs150 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → towerBound → ZMod m) (V : σ → towerBound → ℤ) : Prop :=
  MatrixLinearNs1134 (fun o α => E α o) ∧ ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 m (V α) o) ≤ τ

def ArtinGaloisNs2378 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, ConvexMeasureNs1910 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V

def ArtinGaloisNs1154 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

def ideal_mem_of_mvpoly_poly_lem (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (E α)

def ArtinGaloisNs110 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V →
        dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ f P

def ConvexMeasureNs1088 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) (B e : ℝ) : Prop :=
  w.ArtinGaloisNs110 ω S n a V (S ^ 3) B e

def ConvexMeasureNs74 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → towerBound → ZMod (q α), MatrixLinearNs1134 (fun o α => X α o) → w.ConvexMeasureNs1088 ω S n a (fun α => core_arithmetic_iff_lem_206 (X α)) B e

end CombinatoricsGraphNs232
end Family

end AnalyticZeroFree
