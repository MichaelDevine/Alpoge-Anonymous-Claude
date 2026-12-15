module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def ConvexMeasureNs2052 (ω : ConvexMeasureNs10) (S G : ℝ) : Prop := AnalyticZeroFree.ConvexMeasureNs2052 ω S G ∧ w.ArtinGaloisNs846 ω ∧ w.artinGaloisDef_1328 ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def ArtinGaloisNs1154 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def CombinatoricsGraphNs150 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (V : σ → towerBound → 𝓞 L) : Prop :=
  MatrixLinearNs1134 (fun o α => E α o) ∧ ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (V α o)) ≤ τ

def ArtinGaloisNs2378 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, ConvexMeasureNs1910 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V

def ArtinGaloisNs110 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ f P

def ConvexMeasureNs1088 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.ArtinGaloisNs110 ω S n a V (S ^ 3) B e

def ConvexMeasureNs74 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → towerBound → convexMeasureDef_696 w.D (q α), MatrixLinearNs1134 (fun o α => X α o) →
    w.ConvexMeasureNs1088 ω S n a (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) B e

end Family

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
