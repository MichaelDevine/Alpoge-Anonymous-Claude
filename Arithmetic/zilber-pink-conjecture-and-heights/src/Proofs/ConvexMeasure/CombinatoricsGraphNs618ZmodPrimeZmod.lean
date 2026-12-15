module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

def zmodPrimeZmodDef_2 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : towerBound → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).convexMeasureDef_4 ((w.digits P).zmod_eq_of_measurable_lem_2 γ e)

def IsZmodZmodLePred10 (ω : ConvexMeasureNs10) (f : ℝ → ℝ≥0) {q : ℕ} (X : towerBound → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.ConvexMeasureNs2124 ε fun P => ∀ e : towerBound → ZMod (P : ℕ), ConvexMeasureNs634 τ e (core_arithmetic_iff_lem_206 X) → dist (w.A.primeDef_126 P y) (w.zmodPrimeZmodDef_2 P f e) ≤ δ

def CombinatoricsGraphNs180 (ω : ConvexMeasureNs10) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → ∃ y, IsRat w.d y R B ∧ w.IsZmodZmodLePred10 ω f X y δ τ ε

end CombinatoricsGraphNs232

def IsConvexMeasureEqZeroPred16 (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def polynomialRingsDef_204 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def convex_measure_eq_lem_5644 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def IsLogExpSqrtExistsPred : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    ConvexMeasureNs2052 ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.ConvexMeasureNs78 (l ^ c) (Real.exp L) →
    ω.CoreArithmeticNs198 Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) (fun _ => q) (l * L ^ c) (200 / S)

end AnalyticZeroFree
