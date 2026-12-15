module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe910Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

section WittSubspaceNs1054
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.artin_galois_prop_of_prime_lem_44 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.ConvexMeasureNs74 ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.mono {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.ConvexMeasureNs74 ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, core_arithmetic_eq_zero_lem_46, hfe.trans he, hf⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.artin_galois_prop_of_prime_lem_48 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a β q B e) (hq : q = q') : w.ConvexMeasureNs74 ω S n a β q' B e := by
  subst hq
  exact h

end WittSubspaceNs1054

end AnalyticZeroFree.Field.Quantitative
