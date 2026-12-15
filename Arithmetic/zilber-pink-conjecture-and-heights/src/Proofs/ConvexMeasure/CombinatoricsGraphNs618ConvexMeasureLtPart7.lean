module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsConvexMeasureLtPred40 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem convex_measure_eq_lem_2778 {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    convex_measure_eq_lem_5644 k (IsConvexMeasureLtPred40 l e) = IsConvexMeasureLtPred40 l (convex_measure_eq_lem_5644 k e) := by
  funext μ
  simp only [convex_measure_eq_lem_5644, IsConvexMeasureLtPred40]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem integral_lt_lem_10 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : IsConvexMeasureLtPred40 l e μ / l.toNNReal = e (μ / l) := by
  unfold IsConvexMeasureLtPred40
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_eq_lem_194 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (IsConvexMeasureLtPred40 l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (IsConvexMeasureLtPred40 l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [IsConvexMeasureLtPred40, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem convex_measure_eq_zero_lem_1002 (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : convex_measure_eq_lem_5644 k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurable_le_lem_32 (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (convex_measure_eq_lem_5644 k e) := by
  unfold convex_measure_eq_lem_5644
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem convex_measure_prop_of_prime_lem_24 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, core_arithmetic_eq_zero_lem_46, hsum.trans he, hP⟩


end Chain2
end AnalyticZeroFree
