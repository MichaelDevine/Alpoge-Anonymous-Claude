module
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs580

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CoreArithmeticNs32 Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem convex_measure_eq_lem_4526 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) : AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem zmod_eq_of_prime_lem_58 (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, ConvexMeasureNs1910 n (a' α))
    (c : ℝ≥0) (v : Node2) :
    Eqv fun E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • primeZmodDef_48 (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact ConvexMeasureGenNs2.convex_measure_prop_of_zmod_lem_288 P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold primeZmodDef_48
    simp only [h7, ↓reduceDIte]
    exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_972 γ

theorem zmod_eq_of_prime_lem_50 (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → Node2) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, ConvexMeasureNs1910 n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν i))) (zmodPrimeZmodDef_4 (w := w) P n ν nd t c ρ₀ g E)
        (primeZmodDef_54 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, abs_mem_of_zmod_lem_2]
  congr 2
  funext u
  unfold zmodPrimeZmodDef_4
  split_ifs with h
  · exact zmod_eq_of_prime_lem_58 P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => convex_measure_eq_lem_4526 (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_972 γ

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs580
