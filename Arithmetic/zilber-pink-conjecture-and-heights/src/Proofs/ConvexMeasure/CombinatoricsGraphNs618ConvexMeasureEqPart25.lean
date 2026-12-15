module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart36

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem (w : CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 (P : ℕ) γ) (h_step_hyp_3590 : ConvexMeasureNs1140 (P : ℕ) (core_arithmetic_prop_lem_2 (P : ℕ) γ)) {e : towerBound → ZMod (P : ℕ)} (he : MatrixLinearNs1134 e) :
    l.toNNReal • w.zmod_eq_of_measurable_lem_2 P (fun μ => core_arithmetic_prop_lem_2 (P : ℕ) γ μ / l.toNNReal) e = w.zmodPrimeZmodDef_2 P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : core_arithmetic_prop_lem_2 (P : ℕ) (fun μ => core_arithmetic_prop_lem_2 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • core_arithmetic_prop_lem_2 (P : ℕ) γ := by
    funext μ
    unfold core_arithmetic_prop_lem_2
    by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2 CombinatoricsGraphNs232.zmodPrimeZmodDef_2
  rw [hcc, (w.digits P).smul h_step_hyp_3590 he, (w.core P).convex_measure_eq_zero_lem_566, smul_smul, mul_inv_cancel₀ hl', one_smul,
    ConvexMeasureNs90.convex_measure_eq_of_prime_zmod_lem_24 (w.digits P) (by omega) h_step_hyp_47430 hγ h_step_hyp_3590 he]

end AnalyticZeroFree
