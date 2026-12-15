module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

variable {Γ : Type} [Fintype Γ]

theorem witt_subspace_eq_of_zmod_lem_30 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun o (_ : Unit) => E o :=
  convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm

theorem convex_measure_eq_lem_4882 {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := convex_measure_eq_lem_4042 h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem convex_measure_eq_of_zmod_lem_394 {m : ℕ} [NeZero m] {τ : ℝ} {E : towerBound → ZMod m} {V : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V) :
    CombinatoricsGraphNs150 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨witt_subspace_eq_of_zmod_lem_30 h.1, fun _ => h.2⟩

theorem convex_measure_eq_of_zmod_lem_598 {m : ℕ} [NeZero m] {τ : ℝ} {E E' : towerBound → ZMod m} {V V' : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V)
    (h' : ConvexMeasureNs634 τ E' V') (hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    CombinatoricsGraphNs150 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨convex_measure_eq_lem_4882 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem CombinatoricsGraphNs232.log_sqrt_le_of_measurable_prime_lem (w : CombinatoricsGraphNs232) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : towerBound → ZMod (P : ℕ)} (he : MatrixLinearNs1134 e) :
    norm_integral_eq_of_measurable_lem (w.zmod_eq_of_measurable_lem_2 P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have h_step_hyp_3440 : ConvexMeasureNs1140 (P : ℕ) (core_arithmetic_prop_lem_2 P γ) := by
    have := Cone.ConvexMeasureNs448.convex_measure_eq_lem_7328 (p := (P : ℕ)) (convex_measure_prop_of_measurable_lem_30 h_step_hyp_26646 hb) 0
    simpa [convexMeasureDef_644] using this
  have h_eq_hyp_4572 : ∀ μ, (core_arithmetic_prop_lem_2 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold core_arithmetic_prop_lem_2
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
  rw [((w.core P).convex_measure_eq_lem_6734 ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e) ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e)).2]
  have hip := (w.digits P).integral_eq_lem_164 h_step_hyp_3440 h_step_hyp_3440 he
  have hsq : norm_integral_eq_of_measurable_lem ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e) ^ 2 = tensorLiouvilleDef_126 ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e) ((w.digits P).zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 P γ) e) := by
    unfold tensorLiouvilleDef_126
    rw [dist_self]
    ring
  obtain ⟨hfin, -, h_sum_hyp_258⟩ := (w.digits P).log_eq_zero_lem_28
  have hle : ∫ μ, ((core_arithmetic_prop_lem_2 P γ μ : ℝ) * (core_arithmetic_prop_lem_2 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← h_sum_hyp_258]
    have : ∫ μ, ((core_arithmetic_prop_lem_2 P γ μ : ℝ) * (core_arithmetic_prop_lem_2 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := h_eq_hyp_4572 μ
          have h0 : (0 : ℝ) ≤ core_arithmetic_prop_lem_2 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end AnalyticZeroFree
