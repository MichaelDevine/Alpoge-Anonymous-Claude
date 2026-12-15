module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLePrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart18
public import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_subset_lem_20 {η l p : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    MatrixLinearNs370.coreArithmeticDef_804 η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [MatrixLinearNs370.coreArithmeticDef_804, MatrixLinearNs370.lo, MatrixLinearNs370.polynomial_rings_prop_lem_12, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem convex_measure_eq_of_inj_lem_30 (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((convexMeasureDef_106 i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : convexMeasureDef_106 i < p := by fin_cases i <;> simp [convexMeasureDef_106] <;> omega
  have hj : convexMeasureDef_106 j < p := by fin_cases j <;> simp [convexMeasureDef_106] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [convexMeasureDef_106]

theorem CombinatoricsGraphNs232.measurable_le_of_prime_lem_2 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (h_lt_hyp_1032 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (h_le_hyp_7330 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (h_step_hyp_16730 : Measurable U) (val_fld_4958 : ∀ μ, U μ ≤ 1)
    (h_eq_hyp_8038 : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ h_step_hyp_16430 γ₂ : ℝ → ℝ≥0, Measurable h_step_hyp_16430 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_hyp_16430 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_step_hyp_16430 μ - MatrixLinearNs370.matrixLinearDef_20 η l = MatrixLinearNs370.IsSuppAbsLePred η l μ) ∧
      ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.zmodPrimeZmodDef_2 P h_step_hyp_16430 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmodPrimeZmodDef_2 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_le_hyp_860 := convex_measure_subset_lem_20 h_lt_hyp_1032 hη hl h_le_hyp_7330
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := core_arithmetic_prop_lem_2 (P : ℕ) U with hU'
  have h_measurable_hyp_114 : Measurable U' := by
    rw [hU']
    unfold core_arithmetic_prop_lem_2
    rw [h_step_hyp_47430]
    exact h_step_hyp_16730.indicator measurableSet_Ioo
  have h_le_hyp_6412 : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold core_arithmetic_prop_lem_2
    by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact val_fld_4958 μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have h_step_hyp_35752 : ConvexMeasureNs1140 (P : ℕ) U' := ⟨h_measurable_hyp_114, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact h_le_hyp_6412 μ⟩⟩
  have h_mem_hyp_3034 : ∀ μ ∈ MatrixLinearNs370.coreArithmeticDef_804 η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold core_arithmetic_prop_lem_2
    rw [h_step_hyp_47430, Set.indicator_of_mem (h_le_hyp_860 hμ)]
    exact h_eq_hyp_8038 μ (convex_measure_subset_lem_30 h_lt_hyp_1032 hη h_ne_zero_hyp_608 hμ)
  obtain ⟨h_step_hyp_16430, γ₂, h_card_eq_hyp_4, h_le_hyp_4158, h_step_hyp_37586, h2b, core_arithmetic_eq_lem_23628, h_mem_hyp_2010⟩ :=
    measurable_le_of_prime_lem (w.digits P) hP h_lt_hyp_1032 hη h_ne_zero_hyp_608 (fun μ hμ => ⟨(h_le_hyp_860 hμ).1.le, (h_le_hyp_860 hμ).2⟩) h_step_hyp_35752 h_le_hyp_6412 h_mem_hyp_3034
  refine ⟨h_step_hyp_16430, γ₂, h_card_eq_hyp_4, h_le_hyp_4158, h_step_hyp_37586, h2b, core_arithmetic_eq_lem_23628, fun e₁ e₂ he => ?_⟩
  have val_fld_5684 : ∀ v : Fin 3, l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).convexMeasureDef_4 ((w.digits P).zmod_eq_of_measurable_lem_2 (l.toNNReal • U')
        (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : MatrixLinearNs1134 (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          PlacedTensorLiouville.MatrixLinearNs370.mvpolyPolyDef_42 e₁ e₂ ((convexMeasureDef_106 v : ℕ) : ℤ) := by
        funext ω
        simp [PlacedTensorLiouville.MatrixLinearNs370.mvpolyPolyDef_42]
      rw [h2]
      exact ConvexMeasureNs64.convex_measure_eq_lem_7176 he _
    unfold CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
    rw [(w.digits P).smul h_step_hyp_35752 hu, (w.core P).convex_measure_eq_zero_lem_566]
  simp_rw [val_fld_5684]
  unfold Core.convexMeasureDef_4
  rw [convex_measure_prop_lem_618, h_mem_hyp_2010 e₁ e₂ he]
  · unfold CombinatoricsGraphNs232.zmodPrimeZmodDef_2
    exact (w.core P).convex_measure_eq_lem_510 _ _
  · exact convex_measure_eq_of_inj_lem_30 _ (P : ℕ) hP

end AnalyticZeroFree
