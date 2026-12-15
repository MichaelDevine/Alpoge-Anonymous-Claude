import Proofs.CoreArithmetic.AllDegreesFormPrimeExistsPred204
import Proofs.CoreArithmetic.CoreArithmeticNs3914LogLe12Part4
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLogPart3
import Proofs.CombinatoricsGraph.AllDegreesFormCoreArithmeticExists
import Proofs.CoreArithmetic.ConvexMeasureNs1788CoreArithmeticEqPart2

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville Arithmetic2.E

theorem core_arithmetic_prop_lem_3294 (h_step_hyp_22614 : IsPrimeExistsPred204) :
    IsLogCardExistsPred2 := by
  intro A d n J t 𝔖 hn hT hK diff_on_diff_exists_lem_8 h𝔖 h_step_hyp_12466
  have hc := Arithmetic2.E.ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d
  have hB := EffectiveAbcEngine.core_arithmetic_prop_of_log_lem_16 hT hK (EffectiveAbcEngine.log_le_lem_1422 hn hT hK diff_on_diff_exists_lem_8)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.prop_fld_270.2.1, Nat.cast_nonneg (α := ℝ) n]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k ≤ CoreArithmeticNs3914.coreArithmeticDef_50 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := CoreArithmeticNs3914.core_arithmetic_prop_of_prime_lem_104 @CoreArithmeticNs3914.core_arithmetic_eq_lem_3690 d hc n J t
      (Q := fun p _ _ _ 𝒥 => IsZmodExistsPred12 (p := p) 𝒥)
    (fun p η Λ => h_step_hyp_22614 p (A.res p) n η Λ hn) hn hT hK diff_on_diff_exists_lem_8
  have hη : 3 * CoreArithmeticNs3278.IsConvexMeasureLePred t < 1 - 1 / 2 := by
    have : CoreArithmeticNs3278.IsConvexMeasureLePred t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, val_fld_4452, hζ⟩ := core_arithmetic_prop_lem_560 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.prop_fld_530; omega) (by linarith) hη (deriv_coeff_nat_deg_le_lem_6 _ (by unfold CoreArithmeticNs3914.coreArithmeticDef_50; omega))
    (by linarith [hB.combinatorics_graph_le_lem_480]) hlifts
  let W : CoreArithmeticNs3278.CombinatoricsGraphNs232 d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', val_fld_4452, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, h_step_hyp_29076, hc₀, -, hζ', -, hκ', val_fld_4140⟩ :=
    combinatorics_graph_subset_of_card_lem (Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_2016 Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812.combinatorics_graph_le_lem_584)
      (CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_3208 CoreArithmeticNs3278.CombinatoricsGraphNs232.combinatorics_graph_eq_lem_6386)
      (CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_eq_lem_21148 Arithmetic2.E.CombinatoricsGraphNs232.core_arithmetic_eq_lem_19162)
      CoreArithmeticNs3278.CombinatoricsGraphNs232.core_arithmetic_le_lem_4366 CoreArithmeticNs3278.CombinatoricsGraphNs232.CoreArithmeticNs2294.core_arithmetic_eq_lem_2790 W 𝔖 h𝔖 h_step_hyp_12466
  refine ⟨S, hnum, by rw [hc₀]; exact hB, h_step_hyp_29076, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.coreArithmeticDef_804 P hP
  rw [hζ', hκ', val_fld_4140]
  exact (hζ P hlo hhi).2

theorem core_arithmetic_eq_lem_21682 : IsCoreArithmeticEqPred1766 := core_arithmetic_prop_lem_3294

end Arithmetic2.AllDegreesForm
