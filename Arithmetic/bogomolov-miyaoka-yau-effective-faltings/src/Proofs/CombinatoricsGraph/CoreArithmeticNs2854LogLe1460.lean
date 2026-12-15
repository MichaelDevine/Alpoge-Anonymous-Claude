import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem log_le_lem_1460 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ∧
      z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ z / 2 + Real.log 2 := by
  have hm : CoreArithmeticGeneratorsNs.sumDef_10 z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have h_step_hyp_32508 : (CoreArithmeticGeneratorsNs.sumDef_10 z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have h_step_hyp_56996 : Real.exp (z / 2) < CoreArithmeticGeneratorsNs.sumDef_10 z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have diff_on_diff_exists_lem_8 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) h_step_hyp_32508
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem combinatorics_graph_le_of_card_abs_lem (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z).card ≤ 2 ^ p
  | 0, z => by simp [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
  | p + 1, z => by
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (combinatorics_graph_le_of_card_abs_lem x p _) (combinatorics_graph_le_of_card_abs_lem x p _))

private theorem combinatorics_graph_le_lem_2228 {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_le_lem_1460 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem combinatorics_graph_eq_lem_368 : IsCoreArithmeticEqPred316 := by
  intro x p z hx hz
  refine ⟨combinatorics_graph_le_of_card_abs_lem x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := combinatorics_graph_le_lem_2228 hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
