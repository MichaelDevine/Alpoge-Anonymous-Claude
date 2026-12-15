import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order

theorem core_arithmetic_eq_lem_10328 : IsCoreArithmeticEqPred1250 := by
  intro hW hC h_card_hyp_78 d V _ _ ε φ col hφ hb
  have h_step_hyp_33272 : ∀ v g, combinatoricsGraphDef_16 ε v (φ g) = combinatoricsGraphDef_16 ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, derivDef_8 ε v (g * h) = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have matrix_linear_le_lem_796 : ∀ v, derivDef_8 ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, derivDef_8 ε v (φ (gen i)) = derivDef_8 ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ core_arithmetic_prop_lem_12 (core_arithmetic_prop_of_matrix_lem col i) := Subgroup.subset_closure ⟨i, by simp [core_arithmetic_prop_of_matrix_lem], rfl⟩
    have hnot : ¬MatrixLinearNs2764 ε (core_arithmetic_prop_of_matrix_lem col i) v (gen i) := fun hoff =>
      ((h_card_hyp_78 d V ε (core_arithmetic_prop_of_matrix_lem col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [MatrixLinearNs2764, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, h_step_hyp_33272, hb']
  | inv a _ ha =>
    intro v
    have e1 : derivDef_8 ε v (φ a⁻¹) * derivDef_8 ε (combinatoricsGraphDef_16 ε v a⁻¹) a = 1 := by
      rw [← ha, ← h_step_hyp_33272 v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, matrix_linear_le_lem_796]
    have e2 : derivDef_8 ε v a⁻¹ * derivDef_8 ε (combinatoricsGraphDef_16 ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, matrix_linear_le_lem_796]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end Arithmetic2.MilnorWood.CoreArithmeticNs52
