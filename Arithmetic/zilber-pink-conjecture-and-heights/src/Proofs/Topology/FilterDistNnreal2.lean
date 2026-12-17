module

public import Proofs.Topology.TendstoNhdsFilter33

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs355
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [AuxNs355 X]

theorem of_nnreal_lem_249 (γ : ℝ≥0 → X) (s : ℝ≥0) : auxDef_7301 fun n => distNnrealDef_3 γ n s := by
  intro x y t ht
  have aux_sym_7077 := dist_le_lem_306 x y (γ s) ht
  have aux_sym_9449 : 0 ≤ t := ht.1
  have aux_sym_799 : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [distNnrealDef_3]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (aux_sym_3431 x y t)]
  nlinarith

theorem AuxNs2942.aux_lem_16195 (h : AuxNs2942 γ c) : auxDef_7301 (aux_sym_5047 γ) := by
  intro x y t ht
  have hl := ((h.tendsto_nhds_lem_40 x).const_mul (1 - t)).add ((h.tendsto_nhds_lem_40 y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.tendsto_nhds_lem_40 (aux_sym_3431 x y t))
    fun s => of_nnreal_lem_249 γ s x y t ht

end AuxNs355
end aux_sym_4249
