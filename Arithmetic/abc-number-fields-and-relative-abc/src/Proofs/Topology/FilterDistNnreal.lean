module

public import Proofs.Topology.TendstoNhdsFilter13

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
  have cn := dist_le_lem_306 x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [distNnrealDef_3, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem AuxNs2942.aux_lem_16195 (h : AuxNs2942 γ c) : auxDef_7301 (aux_sym_5047 γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_nhds_lem_40 x).const_mul _).add ((h.tendsto_nhds_lem_40 y).const_mul _))
    (h.tendsto_nhds_lem_40 _) fun s => of_nnreal_lem_249 γ s x y t ht

end AuxNs355
end aux_sym_4249
