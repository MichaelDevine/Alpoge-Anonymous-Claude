module
public import Proofs.Topology.TendstoNhdsFilter16

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs2433

theorem card_le_lem_65 (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ auxDef_9466 m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem finset_sum_lem_10 (hB : auxDef_11285) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ auxDef_9466 m ≤ G, (auxDef_9466 m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ auxDef_9466 m ≤ G)
  have hmaps : ∀ m ∈ s, auxDef_9466 m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, aux_sym_1236⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ auxDef_9466 m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, aux_sym_1236⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h_step_47354 : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, card_le_lem_65]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ h_step_47354⟩, h4⟩

end AuxNs2433

open AuxNs2433 in
theorem aux_lem_12624 : AuxNs2433 := by
  intro h_step_12015 hB A G N
  rw [h_step_12015, ← finset_sum_lem_10 hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => auxDef_9466 m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end aux_sym_5167.AuxNs3164.AuxNs3439
