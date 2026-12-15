module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open Module

private theorem artin_galois_mem_lem_750 {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem artin_galois_eq_lem_9452 : IsFinrankExistsPred196 := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have det_exists_lem_30 : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), artin_galois_mem_lem_750⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, det_exists_lem_30⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, det_exists_lem_30]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, det_exists_lem_30, Subgroup.index_ker]

end Corollaries
