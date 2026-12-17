import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_25844 : auxDef_2673 := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : AuxNs84 k F := .single o m + .single y m' with h_step_41183
  set E' : AuxNs84 k F := .single o (m + 1) + .single y (m' + 2) with h_step_37010
  have h_step_266 : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [h_step_41183, h_step_37010, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have h_step_115 : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : aux_sym_2217 k E ≤ aux_sym_2217 k E' := aux_le_lem_9854 hC.aux_sym_3971 (Finsupp.le_def.2 fun P => by
    have := h_step_266 P; have := hif P; have := h_step_115 P; omega)
  have aux_sym_2511 : ∀ u ∈ aux_sym_2217 k E, a u ∈ aux_sym_2217 k E' := by
    intro u hu
    rw [hC.aux_sym_3971] at hu ⊢
    intro P
    have hz := P.aux_eq_lem_12895 hC.fld_1474
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.aux_sym_350 hz).1 d a hS.1
    have h_step_11403 := h_step_266 P
    by_cases h_step_33559 : P = y
    · have hay : P.aux_decl_218 (-1) (a P.aux_sym_350) := by
        rw [h_step_33559]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos h_step_33559.symm] at h_step_11403
      have := hif P
      exact P.aux_lem_27824 (by omega) hg1
    · have h_step_49800 : y ≠ P := fun h => h_step_33559 h.symm
      have ha0 : P.aux_decl_218 0 (a P.aux_sym_350) := hS.2.2 P h_step_33559
      rw [if_neg h_step_49800] at h_step_11403
      by_cases h_step_24241 : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos h_step_24241] at h_step_11403
        exact P.aux_lem_27824 (by omega) this
      · have h_step_4308 : E P = 0 := by simp [h_step_41183, h_step_24241, h_step_49800]
        rw [if_neg h_step_24241, h_step_4308] at h_step_11403
        have hu0 := hu P
        rw [h_step_4308, neg_zero] at hu0
        rw [h_step_11403, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine of_submodule_lem_39 (p := fun s => ∃ s' ∈ box (aux_sym_2217 k E') (aux_sym_2217 k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (mem_of_submodule_lem_48 (aux_sym_2511 u hu) (hmono hq)) (mem_of_submodule_lem_48 (hmono hu) (aux_sym_2511 q hq)), ?_⟩
    rw [map_add, AuxNs161.alg_hom_eq_lem_187, AuxNs161.alg_hom_eq_lem_187, AuxNs161.alg_hom_eq_lem_187, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end aux_sym_5167.AuxNs6291.AuxNs417
