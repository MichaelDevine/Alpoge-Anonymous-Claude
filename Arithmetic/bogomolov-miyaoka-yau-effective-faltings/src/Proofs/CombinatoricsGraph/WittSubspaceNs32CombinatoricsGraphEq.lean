module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

theorem combinatorics_graph_eq_lem_5842 : IsWittSubspaceEqPred176 := by
  intro h_eq_hyp_1016 h_scheme_hyp_30 k A _ _ _ F α s b ν Q r e e' hr hQ hν witt_subspace_prop_of_mvpoly_poly_lem_138
  obtain ⟨hmono, -, hmul⟩ := h_eq_hyp_1016 k A F
  have hC := (h_scheme_hyp_30 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ submoduleDef_124 F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν witt_subspace_prop_of_mvpoly_poly_lem_138
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => witt_subspace_prop_of_mvpoly_poly_lem_138 j (Finset.mem_insert_of_mem hj))
      have h_step_hyp_9526 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) h_step_hyp_9526)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV h_step_hyp_9526) hQ)
      · have matrixLinearDef_1242 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [witt_subspace_prop_of_mvpoly_poly_lem_138 i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul matrixLinearDef_1242 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν witt_subspace_prop_of_mvpoly_poly_lem_138
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end Arithmetic2.CurveReduction.WittSubspaceNs32
