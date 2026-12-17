import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_9783 : auxDef_9045 := by
  intro L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_step_8071 ρ o e M h_step_26621 hch
  have := hx.closed
  let S : ℕ → Submodule K W := fun k => Submodule.span K (e '' {j : Fin ρ | (j : ℕ) < k})
  have key : ∀ k, k ≤ ρ → aux_sym_9993 L Ω (c (S k)) (∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), (M i - D)) ∧
      ch (S k) = ∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), B (M i - D) (M i - D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S 0 = ⊥ := by simp [S]
      have aux_sym_706 : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < 0) = ∅ := by simp
      rw [h0, aux_sym_706, h_step_8071.bot.1, h_step_8071.bot.2, Finset.sum_empty, Finset.sum_empty]
      exact ⟨aux_sym_9993.rfl, rfl⟩
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      let i : Fin ρ := ⟨k, by omega⟩
      have hS : S (k + 1) = S k ⊔ K ∙ e i := by
        have : {j : Fin ρ | (j : ℕ) < k + 1} = {j : Fin ρ | (j : ℕ) < k} ∪ {i} := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff, i]
          omega
        simp only [S]
        rw [this, Set.image_union, Set.image_singleton, Submodule.span_union]
      have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
      have hi : i ∉ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k) := by simp [i]
      have h_step_10179 : {j | aux_sym_8865 o j i} = {j : Fin ρ | (j : ℕ) < k} := by
        ext j
        simp only [Set.mem_setOf_eq, h_step_26621, Fin.lt_def, i]
      have hst : AuxNs57 L Ω G (S k) (e i) (M i) := by
        have := hch i
        rwa [h_step_10179] at this
      have st := h_step_8071.step _ _ _ hst
      rw [hS, hf, Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨?_, by linarith [st.2, ih.2]⟩
      have := st.1.add ih.1
      rwa [sub_add_cancel] at this
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := key ρ le_rfl
  have hS : S ρ = ⊤ := by
    have : {j : Fin ρ | (j : ℕ) < ρ} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
    simp only [S]
    rw [this, Set.image_univ, Basis.span_eq]
  have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < ρ) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hS, hf] at aux_sym_5336 aux_sym_5555
  exact ⟨aux_sym_5336, aux_sym_5555⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
