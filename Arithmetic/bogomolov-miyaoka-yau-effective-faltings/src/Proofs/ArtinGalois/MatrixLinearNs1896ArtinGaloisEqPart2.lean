import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_2984 : IsArtinGaloisEqPred1386 := by
  intro L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_step_hyp_9172 ρ o e M h_step_hyp_30152 hch
  have := hx.closed
  let S : ℕ → Submodule K W := fun k => Submodule.span K (e '' {j : Fin ρ | (j : ℕ) < k})
  have key : ∀ k, k ≤ ρ → PolynomialRingsChainNs4 L Ω (c (S k)) (∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), (M i - D)) ∧
      ch (S k) = ∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), B (M i - D) (M i - D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S 0 = ⊥ := by simp [S]
      have core_arithmetic_eq_zero_lem_46 : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < 0) = ∅ := by simp
      rw [h0, core_arithmetic_eq_zero_lem_46, h_step_hyp_9172.bot.1, h_step_hyp_9172.bot.2, Finset.sum_empty, Finset.sum_empty]
      exact ⟨PolynomialRingsChainNs4.rfl, rfl⟩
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
      have h_closed_hyp_32 : {j | ArtinGaloisNormNs2 o j i} = {j : Fin ρ | (j : ℕ) < k} := by
        ext j
        simp only [Set.mem_setOf_eq, h_step_hyp_30152, Fin.lt_def, i]
      have hst : CoreArithmeticNs24 L Ω G (S k) (e i) (M i) := by
        have := hch i
        rwa [h_closed_hyp_32] at this
      have st := h_step_hyp_9172.step _ _ _ hst
      rw [hS, hf, Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨?_, by linarith [st.2, ih.2]⟩
      have := st.1.add ih.1
      rwa [sub_add_cancel] at this
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key ρ le_rfl
  have hS : S ρ = ⊤ := by
    have : {j : Fin ρ | (j : ℕ) < ρ} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
    simp only [S]
    rw [this, Set.image_univ, Basis.span_eq]
  have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < ρ) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hS, hf] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  exact ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
