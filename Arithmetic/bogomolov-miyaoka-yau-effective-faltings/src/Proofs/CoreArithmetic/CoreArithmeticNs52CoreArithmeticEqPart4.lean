import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open _root_.Arithmetic2.MilnorWood.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma core_arithmetic_eq_lem_8888 (hW : IsCombinatoricsGraphMemPred) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.CoreArithmeticNs212 (d + 2)))
    (h : ∀ v i, combinatoricsGraphDef_16 ε v (φ (gen i)) = combinatoricsGraphDef_16 ε' v (φ (gen i))) (v : V) (g : Order.CoreArithmeticNs212 (d + 2)) :
    combinatoricsGraphDef_16 ε v g = combinatoricsGraphDef_16 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.CoreArithmeticNs212 (d + 2)),
      combinatoricsGraphDef_16 η w (x * y) = combinatoricsGraphDef_16 η (combinatoricsGraphDef_16 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have matrix_linear_le_lem_796 : ∀ (η : Fin (d + 2) → Sym2 V) w, combinatoricsGraphDef_16 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, matrix_linear_le_lem_796, matrix_linear_le_lem_796]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc combinatoricsGraphDef_16 ε v (φ x)⁻¹ = combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε' (combinatoricsGraphDef_16 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, matrix_linear_le_lem_796]
      _ = combinatoricsGraphDef_16 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, matrix_linear_le_lem_796]

theorem core_arithmetic_exists_lem_594 : IsCoreArithmeticEqPred3000 := by
  intro h_step_hyp_42452 h_step_hyp_26658 hW hC hSC d V _ _ ε π φ ε' hφ hε h_step_hyp_33272
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', ConvexMeasureNs256 π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      CoreArithmeticNs3616 ψ ε ε'' := by
    refine h_step_hyp_26658 (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, h_eq_hyp_1168⟩
      obtain ⟨σ, hσ⟩ := (h_step_hyp_42452 (d + 2) a b).1 hab
      have coeff_ne_zero_of_val_lem : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (matrix_lt_lem (ε'' a))),
        ((h_step_hyp_42452 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (matrix_lt_lem (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' h_eq_hyp_1168).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne coeff_ne_zero_of_val_lem.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, h_eq_hyp_1168⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_mem_hyp_1056 : ∀ v g, combinatoricsGraphDef_16 ε' v g = combinatoricsGraphDef_16 ε'' v g := by
    refine core_arithmetic_eq_lem_8888 hW φ fun v i => ?_
    rw [h_step_hyp_33272 v i, (h_eq_hyp_1168.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_eq_hyp_6898 : ∀ i, matrix_lt_lem (ε' i) = matrix_lt_lem (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_mem_hyp_1056]
  rw [(hC d V ε'').2.2 ε' hnd h_eq_hyp_6898]
  exact h_eq_hyp_1168

end Arithmetic2.MilnorWood.CoreArithmeticNs52
