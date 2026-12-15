import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042

private lemma core_arithmetic_eq_lem_5416 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.CoreArithmeticNs212 d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma core_arithmetic_mem_lem_654 {d : ℕ} (S : Finset (Fin d)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem combinatorics_graph_eq_lem_690 : IsCoreArithmeticEqPred1286 := by
  intro h_step_hyp_36606 d V _ _ ε S v hnc
  classical
  have hW := h_step_hyp_36606.val_fld_4346
  have hC := h_step_hyp_36606.chain
  by_contra hno
  have core_arithmetic_eq_lem_7230 : ∀ g ∈ core_arithmetic_prop_lem_12 S, ∃ n : ℤ, derivDef_8 ε v g = derivDef_8 ε v (coreArithmeticDef_36 S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, combinatoricsGraphDef_16 ε w (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε w g) h ∧
      derivDef_8 ε w (g * h) = derivDef_8 ε w g * derivDef_8 ε (combinatoricsGraphDef_16 ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have matrix_linear_le_lem_796 : ∀ w, combinatoricsGraphDef_16 ε w 1 = w := fun w => (hW d V ε w).2.1
  have h_step_hyp_33272 : ∀ w g g', derivDef_8 ε w g = derivDef_8 ε w g' → combinatoricsGraphDef_16 ε w g = combinatoricsGraphDef_16 ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have h_step_hyp_57016 : ∀ w g h (m k : ℤ), derivDef_8 ε w g = derivDef_8 ε w (coreArithmeticDef_36 S ^ m) →
      derivDef_8 ε (combinatoricsGraphDef_16 ε w g) h = derivDef_8 ε (combinatoricsGraphDef_16 ε w g) (coreArithmeticDef_36 S ^ k) →
      derivDef_8 ε w (g * h) = derivDef_8 ε w (coreArithmeticDef_36 S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, h_step_hyp_33272 w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ core_arithmetic_prop_lem_12 S, ∃ m : ℤ, derivDef_8 ε w g = derivDef_8 ε w (coreArithmeticDef_36 S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_7230 (coreArithmeticDef_36 S ^ a * g) (mul_mem (zpow_mem (core_arithmetic_mem_lem_654 S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : coreArithmeticDef_36 S ^ b = coreArithmeticDef_36 S ^ a * coreArithmeticDef_36 S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, derivDef_8 ε w (coreArithmeticDef_36 S ^ m) = derivDef_8 ε w (coreArithmeticDef_36 S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : derivDef_8 ε v (coreArithmeticDef_36 S ^ (a + m)) = derivDef_8 ε v (coreArithmeticDef_36 S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ core_arithmetic_prop_lem_12 S, combinatoricsGraphDef_16 ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [h_step_hyp_33272 _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.CoreArithmeticNs212 (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => derivDef_8 ε w g = derivDef_8 ε w (coreArithmeticDef_36 S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), derivDef_8 ε w g = derivDef_8 ε w (coreArithmeticDef_36 S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => derivDef_8 ε w g = derivDef_8 ε w (coreArithmeticDef_36 S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have matrix_linear_le_lem_250 : ∀ w ∈ O, ∀ g ∈ core_arithmetic_prop_lem_12 S, ∀ h ∈ core_arithmetic_prop_lem_12 S, κ w (g * h) = κ w g + κ (combinatoricsGraphDef_16 ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (h_step_hyp_57016 w g h m k hm hk)
  let F : Order.CoreArithmeticNs212 (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have h_mem_hyp_2394 : ∀ g ∈ core_arithmetic_prop_lem_12 S, ∀ h ∈ core_arithmetic_prop_lem_12 S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => matrix_linear_le_lem_250 w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => combinatoricsGraphDef_16 ε w g) (fun u => combinatoricsGraphDef_16 ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, matrix_linear_le_lem_796])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, matrix_linear_le_lem_796]) (fun w _ => rfl)
  have val_fld_1424 : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ core_arithmetic_prop_lem_12 S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ core_arithmetic_prop_lem_12 S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := h_mem_hyp_2394 _ hgi _ hgi
      rw [core_arithmetic_eq_lem_5416, val_fld_1424] at h2
      omega
    | one => exact val_fld_1424
    | mul x y hx hy ihx ihy => rw [h_mem_hyp_2394 x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := h_mem_hyp_2394 _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, val_fld_1424, ihx] at h2
      omega
  have hFc : F (coreArithmeticDef_36 S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have core_arithmetic_eq_lem_15176 : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, matrix_linear_le_lem_796]⟩
  have hpos := Finset.card_pos.2 ⟨v, core_arithmetic_eq_lem_15176⟩
  rw [hF _ (core_arithmetic_mem_lem_654 S)] at hFc
  omega

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
