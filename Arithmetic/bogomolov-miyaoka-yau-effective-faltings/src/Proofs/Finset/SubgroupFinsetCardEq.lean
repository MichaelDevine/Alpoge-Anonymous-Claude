import Proofs.General.AuxDefs44

open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501

private lemma aux_sym_2502 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.aux_sym_348 d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma aux_sym_5626 {d : ℕ} (S : Finset (Fin d)) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem aux_lem_4096 : auxDef_6061 := by
  intro h_step_32303 d V _ _ ε S v hnc
  classical
  have hW := h_step_32303.aux_sym_7177
  have hC := h_step_32303.chain
  by_contra hno
  have aux_sym_3246 : ∀ g ∈ aux_sym_60 S, ∃ n : ℤ, aux_sym_310 ε v g = aux_sym_310 ε v (aux_sym_160 S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, auxDef_106 ε w (g * h) = auxDef_106 ε (auxDef_106 ε w g) h ∧
      aux_sym_310 ε w (g * h) = aux_sym_310 ε w g * aux_sym_310 ε (auxDef_106 ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have aux_sym_3753 : ∀ w, auxDef_106 ε w 1 = w := fun w => (hW d V ε w).2.1
  have h_step_29316 : ∀ w g g', aux_sym_310 ε w g = aux_sym_310 ε w g' → auxDef_106 ε w g = auxDef_106 ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have h_step_50466 : ∀ w g h (m k : ℤ), aux_sym_310 ε w g = aux_sym_310 ε w (aux_sym_160 S ^ m) →
      aux_sym_310 ε (auxDef_106 ε w g) h = aux_sym_310 ε (auxDef_106 ε w g) (aux_sym_160 S ^ k) →
      aux_sym_310 ε w (g * h) = aux_sym_310 ε w (aux_sym_160 S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, h_step_29316 w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, auxDef_106 ε v (aux_sym_160 S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ aux_sym_60 S, ∃ m : ℤ, aux_sym_310 ε w g = aux_sym_310 ε w (aux_sym_160 S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := aux_sym_3246 (aux_sym_160 S ^ a * g) (mul_mem (zpow_mem (aux_sym_5626 S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : aux_sym_160 S ^ b = aux_sym_160 S ^ a * aux_sym_160 S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, aux_sym_310 ε w (aux_sym_160 S ^ m) = aux_sym_310 ε w (aux_sym_160 S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : aux_sym_310 ε v (aux_sym_160 S ^ (a + m)) = aux_sym_310 ε v (aux_sym_160 S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ aux_sym_60 S, auxDef_106 ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [h_step_29316 _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.aux_sym_348 (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => aux_sym_310 ε w g = aux_sym_310 ε w (aux_sym_160 S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), aux_sym_310 ε w g = aux_sym_310 ε w (aux_sym_160 S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => aux_sym_310 ε w g = aux_sym_310 ε w (aux_sym_160 S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have aux_sym_1264 : ∀ w ∈ O, ∀ g ∈ aux_sym_60 S, ∀ h ∈ aux_sym_60 S, κ w (g * h) = κ w g + κ (auxDef_106 ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (h_step_50466 w g h m k hm hk)
  let F : Order.aux_sym_348 (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have h_step_30954 : ∀ g ∈ aux_sym_60 S, ∀ h ∈ aux_sym_60 S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => aux_sym_1264 w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => auxDef_106 ε w g) (fun u => auxDef_106 ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, aux_sym_3753])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, aux_sym_3753]) (fun w _ => rfl)
  have aux_sym_2568 : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ aux_sym_60 S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ aux_sym_60 S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := h_step_30954 _ hgi _ hgi
      rw [aux_sym_2502, aux_sym_2568] at h2
      omega
    | one => exact aux_sym_2568
    | mul x y hx hy ihx ihy => rw [h_step_30954 x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := h_step_30954 _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, aux_sym_2568, ihx] at h2
      omega
  have hFc : F (aux_sym_160 S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have aux_sym_6589 : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, aux_sym_3753]⟩
  have hpos := Finset.card_pos.2 ⟨v, aux_sym_6589⟩
  rw [hF _ (aux_sym_5626 S)] at hFc
  omega

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
