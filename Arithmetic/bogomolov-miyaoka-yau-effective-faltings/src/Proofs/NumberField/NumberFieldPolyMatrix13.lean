import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_lem_26135 : auxDef_3799 := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW h_step_28138 hl hc he aux_sym_6589 ht hκ h_step_756 hn
  obtain ⟨G, aux_sym_10825, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : AuxNs4698 v₀ l := ⟨aux_sym_6589, t, ht, h_step_756⟩
  obtain ⟨β₀, hβ₀⟩ := T.aux_sym_8556 aux_sym_7787 v₀ (aux_le_lem_4886 aux_sym_6589)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → aux_sym_7087 v₀ X b w f δ →
      aux_sym_7087 v₀ X b w f' δ' → (∀ j, C.AuxNs243 F (f j)) → (∀ j, C.AuxNs243 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 aux_sym_6544 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1
        (show f' i ∈ Submodule.span aux_sym_7787 (.range f) by rw [n1.1, ← aux_sym_6544.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have aux_sym_8407 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have aux_sym_6691 := (aux_sym_6544.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → aux_sym_7787) j • f' j = f' i by simp [Pi.single_apply]] at aux_sym_6691
      rw [ha] at aux_sym_8407
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← h_step_756, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact aux_sym_8407.trans (mul_le_mul_of_nonneg_left (aux_sym_6691.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (i_sup_le_lem_10 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have h_step_2443 : ∀ w ∈ W, aux_sym_7087 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).aux_sym_3679 w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (h_step_2443 w hw) (he w hw) (aux_sym_10825 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, AuxNs4698 v l → ⇑v = aux_decl_53 β → aux_sym_8606 β X b W (aux_sym_192 e c) ν := fun v β aux_sym_6589 hβ => by
    refine hM K X s b hP.branch β W g ν G _ h_step_28138 (G2 v β aux_sym_6589 hβ) fun w hw => ?_
    obtain ⟨c', aux_sym_8407, aux_sym_6691⟩ := co w hw _ _ 0 _ (zero_add _) (h_step_2443 w hw) (hn w hw) (aux_sym_10825 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change aux_decl_53 β _ < 1
      rw [← hβ, aux_sym_6589.aux_lem_166, map_mul]
      refine (mul_le_mul_of_nonneg_left (aux_sym_8407 j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← aux_sym_6691]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F aux_sym_7787)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).aux_sym_3679 w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end aux_sym_5167.AuxNs6225.AuxNs9
