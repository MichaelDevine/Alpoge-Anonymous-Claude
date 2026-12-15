module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs792
open Finset
open scoped Classical

variable {Ω α γ : Type}

private lemma combinatorics_graph_le_lem_2950 {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  sum_nonneg fun ω _ => hμ.1 ω

private lemma combinatorics_graph_le_lem_2374 {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω

private lemma sum_mem_lem_2128 (μ : CoreArithmeticNs1810 Ω) (E : Ω → Prop) :
    μ.normDef_24 E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [CoreArithmeticNs1810.normDef_24, sum_filter]

private lemma sum_mem_lem_574 (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.normDef_24 E = ∑ w ∈ μ.supp.image W, μ.normDef_24 (fun ω => W ω = w ∧ E ω) := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold CoreArithmeticNs1810.normDef_24
  rw [← sum_fiberwise_of_maps_to mvpoly_poly_coeff_eq_lem_106]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem core_arithmetic_le_lem_3022 (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.IsSumLePred20) (hκ : 0 ≤ κ) (h : κ ≤ μ.normDef_24 fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.IsSumEqPred W).normDef_24 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with h_step_hyp_58940
  set p : γ → ℝ := fun w => μ.normDef_24 fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.normDef_24 fun ω => W ω = w ∧ good ω with ha
  set IsAbsExistsPred156 := μ.supp.image W with h_step_hyp_6472
  have hsum : μ.normDef_24 good = ∑ w ∈ IsAbsExistsPred156, a w := sum_mem_lem_574 μ W good
  have matrix_linear_le_lem_796 : ∑ w ∈ IsAbsExistsPred156, p w = 1 := by
    have := sum_mem_lem_574 μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [CoreArithmeticNs1810.normDef_24] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => combinatorics_graph_le_lem_2950 hμ _
  have hap : ∀ w, a w ≤ p w := fun w => combinatorics_graph_le_lem_2374 hμ fun ω hω => hω.1
  have h_step_hyp_19802 : ∑ w ∈ IsAbsExistsPred156, a w ^ 2 / p w ≤ (μ.IsSumEqPred W).normDef_24 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.IsSumEqPred W).normDef_24 fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, h_step_hyp_58940] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (combinatorics_graph_le_lem_2950 hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have core_arithmetic_prop_lem_2620 : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [sum_mem_lem_2128, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl core_arithmetic_prop_lem_2620]
    have mvpoly_poly_coeff_eq_lem_106 : ∀ ω ∈ μ.supp, W ω ∈ IsAbsExistsPred156 := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to mvpoly_poly_coeff_eq_lem_106]
    refine sum_congr rfl fun w _ => ?_
    have h_step_hyp_26934 : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl h_step_hyp_26934, ← sum_mul]
    have matrix_eq_lem_2288 : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [sum_mem_lem_2128]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [matrix_eq_lem_2288]
    ring
  set S := IsAbsExistsPred156.filter fun w => 0 < p w with hS
  have witt_subspace_eq_zero_lem_174 : ∀ w ∈ IsAbsExistsPred156, w ∉ S → a w = 0 := by
    intro w hw h_step_hyp_60128
    have h_eq_hyp_6708 : p w ≤ 0 := by
      by_contra hc
      exact h_step_hyp_60128 (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans h_eq_hyp_6708) (ha0 w)
  have h_eq_hyp_2060 : ∑ w ∈ IsAbsExistsPred156, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with h_eq_hyp_6708
    · rfl
    · exact witt_subspace_eq_zero_lem_174 w hw (fun h_step_hyp_60128 => h_eq_hyp_6708 (mem_filter.1 h_step_hyp_60128).2)
  have h_sum_le_hyp_136 : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ IsAbsExistsPred156, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (combinatorics_graph_le_lem_2950 hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := matrix_linear_le_lem_796 ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => combinatorics_graph_le_lem_2950 hμ _
  have h_step_hyp_47196 : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans h_eq_hyp_2060).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with h_sum_hyp_216 | h_nonempty_hyp_44
    · simp [h_sum_hyp_216]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) h_nonempty_hyp_44
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ h_step_hyp_47196 2
    _ ≤ _ := hcs.trans (h_sum_le_hyp_136.trans h_step_hyp_19802)

end Corollaries.SumProduct.CoreArithmeticNs792
