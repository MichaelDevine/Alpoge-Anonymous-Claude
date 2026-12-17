module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5603
open NumberField aux_sym_5167.V

private theorem place_finset_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra aux_sym_8036
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi aux_sym_8036))

open Classical in
private theorem place_ideal_ne_of_number_field_lem_2 {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := place_finset_ne_zero_of_number_field_lem_2 j
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := place_finset_ne_zero_of_number_field_lem_2 fun p : B × κ => u p.1 p.2
  refine (aux_sym_1183 ∪ aux_sym_6445).finite_toSet.subset fun w hw => ?_
  by_contra h_step_41654
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h_step_41654
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => aux_sym_9278 w h_step_41654.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [aux_sym_10464 w h_step_41654.1 _ hj, Real.log_one]

open Classical in
theorem place_ideal_le_of_number_field_lem_3 {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (aux_sym_5717 : InfinitePlace F → ℝ) (aux_sym_7932 : FinitePlace F → ℝ) (h_step_33515 : (Function.support aux_sym_7932).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ aux_sym_5717 v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      aux_sym_7932 w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    aux_sym_5267 j u a b ≤ aux_sym_5267 j' u' a' b' + ∑ v, (v.mult : ℝ) * aux_sym_5717 v + ∑ᶠ w, aux_sym_7932 w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := place_ideal_ne_of_number_field_lem_2 j u b hu
  have hg := place_ideal_ne_of_number_field_lem_2 j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have h_step_16155 : (Function.support fun w : FinitePlace F => aux_sym_7932 w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (h_step_33515.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((h_step_16155.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib h_step_16155 hPs, finsum_add_distrib h_step_33515 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * aux_sym_5717 v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold aux_sym_5267
  linarith

end AuxNs3019.AuxNs3294.AuxNs5603
