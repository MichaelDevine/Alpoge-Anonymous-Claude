import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

open Module AuxNs6291 Filter

namespace FinrankSubmoduleNs18

theorem eventually_ne_lem {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [AuxNs699 k₀ F₀]
    [∀ i, AuxNs699 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)} (L : AuxNs2638) (aux_sym_2720 : aux_sym_2941 U φ Φ sp)
    {Q : ∀ i, aux_sym_9762 k (F i)} (hQ : aux_sym_311 U Φ Q) (P : aux_sym_9762 k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.aux_decl_218 0 f := fun h => hf ((L.aux_sym_1768 k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, aux_sym_2720.ge P 0 f] with i h1 h2 h3
  rw [h3, L.aux_sym_1768 k (F i)] at h1
  exact hf' (h2.mp h1)

end FinrankSubmoduleNs18

open FinrankSubmoduleNs18 in
theorem aux_lem_7074 : auxDef_11298 := by
  intro L h_step_23585 h_step_51528 h_step_9985 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_53029 X₀ X sp hx aux_sym_2720 w
  obtain ⟨hK, h_step_35266, hg⟩ := h_step_51528 I U k₀ F₀ k F φ Φ h_step_53029 X₀ X sp hx aux_sym_2720
  have aux_sym_8036 : ∀ i, Nonempty (aux_sym_9762 k (F i)) := fun i =>
    have := L.fld_2430 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : aux_sym_9762 k₀ F₀, P.aux_decl_218 (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.aux_sym_3971 k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, aux_sym_9762 k (F i),
        ∀ᶠ i in U, (Q i).aux_decl_218 (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases aux_sym_2720.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => eventually_ne_lem L aux_sym_2720 hQ P
        filter_upwards [hS, h_step_35266, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.aux_sym_1768 k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, aux_sym_2720.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [eventually_lem_2 U (fun i (Q : aux_sym_9762 k (F i)) =>
    Q.aux_decl_218 (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.aux_sym_3971 k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, h_step_26873⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [AuxNs699 k K'] (Y : Frame k K'),
      aux_sym_2928 k K' = aux_sym_2928 k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y h_step_5591
    obtain ⟨-, h1, h2⟩ := h_step_9985 k K' Y w (h_step_5591 ▸ hg2)
    obtain ⟨-, h_step_8796, h_step_28028⟩ := h_step_9985 k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, h_step_8796 this, h_step_5591]
    · rw [h2 h, h_step_28028 h, h_step_5591]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← h_step_26873, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [h_step_23585 I U k₀ F₀ k F φ Φ h_step_53029 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (h_step_26873 ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (h_step_9985 k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end aux_sym_5167.AuxNs6225.AuxNs96
