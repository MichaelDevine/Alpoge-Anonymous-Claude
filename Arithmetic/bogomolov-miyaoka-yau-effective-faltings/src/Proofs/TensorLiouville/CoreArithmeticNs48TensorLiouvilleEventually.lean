import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open Module CoreArithmeticNs3662 Filter

namespace TensorLiouvilleNs206

theorem tensor_liouville_eventually_lem {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [MatrixLinearNs232 k₀ F₀]
    [∀ i, MatrixLinearNs232 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, Place k₀ F₀ → Place k (F i)} (L : LinearRecurrenceNs64) (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp)
    {Q : ∀ i, Place k (F i)} (hQ : WittSubspaceNs64 U Φ Q) (P : Place k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.suppSumProdDef 0 f := fun h => hf ((L.val_fld_892 k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, mvpoly_poly_submodule_exists_lem_6.ge P 0 f] with i h1 h2 h3
  rw [h3, L.val_fld_892 k (F i)] at h1
  exact hf' (h2.mp h1)

end TensorLiouvilleNs206

open TensorLiouvilleNs206 in
theorem tensor_liouville_eq_lem_210 : IsMatrixLinearEqPred1590 := by
  intro L h_step_hyp_26658 h_step_hyp_58228 h_step_hyp_11368 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_hyp_59918 X₀ X sp hx mvpoly_poly_submodule_exists_lem_6 w
  obtain ⟨hK, h_step_hyp_39958, hg⟩ := h_step_hyp_58228 I U k₀ F₀ k F φ Φ h_step_hyp_59918 X₀ X sp hx mvpoly_poly_submodule_exists_lem_6
  have coeff_ne_zero_of_val_lem : ∀ i, Nonempty (Place k (F i)) := fun i =>
    have := L.val_fld_5518 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : Place k₀ F₀, P.suppSumProdDef (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.val_fld_2362 k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, Place k (F i),
        ∀ᶠ i in U, (Q i).suppSumProdDef (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases mvpoly_poly_submodule_exists_lem_6.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => tensor_liouville_eventually_lem L mvpoly_poly_submodule_exists_lem_6 hQ P
        filter_upwards [hS, h_step_hyp_39958, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.val_fld_892 k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, mvpoly_poly_submodule_exists_lem_6.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [tensor_liouville_eventually_lem_4 U (fun i (Q : Place k (F i)) =>
    Q.suppSumProdDef (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.val_fld_2362 k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, h_mem_hyp_2074⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [MatrixLinearNs232 k K'] (Y : Frame k K'),
      genus k K' = genus k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y h_step_hyp_6388
    obtain ⟨-, h1, h2⟩ := h_step_hyp_11368 k K' Y w (h_step_hyp_6388 ▸ hg2)
    obtain ⟨-, h_step_hyp_10002, h_step_hyp_31778⟩ := h_step_hyp_11368 k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, h_step_hyp_10002 this, h_step_hyp_6388]
    · rw [h2 h, h_step_hyp_31778 h, h_step_hyp_6388]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← h_mem_hyp_2074, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [h_step_hyp_26658 I U k₀ F₀ k F φ Φ h_step_hyp_59918 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (h_mem_hyp_2074 ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (h_step_hyp_11368 k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end Arithmetic2.Parshin.CoreArithmeticNs48
