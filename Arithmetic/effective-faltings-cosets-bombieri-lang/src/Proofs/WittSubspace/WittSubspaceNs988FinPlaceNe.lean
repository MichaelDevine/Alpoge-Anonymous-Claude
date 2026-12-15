module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs988
open NumberField Arithmetic2.V

private theorem fin_place_ne_zero_lem_12 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi coeff_ne_zero_of_val_lem))

open Classical in
private theorem fin_place_ideal_norm_ideal_exists_lem_6 {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_12 j
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := fin_place_ne_zero_lem_12 fun p : B × κ => u p.1 p.2
  refine (MatrixLinearNs352 ∪ PolynomialRingsNs1402).finite_toSet.subset fun w hw => ?_
  by_contra h_mem_hyp_3222
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h_mem_hyp_3222
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => val_fld_5644 w h_mem_hyp_3222.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [val_fld_6406 w h_mem_hyp_3222.1 _ hj, Real.log_one]

open Classical in
theorem witt_subspace_prop_of_inf_place_fin_place_lem_8 {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (matrixDef_514 : InfinitePlace F → ℝ) (AlgClosureLoc6 : FinitePlace F → ℝ) (h_le_hyp_9416 : (Function.support AlgClosureLoc6).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ matrixDef_514 v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      AlgClosureLoc6 w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    infPlaceFinPlaceDef_4 j u a b ≤ infPlaceFinPlaceDef_4 j' u' a' b' + ∑ v, (v.mult : ℝ) * matrixDef_514 v + ∑ᶠ w, AlgClosureLoc6 w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := fin_place_ideal_norm_ideal_exists_lem_6 j u b hu
  have hg := fin_place_ideal_norm_ideal_exists_lem_6 j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have h_le_hyp_4416 : (Function.support fun w : FinitePlace F => AlgClosureLoc6 w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (h_le_hyp_9416.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((h_le_hyp_4416.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib h_le_hyp_4416 hPs, finsum_add_distrib h_le_hyp_9416 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * matrixDef_514 v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold infPlaceFinPlaceDef_4
  linarith

end Corollaries.LogCotangent.WittSubspaceNs988
