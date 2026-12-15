module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Arithmetic2.V

private theorem fin_place_ne_zero_lem_12 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi coeff_ne_zero_of_val_lem))

theorem witt_subspace_prop_of_inf_place_fin_place_lem_26 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (h_ne_hyp_46 : ∀ v, j (a v) ≠ 0) (h_step_hyp_15650 : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (matrixDef_514 : InfinitePlace F → ℝ)
    (h_le_hyp_5936 : ∀ v, 1 ≤ matrixDef_514 v) (h_le_hyp_14488 : ∀ (v : InfinitePlace F) i, v (y i) ≤ matrixDef_514 v * v (j (a v)))
    (AlgClosureLoc6 : FinitePlace F → ℝ) (h_le_hyp_14020 : ∀ w, 1 ≤ AlgClosureLoc6 w) (h_fin_place_log_eq_hyp_10 : (Function.mulSupport AlgClosureLoc6).Finite)
    (h_le_hyp_9416 : ∀ (w : FinitePlace F) i, w (y i) ≤ AlgClosureLoc6 w * w (j (b w))) :
    logHeight y ≤
      infPlaceFinPlaceDef_4 j u a b + ∑ v, (v.mult : ℝ) * Real.log (matrixDef_514 v) + ∑ᶠ w, Real.log (AlgClosureLoc6 w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, val_fld_5822⟩ := fin_place_ne_zero_lem_12 y
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_12 j
  set T := T1 ∪ MatrixLinearNs352 ∪ h_fin_place_log_eq_hyp_10.toFinset with hT
  have h_le_hyp_14072 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have h_step_hyp_55402 : ∀ w ∉ T, w ∉ MatrixLinearNs352 := fun w hw h => hw (by simp [hT, h])
  have h_step_hyp_38248 : ∀ w ∉ T, AlgClosureLoc6 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have h_step_hyp_39922 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have h_step_hyp_2796 : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (matrixDef_514 v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (h_ne_hyp_46 v)
    have hK : 0 < matrixDef_514 v := lt_of_lt_of_le zero_lt_one (h_le_hyp_5936 v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (h_step_hyp_39922 v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (h_le_hyp_14488 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (AlgClosureLoc6 w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_step_hyp_15650 w)
    have hK : 0 < AlgClosureLoc6 w := lt_of_lt_of_le zero_lt_one (h_le_hyp_14020 w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (h_step_hyp_2796 w) ?_
    rw [mul_comm]
    exact ciSup_le (h_le_hyp_9416 w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [val_fld_5822 w (h_le_hyp_14072 w hw) i hi]
    · rw [← val_fld_5822 w (h_le_hyp_14072 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have h_step_hyp_4832 : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => val_fld_6406 w (h_step_hyp_55402 w hw) _ (h_step_hyp_15650 w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra h_mem_hyp_3222
        exact hw (hout w h_mem_hyp_3222))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (h_step_hyp_39922 v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => h_step_hyp_2796 w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (h_step_hyp_39922 v) _).ne'),
      Real.log_prod (fun w _ => (h_step_hyp_2796 w).ne')]
    simp only [Real.log_pow]
  have hS : infPlaceFinPlaceDef_4 j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [infPlaceFinPlaceDef_4, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (by simp only [h_step_hyp_4832 w h_mem_hyp_3222, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (AlgClosureLoc6 w) = ∑ w ∈ T, Real.log (AlgClosureLoc6 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (by simp only [h_step_hyp_38248 w h_mem_hyp_3222, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
