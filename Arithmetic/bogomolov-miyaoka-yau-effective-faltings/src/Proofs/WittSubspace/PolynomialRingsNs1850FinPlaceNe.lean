module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly616
public import Proofs.WittSubspace.VAbelianHeights608
import Proofs.WittSubspace.GeneratedCotangentIdealNormIdeal

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1850
open NumberField Height Arithmetic2.V IsDedekindDomain

private theorem fin_place_ne_zero_lem_12 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi coeff_ne_zero_of_val_lem))

open Classical in
theorem witt_subspace_prop_of_inf_place_fin_place_lem_34 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (h_ne_hyp_46 : ∀ v, j (a v) ≠ 0)
    (h_step_hyp_15650 : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (matrixDef_514 : InfinitePlace F → ℝ) (h_le_hyp_5936 : ∀ v, 1 ≤ matrixDef_514 v)
    (h_le_hyp_14488 : ∀ (v : InfinitePlace F) i, v (y i) ≤ matrixDef_514 v * v (j (a v)))
    (AlgClosureLoc6 : FinitePlace F → ℝ) (h_le_hyp_14020 : ∀ w, 1 ≤ AlgClosureLoc6 w) (h_fin_place_log_eq_hyp_10 : (Function.mulSupport AlgClosureLoc6).Finite)
    (h_le_hyp_9416 : ∀ (w : FinitePlace F) i, w (y i) ≤ AlgClosureLoc6 w * w (j (b w))) :
    logHeight y ≤
      infPlaceFinPlaceDef_4 j u a b + ∑ v, (v.mult : ℝ) * Real.log (matrixDef_514 v) + ∑ᶠ w, Real.log (AlgClosureLoc6 w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, val_fld_5822⟩ := fin_place_ne_zero_lem_12 y
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_12 j
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := fin_place_ne_zero_lem_12 fun p : B × κ => u p.1 p.2
  set T := T1 ∪ MatrixLinearNs352 ∪ PolynomialRingsNs1402 ∪ h_fin_place_log_eq_hyp_10.toFinset with hT
  have h_le_hyp_14072 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have h_step_hyp_55402 : ∀ w ∉ T, w ∉ MatrixLinearNs352 := fun w hw h => hw (by simp [hT, h])
  have h_step_hyp_38248 : ∀ w ∉ T, w ∉ PolynomialRingsNs1402 := fun w hw h => hw (by simp [hT, h])
  have h_step_hyp_23054 : ∀ w ∉ T, AlgClosureLoc6 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have h_step_hyp_48800 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => val_fld_5644 w (h_step_hyp_38248 w hw) (b w, t) (hu0 w t)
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
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (AlgClosureLoc6 w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_step_hyp_15650 w)
    have hK : 0 < AlgClosureLoc6 w := lt_of_lt_of_le zero_lt_one (h_le_hyp_14020 w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (AlgClosureLoc6 w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (h_step_hyp_2796 w) ?_
      rw [mul_comm]
      exact ciSup_le (h_le_hyp_9416 w)
    linarith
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold infPlaceFinPlaceDef_4
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      refine hw ?_
      have := h_step_hyp_48800 w h_mem_hyp_3222
      simp only [hc] at this
      simp only [h_step_hyp_4832 w h_mem_hyp_3222, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (AlgClosureLoc6 w) = ∑ w ∈ T, Real.log (AlgClosureLoc6 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (by simp only [h_step_hyp_23054 w h_mem_hyp_3222, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (h_step_hyp_48800 w h_mem_hyp_3222))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem fin_place_val_iff_of_prime_spectrum_lem_4 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem fin_place_ideal_norm_exists_of_sum_lem_2 (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← fin_place_val_iff_of_prime_spectrum_lem_4, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem fin_place_ideal_norm_le_of_sum_lem (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
  have h_log_le_hyp_632 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have h_eq_hyp_6070 : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [h_coeff_ne_hyp, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have h_fin_place_abs_lt_hyp : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have h_fin_place_supp_eq_hyp_6 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_fin_place_abs_lt_hyp.subset fun w hw => h_eq_hyp_6070 (by
      by_contra h
      exact hw (if_neg h))
  have h_fin_place_supp_eq_hyp : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_fin_place_abs_lt_hyp.subset fun w hw => h_eq_hyp_6070 (by
      by_contra h
      refine hw (if_neg fun h_eq_hyp_998 => h (hP w h_eq_hyp_998)))
  rw [fin_place_ideal_norm_exists_of_sum_lem_2]
  refine finsum_le_finsum h_fin_place_supp_eq_hyp h_fin_place_supp_eq_hyp_6 fun w => ?_
  by_cases h_eq_hyp_998 : P w
  · rw [if_pos h_eq_hyp_998, if_pos (hP w h_eq_hyp_998)]
  · rw [if_neg h_eq_hyp_998]
    split_ifs
    · exact h_log_le_hyp_632 w
    · exact le_rfl

end Corollaries.LogCotangent.PolynomialRingsNs1850
