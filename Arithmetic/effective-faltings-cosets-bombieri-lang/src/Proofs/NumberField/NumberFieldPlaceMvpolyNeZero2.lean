module
public import Proofs.NumberField.NumberFieldMvpoly8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14
import Proofs.NumberField.NumberFieldPlaceIdealLe5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5524
open NumberField Height aux_sym_5167.V IsDedekindDomain

private theorem place_finset_ne_zero_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra aux_sym_8036
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi aux_sym_8036))

open Classical in
theorem place_ideal_le_of_number_field_lem_7 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (h_step_6138 : ∀ v, j (a v) ≠ 0)
    (h_step_13812 : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (aux_sym_5717 : InfinitePlace F → ℝ) (h_step_21309 : ∀ v, 1 ≤ aux_sym_5717 v)
    (h_step_52409 : ∀ (v : InfinitePlace F) i, v (y i) ≤ aux_sym_5717 v * v (j (a v)))
    (aux_sym_7932 : FinitePlace F → ℝ) (h_step_50708 : ∀ w, 1 ≤ aux_sym_7932 w) (h_step_25493 : (Function.mulSupport aux_sym_7932).Finite)
    (h_step_33515 : ∀ (w : FinitePlace F) i, w (y i) ≤ aux_sym_7932 w * w (j (b w))) :
    logHeight y ≤
      aux_sym_5267 j u a b + ∑ v, (v.mult : ℝ) * Real.log (aux_sym_5717 v) + ∑ᶠ w, Real.log (aux_sym_7932 w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, aux_sym_9572⟩ := place_finset_ne_zero_of_number_field_lem_2 y
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := place_finset_ne_zero_of_number_field_lem_2 j
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := place_finset_ne_zero_of_number_field_lem_2 fun p : B × κ => u p.1 p.2
  set T := T1 ∪ aux_sym_1183 ∪ aux_sym_6445 ∪ h_step_25493.toFinset with hT
  have h_step_50869 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have h_step_49059 : ∀ w ∉ T, w ∉ aux_sym_1183 := fun w hw h => hw (by simp [hT, h])
  have h_step_33771 : ∀ w ∉ T, w ∉ aux_sym_6445 := fun w hw h => hw (by simp [hT, h])
  have h_step_20417 : ∀ w ∉ T, aux_sym_7932 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have h_step_43186 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => aux_sym_9278 w (h_step_33771 w hw) (b w, t) (hu0 w t)
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have h_step_35239 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have h_step_2402 : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (aux_sym_5717 v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (h_step_6138 v)
    have hK : 0 < aux_sym_5717 v := lt_of_lt_of_le zero_lt_one (h_step_21309 v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (h_step_35239 v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (h_step_52409 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (aux_sym_7932 w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_step_13812 w)
    have hK : 0 < aux_sym_7932 w := lt_of_lt_of_le zero_lt_one (h_step_50708 w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (aux_sym_7932 w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (h_step_2402 w) ?_
      rw [mul_comm]
      exact ciSup_le (h_step_33515 w)
    linarith
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [aux_sym_9572 w (h_step_50869 w hw) i hi]
    · rw [← aux_sym_9572 w (h_step_50869 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have h_step_4240 : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => aux_sym_10464 w (h_step_49059 w hw) _ (h_step_13812 w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra h_step_41654
        exact hw (hout w h_step_41654))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (h_step_35239 v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => h_step_2402 w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (h_step_35239 v) _).ne'),
      Real.log_prod (fun w _ => (h_step_2402 w).ne')]
    simp only [Real.log_pow]
  have hS : aux_sym_5267 j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold aux_sym_5267
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_step_41654
      refine hw ?_
      have := h_step_43186 w h_step_41654
      simp only [hc] at this
      simp only [h_step_4240 w h_step_41654, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (aux_sym_7932 w) = ∑ w ∈ T, Real.log (aux_sym_7932 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_step_41654
      exact hw (by simp only [h_step_20417 w h_step_41654, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_step_41654
      exact hw (h_step_43186 w h_step_41654))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem place_iff_lem_5 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem place_ideal_lt_of_number_field_lem (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.aux_sym_2182 z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold AuxNs3590.aux_sym_2182
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← place_iff_lem_5, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem place_ideal_le_of_number_field_lem_5 (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.aux_sym_2182 z := by
  have h_step_33088 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have h_step_34892 : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [h_step_49849, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have h_step_37115 : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have h_step_52001 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_step_37115.subset fun w hw => h_step_34892 (by
      by_contra h
      exact hw (if_neg h))
  have h_step_24360 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_step_37115.subset fun w hw => h_step_34892 (by
      by_contra h
      refine hw (if_neg fun h_step_5868 => h (hP w h_step_5868)))
  rw [place_ideal_lt_of_number_field_lem]
  refine finsum_le_finsum h_step_24360 h_step_52001 fun w => ?_
  by_cases h_step_5868 : P w
  · rw [if_pos h_step_5868, if_pos (hP w h_step_5868)]
  · rw [if_neg h_step_5868]
    split_ifs
    · exact h_step_33088 w
    · exact le_rfl

end AuxNs3019.AuxNs3294.AuxNs5524
