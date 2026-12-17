import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open NumberField Module IsDedekindDomain

variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

variable (E) in
private def aux_decl_729 (w : FinitePlace E₁) : FinitePlace E :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 E))

variable (E) in
private def auxDef_9655 (w : FinitePlace E₁) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 E) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 E)

private theorem alg_hom_eq_of_place_lem_3 (w : FinitePlace E₁) (x : E) :
    w (algebraMap E E₁ x) = aux_decl_729 E w x ^ auxDef_9655 E w := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.maximalIdeal.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (K := E) (L := E₁)
    (w.maximalIdeal.under (𝓞 E)) w.maximalIdeal x
  have h1 : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w := FinitePlace.mk_maximalIdeal w
  rw [h1] at h
  exact h

private theorem of_place_lem_14 {w : FinitePlace E₁} {v : FinitePlace E} (h : aux_decl_729 E w = v) :
    w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
  subst h
  exact ⟨by simp [aux_decl_729, FinitePlace.maximalIdeal_mk]⟩

private theorem place_eq_lem_10 (v : FinitePlace E) : {w : FinitePlace E₁ | aux_decl_729 E w = v}.Finite := by
  refine Set.Finite.of_finite_image (f := fun w : FinitePlace E₁ => w.maximalIdeal.asIdeal) ?_ ?_
  · refine (IsDedekindDomain.primesOver_finite v.maximalIdeal.asIdeal (𝓞 E₁)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.maximalIdeal.isPrime, of_place_lem_14 hw⟩
  · intro w₁ _ w₂ _ h
    exact (FinitePlace.maximalIdeal_inj w₁ w₂).1 (HeightOneSpectrum.ext h)

private theorem finrank_sum_eq_of_place_lem_5 (v : FinitePlace E) :
    ∑ w ∈ (place_eq_lem_10 (E₁ := E₁) v).toFinset, auxDef_9655 E w = finrank E E₁ := by
  rw [IsFractionRing.finrank_eq (𝓞 E) E (𝓞 E₁) E₁, ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal]
  refine Finset.sum_bij' (fun w hw => ⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, of_place_lem_14
      ((place_eq_lem_10 v).mem_toFinset.1 hw)⟩)
    (fun q _ => FinitePlace.mk ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro w _
    exact Finset.mem_univ _
  · intro q _
    rw [Set.Finite.mem_toFinset]
    show FinitePlace.mk ((FinitePlace.mk _).maximalIdeal.under (𝓞 E)) = v
    rw [FinitePlace.maximalIdeal_mk]
    conv_rhs => rw [← FinitePlace.mk_maximalIdeal v]
    congr 1
    ext1
    exact (q.2.2.over).symm
  · intro w _
    exact FinitePlace.mk_maximalIdeal w
  · intro q _
    ext1
    simp [FinitePlace.maximalIdeal_mk]
  · intro w _
    rfl

private theorem place_finrank_eq_lem_3 (f : FinitePlace E → ℝ) (hf : f.support.Finite) :
    (fun w : FinitePlace E₁ => (auxDef_9655 E w : ℝ) * f (aux_decl_729 E w)).support.Finite ∧
      ∑ᶠ w : FinitePlace E₁, (auxDef_9655 E w : ℝ) * f (aux_decl_729 E w) = finrank E E₁ * ∑ᶠ v, f v := by
  classical
  have hU : (aux_decl_729 E ⁻¹' f.support : Set (FinitePlace E₁)).Finite :=
    hf.preimage' fun v _ => place_eq_lem_10 v
  have hsub : (fun w : FinitePlace E₁ => (auxDef_9655 E w : ℝ) * f (aux_decl_729 E w)).support ⊆ hU.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    exact right_ne_zero_of_mul hw
  refine ⟨hU.subset (by simpa using hsub), ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp),
    ← Finset.sum_fiberwise_of_maps_to (g := aux_decl_729 E) (t := hf.toFinset) (fun w hw => by simpa using hw),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
  have h_step_5932 : hU.toFinset.filter (fun w => aux_decl_729 E w = v) = (place_eq_lem_10 (E₁ := E₁) v).toFinset := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      simpa using aux_sym_6589
  rw [h_step_5932, ← finrank_sum_eq_of_place_lem_5 (E₁ := E₁) v, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(place_eq_lem_10 v).mem_toFinset.1 hw]

open Classical in
private theorem place_finrank_eq_lem_10 (v : InfinitePlace E) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v), (w.mult : ℝ) =
      finrank E E₁ * v.mult := by
  have h_step_10179 : ∀ w : InfinitePlace E₁, w.comap (algebraMap E E₁) = v ↔ w.LiesOver v := by
    intro w
    constructor
    · rintro rfl
      exact ⟨rfl⟩
    · intro h
      exact InfinitePlace.LiesOver.comap_eq w v
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank (L := E₁) v
  set s := Finset.univ.filter (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁) = v)
  have hu : (InfinitePlace.unramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.unramifiedPlacesOver, h_step_10179]
  have hr : (InfinitePlace.ramifiedPlacesOver E₁ v).ncard = (s.filter (fun w => ¬ w.IsUnramified E)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [s, InfinitePlace.ramifiedPlacesOver, h_step_10179]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun w => w.IsUnramified E)]
  have h1 : ∀ w ∈ s.filter (fun w => w.IsUnramified E), (w.mult : ℝ) = v.mult := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← hw.1, hw.2.eq]
  have h2 : ∀ w ∈ s.filter (fun w => ¬ w.IsUnramified E), (w.mult : ℝ) = 2 ∧ v.IsReal := by
    intro w hw
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨?_, hw.1 ▸ (InfinitePlace.isRamified_iff.1 hw.2).2⟩
    have hc := InfinitePlace.not_isReal_iff_isComplex.2 (InfinitePlace.isRamified_iff.1 hw.2).1
    simp [InfinitePlace.mult, hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun w hw => (h2 w hw).1), Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← key, hu, hr]
  by_cases aux_sym_6589 : v.IsReal
  · simp only [InfinitePlace.mult, aux_sym_6589, ↓reduceIte]
    push_cast
    ring
  · have : s.filter (fun w => ¬ w.IsUnramified E) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun w hw => aux_sym_6589 (h2 w hw).2
    rw [this]
    simp

private theorem place_finrank_eq_lem (f : InfinitePlace E → ℝ) :
    ∑ w : InfinitePlace E₁, (w.mult : ℝ) * f (w.comap (algebraMap E E₁)) = finrank E E₁ * ∑ v, (v.mult : ℝ) * f v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace E₁ => w.comap (algebraMap E E₁)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← place_finrank_eq_lem_10 v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2]

private lemma place_sum_eq_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] (g : aux_sym_9762 F → ℝ) (hg : g.support.Finite) :
    ∑ᶠ w, g w = ∑ v : InfinitePlace F, g (.inl v) + ∑ᶠ v : FinitePlace F, g (.inr v) := by
  classical
  have ht : (fun v : FinitePlace F => g (.inr v)).support.Finite :=
    hg.preimage Sum.inr_injective.injOn
  have hs : g.support ⊆ (Finset.univ.disjSum ht.toFinset : Finset (aux_sym_9762 F)) := by
    rintro (v | v) aux_sym_6589
    · simp
    · simpa using aux_sym_6589
  rw [finsum_eq_sum_of_support_subset g hs, Finset.sum_disjSum,
    finsum_eq_sum_of_support_subset _ (s := ht.toFinset) (by simp)]

private lemma of_ring_hom_lem_210 (Q : System) {E E₁ : Type} [Field E] [Field E₁] (ρ : E →+* E₁) (x' : Fin Q.N → E)
    {ν : E₁} (hν : ν ≠ 0)
    (h_step_39156 : Q.aux_sym_4531 (Q.aux_sym_226 ν (ρ ∘ x')) = (fun z => (z.1, Q.aux_sym_226 ν (ρ ∘ z.2))) '' Q.aux_sym_4531 x')
    (v : AbsoluteValue E ℝ) (w : AbsoluteValue E₁ ℝ) (hmono : ∀ y y', v y ≤ v y' → w (ρ y) ≤ w (ρ y')) {c : E}
    (h : Q.AuxNs4698 x' v c) : Q.AuxNs4698 (Q.aux_sym_226 ν (ρ ∘ x')) w (ν * ρ c) := by
  obtain ⟨hc, z, hz, hle⟩ := h
  refine ⟨mul_ne_zero hν ((map_ne_zero ρ).2 hc), (z.1, Q.aux_sym_226 ν (ρ ∘ z.2)), h_step_39156 ▸ ⟨z, hz, rfl⟩, fun p hp => ?_⟩
  simp only [System.aux_sym_226, Function.comp_apply]
  rw [map_mul, map_zpow₀, mul_zpow, map_mul, map_zpow₀ w ν, ← map_zpow₀ ρ]
  exact mul_le_mul_of_nonneg_left (hmono _ _ (hle p hp)) (zpow_nonneg (apply_nonneg w ν) _)

theorem aux_lem_26889 : auxDef_4649 := by
  intro hPL _ aux_sym_9614 _ Q F E _ _ _ _ _ x x' h hQ hM hS
  obtain ⟨aux_sym_2202, h_step_42239, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨a, b, ha, hb, hbf, hsum⟩ := hS
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, ?_⟩
  have h_step_39156 := ((aux_sym_9614 Q E E₁ (algebraMap E E₁) x' ν hQ aux_sym_2202 hν).2.2 h_step_42239).2.1
  rw [hx]
  have h_step_25197 : ∀ w : FinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have h_step_8371 : ∀ w : InfinitePlace E₁, w ν ≠ 0 := fun w => (map_ne_zero w).2 hν
  have aux_sym_8200 := ((hPL E₁).2.2.1 ν hν)
  have h_step_42928 : {w : FinitePlace E₁ | w ν ≠ 1}.Finite :=
    aux_sym_8200.1.preimage (f := Sum.inr) Sum.inr_injective.injOn
  have h_step_42810 : (fun v : FinitePlace E => Real.log (v (b v))).support.Finite :=
    hbf.subset fun v aux_sym_6589 h1 => aux_sym_6589 (by simp [h1])
  obtain ⟨aux_sym_6822, h_step_36914⟩ := place_finrank_eq_lem_3 (E₁ := E₁) _ h_step_42810
  refine ⟨fun w => ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))),
    fun w => ν * algebraMap E E₁ (b (aux_decl_729 E w)), fun w => ?_, fun w => ?_, ?_, ?_⟩
  · refine of_ring_hom_lem_210 Q _ x' hν h_step_39156 _ _ (fun y y' hy => ?_) (ha _)
    show w (algebraMap E E₁ y) ≤ w (algebraMap E E₁ y')
    rwa [← InfinitePlace.comap_apply, ← InfinitePlace.comap_apply]
  · refine of_ring_hom_lem_210 Q _ x' hν h_step_39156 _ _ (fun y y' hy => ?_) (hb _)
    show w _ ≤ w _
    rw [alg_hom_eq_of_place_lem_3, alg_hom_eq_of_place_lem_3]
    exact pow_le_pow_left₀ (apply_nonneg _ _) hy _
  · refine (h_step_42928.union (hbf.preimage' fun v _ => place_eq_lem_10 v)).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hc
    apply hw
    show w (ν * algebraMap E E₁ (b (aux_decl_729 E w))) = 1
    rw [map_mul, alg_hom_eq_of_place_lem_3, hc.1, hc.2, one_pow, one_mul]
  · have hinf : ∑ w : InfinitePlace E₁,
        (w.mult : ℝ) * Real.log (w (ν * algebraMap E E₁ (a (w.comap (algebraMap E E₁))))) =
        ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
          finrank E E₁ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (a v)) := by
      rw [← place_finrank_eq_lem (fun v => Real.log (v (a v))), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, Real.log_mul (h_step_8371 w) ((map_ne_zero w).2 ((map_ne_zero _).2 (ha _).1)), mul_add,
        InfinitePlace.comap_apply]
    have h_step_14175 : (fun w : FinitePlace E₁ => Real.log (w ν)).support.Finite :=
      h_step_42928.subset fun w hw h1 => hw (by simp [h1])
    have hfin : ∑ᶠ w : FinitePlace E₁, Real.log (w (ν * algebraMap E E₁ (b (aux_decl_729 E w)))) =
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) +
          ∑ᶠ w : FinitePlace E₁, (auxDef_9655 E w : ℝ) * Real.log (aux_decl_729 E w (b (aux_decl_729 E w))) := by
      rw [← finsum_add_distrib h_step_14175 aux_sym_6822]
      refine finsum_congr fun w => ?_
      rw [map_mul, alg_hom_eq_of_place_lem_3,
        Real.log_mul (h_step_25197 w) (pow_ne_zero _ ((map_ne_zero _).2 (hb _).1)), Real.log_pow]
    have aux_sym_6647 : ∑ w : InfinitePlace E₁, (w.mult : ℝ) * Real.log (w ν) +
        ∑ᶠ w : FinitePlace E₁, Real.log (w ν) = 0 := by
      rw [← aux_sym_8200.2, place_sum_eq_of_number_field_lem_3 _ (aux_sym_8200.1.subset fun w hw h1 => hw (by simp [h1]))]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      show _ = Real.log (w ν ^ w.mult)
      rw [Real.log_pow]
    rw [hinf, hfin, h_step_36914, ← Module.finrank_mul_finrank F E E₁]
    have hle := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) (finrank E E₁))
    push_cast
    linarith

end aux_sym_5167.aux_sym_7962.Cone
