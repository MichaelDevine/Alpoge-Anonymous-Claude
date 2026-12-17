import Proofs.Measure.MeasurableMeasureIntegral42
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic

noncomputable section

open NumberField Module IsDedekindDomain

namespace aux_sym_5167.aux_sym_7962.AuxNs5246

section Infinite

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private lemma alg_hom_comap_iff_of_place_lem_2 (w : InfinitePlace E) (v : InfinitePlace F) :
    w.LiesOver v ↔ w.comap (algebraMap F E) = v := by
  refine ⟨fun _ => InfinitePlace.LiesOver.comap_eq w v, fun h => ?_⟩
  subst h
  exact ⟨rfl⟩

variable [NumberField F] [NumberField E]

private lemma finrank_sum_eq_of_place_lem_4 (v : InfinitePlace F) (s : Finset (InfinitePlace E))
    (hs : ∀ w, w ∈ s ↔ w.comap (algebraMap F E) = v) :
    ∑ w ∈ s, (w.mult : ℝ) = finrank F E * v.mult := by
  classical
  have h := InfinitePlace.sum_inertiaDeg_eq_finrank F E v
  have h_step_10179 : ∀ s : Finset (InfinitePlace E), (∀ w, w ∈ s ↔ w.LiesOver v) →
      ∑ w ∈ s, v.inertiaDeg w = finrank F E := by
    intro s hs
    rw [← h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    rw [Set.mem_toFinset, hs]
    rfl
  have hs' := h_step_10179 s (fun w => by rw [hs, alg_hom_comap_iff_of_place_lem_2])
  have h_step_5457 : ∀ w ∈ s, (w.mult : ℝ) = v.mult * v.inertiaDeg w := by
    intro w hw
    have hw' : w.comap (algebraMap F E) = v := (hs w).1 hw
    have : w.LiesOver v := (alg_hom_comap_iff_of_place_lem_2 w v).2 hw'
    rw [InfinitePlace.inertiaDeg_eq_finrank v w, ← InfinitePlace.mult_mul_finrank v w]
    push_cast
    ring
  rw [Finset.sum_congr rfl h_step_5457, ← Finset.mul_sum, ← Nat.cast_sum, hs']
  ring

private lemma place_finrank_lem_9 (a : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
      finrank F E * ∑ v : InfinitePlace F, v.mult * a v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace E => w.comap (algebraMap F E)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v),
      (w.mult : ℝ) * a (w.comap (algebraMap F E)) = w.mult * a v := by
    intro w hw
    rw [(Finset.mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, finrank_sum_eq_of_place_lem_4 v _ (fun w => by simp),
    mul_assoc]

end Infinite

section Finite

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private def placeDef_21 (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 F))

private def auxDef_9655 (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

private lemma ne_zero_of_place_lem (w : FinitePlace E) : auxDef_9655 (F := F) w ≠ 0 :=
  (mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))).ne'

private lemma alg_hom_eq_of_place_lem_4 (w : FinitePlace E) (x : F) :
    w (algebraMap F E x) = placeDef_21 w x ^ auxDef_9655 (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.maximalIdeal.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (w.maximalIdeal.under (𝓞 F)) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

private lemma iff_of_place_lem_14 (w : FinitePlace E) (v : FinitePlace F) :
    placeDef_21 w = v ↔ w.maximalIdeal.asIdeal ∈ v.maximalIdeal.asIdeal.primesOver (𝓞 E) := by
  rw [placeDef_21, ← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_eq_iff,
    FinitePlace.maximalIdeal_mk, HeightOneSpectrum.ext_iff, HeightOneSpectrum.under_asIdeal]
  refine ⟨fun h => ⟨w.maximalIdeal.isPrime, ⟨h.symm⟩⟩, fun h => h.2.1.symm⟩

private lemma place_eq_lem_5 (v : FinitePlace F) :
    {w : FinitePlace E | placeDef_21 w = v}.Finite := by
  have hinj : Function.Injective fun w : FinitePlace E => w.maximalIdeal.asIdeal :=
    fun _ _ h => FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  refine ((IsDedekindDomain.primesOver_finite v.maximalIdeal.asIdeal (𝓞 E)).preimage hinj.injOn).subset ?_
  intro w hw
  exact (iff_of_place_lem_14 w v).1 hw

private lemma finrank_sum_eq_of_place_lem (v : FinitePlace F) (s : Finset (FinitePlace E))
    (hs : ∀ w, w ∈ s ↔ placeDef_21 w = v) :
    ∑ w ∈ s, auxDef_9655 (F := F) w = finrank F E := by
  have hp : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 E)]
  refine Finset.sum_bij (fun w hw => ⟨w.maximalIdeal.asIdeal, (iff_of_place_lem_14 w v).1 ((hs w).1 hw)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro w₁ _ w₂ _ h
    exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · intro q _
    have hq : q.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp q.2
    let P : HeightOneSpectrum (𝓞 E) := ⟨q.1, q.2.1, hq⟩
    refine ⟨FinitePlace.mk P, (hs _).2 ?_, ?_⟩
    · rw [iff_of_place_lem_14, FinitePlace.maximalIdeal_mk]
      exact q.2
    · ext1
      simp [FinitePlace.maximalIdeal_mk, P]

end Finite

theorem AuxNs2167 : AuxNs2209 := by
  intro F E _ _ _ _ _
  classical
  refine ⟨fun a => place_finrank_lem_9 (F := F) (E := E) a,
    placeDef_21 (F := F) (E := E), fun w a => ?_, fun a ha => ?_⟩
  · rw [alg_hom_eq_of_place_lem_4, pow_le_one_iff_of_nonneg (apply_nonneg _ _) (ne_zero_of_place_lem w)]
  have hsupp : {w : FinitePlace E | w (algebraMap F E (a (placeDef_21 w))) ≠ 1} =
      placeDef_21 (E := E) ⁻¹' {v | v (a v) ≠ 1} := by
    ext w
    simp [alg_hom_eq_of_place_lem_4, pow_eq_one_iff_of_nonneg (apply_nonneg _ _) (ne_zero_of_place_lem w)]
  have hfin : (placeDef_21 (E := E) ⁻¹' {v : FinitePlace F | v (a v) ≠ 1}).Finite :=
    ha.preimage' fun v _ => place_eq_lem_5 v
  refine ⟨hsupp ▸ hfin, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ ?_,
    finsum_eq_sum_of_support_subset (s := ha.toFinset) _ ?_]
  · rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := placeDef_21) (t := ha.toFinset)
      (fun w hw => by simpa using hw)]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    have hs : ∀ w, w ∈ hfin.toFinset.filter (fun w => placeDef_21 w = v) ↔ placeDef_21 w = v := by
      intro w
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (ha.mem_toFinset.1 aux_sym_6589), h⟩⟩
    rw [← finrank_sum_eq_of_place_lem v _ hs, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [alg_hom_eq_of_place_lem_4, Real.log_pow, (hs w).1 hw]
  · intro v aux_sym_6589
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at aux_sym_6589 ⊢
    exact fun h => aux_sym_6589 (by rw [h, Real.log_one])
  · intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_preimage, Set.mem_ofPred_eq] at hw ⊢
    intro h
    apply hw
    rw [alg_hom_eq_of_place_lem_4, h, one_pow, Real.log_one]

end aux_sym_5167.aux_sym_7962.AuxNs5246
