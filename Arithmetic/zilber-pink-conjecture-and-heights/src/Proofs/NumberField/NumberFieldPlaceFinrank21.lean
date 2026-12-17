import Proofs.NumberField.NumberFieldPlaceMvpoly21

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField IsDedekindDomain Module

namespace AuxNs4785

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def aux_decl_953 (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def aux_decl_729 (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (aux_decl_953 K w)

variable (K) in
def auxDef_6629 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance h_step_17636 (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (aux_decl_953 K w).asIdeal := ⟨rfl⟩

theorem lt_of_place_lem_15 (w : FinitePlace L) : 0 < auxDef_6629 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem alg_hom_eq_of_place_lem_2 (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = aux_decl_729 K w x ^ auxDef_6629 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (aux_decl_953 K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem iff_of_place_lem_25 (w : FinitePlace L) (v : FinitePlace K) :
    aux_decl_729 K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [aux_decl_729, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold aux_decl_729
    congr 1
    ext1
    exact h

theorem place_ideal_eq_lem_7 (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | aux_decl_729 K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((iff_of_place_lem_25 w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change aux_decl_729 K _ = v
      rw [iff_of_place_lem_25, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem place_eq_lem_3 (v : FinitePlace K) : {w : FinitePlace L | aux_decl_729 K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset (place_ideal_eq_lem_7 v).mapsTo.image_subset)
    (place_ideal_eq_lem_7 v).injOn

theorem finrank_sum_eq_of_place_lem_2 (v : FinitePlace K) :
    ∑ w ∈ (place_eq_lem_3 (L := L) v).toFinset, auxDef_6629 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := auxDef_6629 K) (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (place_ideal_eq_lem_7 v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem alg_hom_comap_iff_of_place_lem_3 (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem sum_lem_76 {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c = s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem place_finrank_eq_lem_4 (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) = finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact alg_hom_comap_iff_of_place_lem_3 w v
  have h_step_5122 : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_step_5122, finsum_mem_congr rfl hunr,
    sum_lem_76, sum_lem_76]
  rcases v.isReal_or_isComplex with aux_sym_6589 | aux_sym_6589
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [aux_sym_6589.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 aux_sym_6589
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, aux_sym_6589.mult_eq_two, hk]
    simp

theorem place_finrank_lem (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), place_finrank_eq_lem_4]
  ring

end AuxNs4785

open AuxNs4785 in
theorem aux_lem_445 : AuxNs4785 := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_step_7012 : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨aux_decl_729 K, auxDef_6629 K, fun W => ⟨lt_of_place_lem_15 W, alg_hom_eq_of_place_lem_2 W⟩, fun w => ?_⟩, fun f => ?_⟩
  · classical
    refine ⟨(place_eq_lem_3 (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [finrank_sum_eq_of_place_lem_2, h_step_7012]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [place_finrank_lem, ← mul_assoc, ← Nat.cast_mul, h_step_7012]

end aux_sym_5167.AuxNs108
