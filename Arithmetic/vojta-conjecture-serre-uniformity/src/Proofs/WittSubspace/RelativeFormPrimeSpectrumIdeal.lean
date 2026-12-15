import Proofs.WittSubspace.RelativeFormDefsCoeff90

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField IsDedekindDomain Module

namespace WittSubspaceNs834

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def primeSpectrumIdealPrimeSpectrumDef_12 (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def artin_galois_eq_lem_5252 (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (primeSpectrumIdealPrimeSpectrumDef_12 K w)

variable (K) in
def wittSubspaceDef_518 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance h_step_hyp_19932 (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (primeSpectrumIdealPrimeSpectrumDef_12 K w).asIdeal := ⟨rfl⟩

theorem fin_place_ideal_lt_lem_2 (w : FinitePlace L) : 0 < wittSubspaceDef_518 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem witt_subspace_eq_of_fin_place_lem_20 (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = artin_galois_eq_lem_5252 K w x ^ wittSubspaceDef_518 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (primeSpectrumIdealPrimeSpectrumDef_12 K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem ideal_iff_of_fin_place_lem_14 (w : FinitePlace L) (v : FinitePlace K) :
    artin_galois_eq_lem_5252 K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [artin_galois_eq_lem_5252, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold artin_galois_eq_lem_5252
    congr 1
    ext1
    exact h

theorem fin_place_ideal_abs_eq_lem (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | artin_galois_eq_lem_5252 K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((ideal_iff_of_fin_place_lem_14 w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change artin_galois_eq_lem_5252 K _ = v
      rw [ideal_iff_of_fin_place_lem_14, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem fin_place_abs_sum_mem_lem (v : FinitePlace K) : {w : FinitePlace L | artin_galois_eq_lem_5252 K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset (fin_place_ideal_abs_eq_lem v).mapsTo.image_subset)
    (fin_place_ideal_abs_eq_lem v).injOn

theorem sum_mem_of_fin_place_lem_4 (v : FinitePlace K) :
    ∑ w ∈ (fin_place_abs_sum_mem_lem (L := L) v).toFinset, wittSubspaceDef_518 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := wittSubspaceDef_518 K) (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (fin_place_ideal_abs_eq_lem v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem witt_subspace_iff_of_inf_place_lem_4 (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem inf_place_finrank_ncard_mem_lem {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c = s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem inf_place_finrank_sum_eq_lem_2 (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) = finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact witt_subspace_iff_of_inf_place_lem_4 w v
  have h_sum_eq_zero_hyp : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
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
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl h_sum_eq_zero_hyp, finsum_mem_congr rfl hunr,
    inf_place_finrank_ncard_mem_lem, inf_place_finrank_ncard_mem_lem]
  rcases v.isReal_or_isComplex with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [core_arithmetic_eq_lem_15176.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 core_arithmetic_eq_lem_15176
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, core_arithmetic_eq_lem_15176.mult_eq_two, hk]
    simp

theorem inf_place_prop_of_finrank_lem (f : InfinitePlace K → ℝ) :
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
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), inf_place_finrank_sum_eq_lem_2]
  ring

end WittSubspaceNs834

open WittSubspaceNs834 in
theorem witt_subspace_eq_lem_36 : WittSubspaceNs834 := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have h_finrank_hyp_4 : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨artin_galois_eq_lem_5252 K, wittSubspaceDef_518 K, fun W => ⟨fin_place_ideal_lt_lem_2 W, witt_subspace_eq_of_fin_place_lem_20 W⟩, fun w => ?_⟩, fun f => ?_⟩
  · classical
    refine ⟨(fin_place_abs_sum_mem_lem (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_mem_of_fin_place_lem_4, h_finrank_hyp_4]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [inf_place_prop_of_finrank_lem, ← mul_assoc, ← Nat.cast_mul, h_finrank_hyp_4]

end Arithmetic2.RelativeForm
