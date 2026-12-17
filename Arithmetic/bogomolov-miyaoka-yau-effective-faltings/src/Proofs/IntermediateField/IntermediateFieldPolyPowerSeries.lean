import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs2386

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

variable (Ω) in
noncomputable def aux_sym_1281 (φ : F →+* PowerSeries F) : Subring (PowerSeries F) :=
  Subring.closure (Set.range (PowerSeries.map (algebraMap Ω F)) ∪ Set.range φ)

theorem mem_of_power_series_ring_hom_lem {K : Type} [Field K] {ι : PowerSeries F →+* K} (hι : Function.Injective ι)
    {E : Subfield K} {ψ : F →+* PowerSeries F}
    (h_step_54887 : ∀ p, ι (PowerSeries.map (algebraMap Ω F) p) ∈ E) (hψ : ∀ f, ι (ψ f) ∈ E) {g : PowerSeries F}
    (hg : ∃ u ∈ aux_sym_1281 Ω ψ, ∃ v ∈ aux_sym_1281 Ω ψ, v ≠ 0 ∧ g * v = u) : ι g ∈ E := by
  obtain ⟨u, hu, v, aux_sym_6589, aux_sym_10642, huv⟩ := hg
  have hle : aux_sym_1281 Ω ψ ≤ E.toSubring.comap ι :=
    Subring.closure_le.mpr (Set.union_subset (Set.range_subset_iff.mpr h_step_54887)
      (Set.range_subset_iff.mpr hψ))
  have h_step_29790 : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr aux_sym_10642
  have : ι g = ι u / ι v := by rw [eq_div_iff h_step_29790, ← map_mul, huv]
  rw [this]
  exact E.div_mem (hle hu) (hle aux_sym_6589)

theorem power_series_alg_hom_ne_zero_of_poly_lem {x : F} (hx : Transcendental Ω x) {p : Polynomial (PowerSeries Ω)}
    (hp : p ≠ 0) : p.eval₂ (PowerSeries.map (algebraMap Ω F)) (PowerSeries.C x) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.ext fun k => by simp [h k])
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (p.coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (PowerSeries.ext fun n => by simp [h n])
  let q : Polynomial Ω := ∑ i ∈ p.support, Polynomial.monomial i (PowerSeries.coeff n (p.coeff i))
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    exact hn (by simpa [hk] using this)
  intro h
  apply hx
  refine ⟨q, hq, ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
  simp only [q, map_sum, Polynomial.aeval_monomial]
  simpa [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this

theorem power_series_eq_of_ring_hom_alg_hom_lem [Algebra ℂ Ω] (aux_sym_9950 : Ω →+* PowerSeries Ω) (aux_sym_10123 : F →+* PowerSeries F)
    (hd : ∀ c, aux_sym_10123 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (aux_sym_9950 c))
    (hC : ∀ z : ℂ, aux_sym_9950 (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z))
    (x : F) (hx : Transcendental Ω x)
    (h1 : ∀ f, ∃ u ∈ aux_sym_1281 Ω (PowerSeries.C (R := F)), ∃ v ∈ aux_sym_1281 Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ aux_sym_10123 f * v = u)
    (h2 : ∀ f, ∃ u ∈ aux_sym_1281 Ω aux_sym_10123, ∃ v ∈ aux_sym_1281 Ω aux_sym_10123, v ≠ 0 ∧ PowerSeries.C f * v = u) :
    ∀ μ ∈ aux_sym_3255 Ω F, aux_sym_9950 μ = PowerSeries.C μ := by
  classical
  intro μ hμ
  let L := FractionRing (PowerSeries Ω)
  let K := AlgebraicClosure (FractionRing (PowerSeries F))
  let ι : PowerSeries F →+* K :=
    (algebraMap (FractionRing (PowerSeries F)) K).comp (algebraMap (PowerSeries F) _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (PowerSeries F)) K).injective.comp
    (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F)))
  let φ : PowerSeries Ω →+* PowerSeries F := PowerSeries.map (algebraMap Ω F)
  have hφ : Function.Injective φ := PowerSeries.map_injective _ (algebraMap Ω F).injective
  let _ : Algebra L K := (IsFractionRing.lift (A := PowerSeries Ω) (K := L) (g := ι.comp φ)
    (hι.comp hφ)).toAlgebra
  have hLK : ∀ p, algebraMap L K (algebraMap (PowerSeries Ω) L p) = ι (φ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let Ω'' := algebraicClosure L K
  have _ : IsAlgClosed Ω'' := IsAlgClosure.isAlgClosed L
  let ρ : PowerSeries Ω →+* Ω'' := (algebraMap L Ω'').comp (algebraMap _ L)
  have hρ : Function.Injective ρ := (algebraMap L Ω'').injective.comp
    (IsFractionRing.injective (PowerSeries Ω) L)
  have h_step_19964 : ∀ p, (ρ p : K) = ι (φ p) := hLK
  let _ : Algebra ℂ Ω'' := (ρ.comp ((PowerSeries.C (R := Ω)).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] Ω'' := { ρ.comp PowerSeries.C with commutes' := fun _ => rfl }
  let e : Ω →ₐ[ℂ] Ω'' := { ρ.comp aux_sym_9950 with
    commutes' := fun z => by
      change ρ (aux_sym_9950 (algebraMap ℂ Ω z)) = ρ (PowerSeries.C (algebraMap ℂ Ω z))
      rw [hC] }
  have key : ∀ (ψ : F →+* PowerSeries F) (g : PowerSeries F),
      (∃ u ∈ aux_sym_1281 Ω ψ, ∃ v ∈ aux_sym_1281 Ω ψ, v ≠ 0 ∧ g * v = u) →
      ι g ∈ IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ)) := fun ψ g hg =>
    mem_of_power_series_ring_hom_lem (E := (IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ))).toSubfield) hι
      (fun p => by rw [← h_step_19964]; exact IntermediateField.algebraMap_mem _ (ρ p))
      (fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩) hg
  let h_step_24700 := IntermediateField.adjoin Ω'' (Set.range (ι.comp (PowerSeries.C (R := F))))
  let j : F →+* h_step_24700 := (ι.comp PowerSeries.C).codRestrict h_step_24700
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* h_step_24700 := (ι.comp aux_sym_10123).codRestrict h_step_24700 fun f => key PowerSeries.C (aux_sym_10123 f) (h1 f)
  have aux_sym_2646 : Transcendental Ω'' (j x) := by
    have t1 : Transcendental L (ι (PowerSeries.C x)) := by
      rintro ⟨p, hp, hpx⟩
      have hq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries Ω))
        (algebraMap L K) p hpx
      have hcomp : (algebraMap L K).comp (algebraMap (PowerSeries Ω) L) = ι.comp φ :=
        RingHom.ext hLK
      rw [hcomp, ← Polynomial.hom_eval₂] at hq
      exact power_series_alg_hom_ne_zero_of_poly_lem hx (mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp)
        (hι (hq.trans (map_zero ι).symm))
    have t2 : Transcendental Ω'' (ι (PowerSeries.C x)) :=
      (Algebra.IsAlgebraic.transcendental_iff L Ω'').mp t1
    exact (transcendental_algebraMap_iff (A := K) (algebraMap h_step_24700 K).injective).mp t2
  have hj : AuxNs5990 i.toRingHom j := by
    refine ⟨fun a => ?_, ?_, ⟨x, aux_sym_2646⟩⟩
    · apply Subtype.ext
      change ι (PowerSeries.C (algebraMap Ω F a)) = (ρ (PowerSeries.C a) : K)
      rw [h_step_19964, PowerSeries.map_C]
    · apply IntermediateField.lift_injective h_step_24700
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
  have aux_sym_10436 : IntermediateField.adjoin Ω'' (Set.range j') = ⊤ := by
    apply IntermediateField.lift_injective h_step_24700
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => (j' f).2)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => ?_)
      exact key aux_sym_10123 _ (h2 f)
  have hj' : AuxNs5990 e.toRingHom j' := by
    refine ⟨fun a => ?_, aux_sym_10436, ?_⟩
    · apply Subtype.ext
      change ι (aux_sym_10123 (algebraMap Ω F a)) = (ρ (aux_sym_9950 a) : K)
      rw [h_step_19964, hd]
    · by_contra aux_sym_8036
      push Not at aux_sym_8036
      have _ : Algebra.IsAlgebraic Ω'' (IntermediateField.adjoin Ω'' (Set.range j')) :=
        IntermediateField.isAlgebraic_adjoin fun _ ⟨f, hf⟩ => hf ▸
          (not_not.mp (aux_sym_8036 f)).isIntegral
      have hmem : j x ∈ IntermediateField.adjoin Ω'' (Set.range j') := aux_sym_10436 ▸ trivial
      exact aux_sym_2646 (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨j x, hmem⟩ : IntermediateField.adjoin Ω'' (Set.range j'))))
  have := hμ Ω'' h_step_24700 i e j j' hj hj'
  exact (hρ this).symm

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs2386
