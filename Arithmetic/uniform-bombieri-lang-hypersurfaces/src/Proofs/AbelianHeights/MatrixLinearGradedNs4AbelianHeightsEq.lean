import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z Filter Topology

theorem abelian_heights_eq_lem_2586 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem abelian_heights_eventually_lem_10 (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, self_mem_nhdsWithin] with z hz h_step_hyp_21172 heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from h_step_hyp_21172)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem abelian_heights_eventually_lem_8 (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have polynomial_rings_eq_lem_2624 : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (abelian_heights_eventually_lem_10 L c).and (polynomial_rings_eq_lem_2624.eventually (abelian_heights_eventually_lem_10 L c))

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

theorem mvpoly_poly_exists_lem_82 : Z.IsIdealPrimeExistsPred30 := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) ∧
      ∀ c : ℂ, convexMeasureDef_152 i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice ∧ Λ.abelianHeightsDef_14 i t ≠ c ∧ Λ.abelianHeightsDef_14 i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, convexMeasureDef_152 i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, convexMeasureDef_152 i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra coeff_ne_zero_of_val_lem
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (convexMeasureDef_152 i - MvPolynomial.C c) - (convexMeasureDef_152 i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : MatrixLinearNs2040) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := abelian_heights_eventually_lem_8 (Λ.core_arithmetic_eq_lem_17920 i) (c' + polynomial_rings_le_lem_2 l / 3)
    obtain ⟨U, hUo, h_mem_hyp_1644, h_step_hyp_29072⟩ := mem_nhdsWithin.mp matrix_linear_eq_of_mvpoly_poly_lem_12
    let ArtinGaloisNs2700 : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice}
    have h_step_hyp_61488 : ArtinGaloisNs2700.Countable := by
      have hL := abelian_heights_eq_lem_2586 (Λ.core_arithmetic_eq_lem_17920 i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, h_step_hyp_23630, htU⟩ := (h_step_hyp_61488.dense_compl ℂ).exists_mem_open hUo ⟨0, h_mem_hyp_1644⟩
    have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => h_step_hyp_23630 (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := h_step_hyp_29072 ⟨htU, matrix_linear_exists_lem_1318⟩
    refine ⟨t, fun γ hγ hmem => h_step_hyp_23630 (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => h_step_hyp_23630 (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [AbelianHeightsNs22.abelianHeightsDef_14] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [AbelianHeightsNs22.abelianHeightsDef_14] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end AbelianHeightsNs446.MatrixLinearNs1640
