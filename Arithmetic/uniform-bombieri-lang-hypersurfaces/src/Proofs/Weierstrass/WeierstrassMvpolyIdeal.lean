import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6063

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z Filter Topology

theorem complex_lem_310 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem aux_lem_19921 (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have aux_sym_398 := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [aux_sym_398, self_mem_nhdsWithin] with z hz h_step_18726 heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from h_step_18726)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem weierstrass_complex_ne_lem (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have aux_sym_4050 : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (aux_lem_19921 L c).and (aux_sym_4050.eventually (aux_lem_19921 L c))

end aux_sym_8266.aux_sym_6392.AuxNs6063

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs6063

theorem aux_lem_8794 : Z.idealComplexFinsetDef := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.aux_sym_7739 i).lattice) ∧
      ∀ c : ℂ, aux_sym_1878 i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.aux_sym_7739 i).lattice ∧ Λ.aux_decl_281 i t ≠ c ∧ Λ.aux_decl_281 i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, aux_sym_1878 i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, aux_sym_1878 i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra aux_sym_8036
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (aux_sym_1878 i - MvPolynomial.C c) - (aux_sym_1878 i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : aux_sym_7951) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm aux_sym_8036))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have aux_sym_398 := weierstrass_complex_ne_lem (Λ.aux_sym_7739 i) (c' + aux_decl_67 l / 3)
    obtain ⟨U, hUo, h_step_20435, h_step_25699⟩ := mem_nhdsWithin.mp aux_sym_398
    let aux_sym_9380 : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.aux_sym_7739 i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.aux_sym_7739 i).lattice}
    have h_step_54407 : aux_sym_9380.Countable := by
      have hL := complex_lem_310 (Λ.aux_sym_7739 i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, h_step_20935, htU⟩ := (h_step_54407.dense_compl ℂ).exists_mem_open hUo ⟨0, h_step_20435⟩
    have aux_sym_9449 : t ≠ 0 := fun h => h_step_20935 (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := h_step_25699 ⟨htU, aux_sym_9449⟩
    refine ⟨t, fun γ hγ hmem => h_step_20935 (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => h_step_20935 (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [AuxNs420.aux_decl_281] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [AuxNs420.aux_decl_281] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end aux_sym_8266.aux_sym_6392
