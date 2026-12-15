module
public import Proofs.AbelianHeights.CorollariesAbelianHeights554

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma prime_spectrum_val_lt_of_prime_lem (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have h_mem_hyp_2074 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h_mem_hyp_2074 Q
  refine ⟨⟨Q, h_eq_hyp_5318.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma ideal_norm_ideal_ne_of_fin_place_lem {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma abelian_heights_lt_of_prime_spectrum_val_lem_8 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (core_arithmetic_eq_lem_15176 : IsPrimeSpectrumPropPred8 w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [core_arithmetic_eq_lem_15176.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < valPrimeSpectrumDef_6 w x := by
    rw [valPrimeSpectrumDef_6, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (ideal_norm_ideal_ne_of_fin_place_lem w) (by omega)

private lemma abelian_heights_le_of_prime_spectrum_val_lem_24 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (core_arithmetic_eq_lem_15176 : IsPrimeSpectrumPropPred8 w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [core_arithmetic_eq_lem_15176.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ valPrimeSpectrumDef_6 w x := by
    rw [valPrimeSpectrumDef_6, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (ideal_norm_ideal_ne_of_fin_place_lem w).le (by omega)

private lemma prod_le_lem_4 {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma abelian_heights_le_of_prod_lem {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have h_prod_mem_hyp_4 : 1 ≤ ∏ i ∈ s.erase k, f i :=
    prod_le_lem_4 fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [mvpoly_poly_tot_deg_le_lem_206] at hsplit
  nlinarith [h k hk]

theorem prime_eq_lem_52 : IsAbelianHeightsEqPred76 := by
  classical
  intro h_eq_hyp_8652 h_step_hyp_40656 h_step_hyp_9082 h_step_hyp_11486 h_step_hyp_29716 h_step_hyp_16950 h_step_hyp_6928 F _ _ W p K hΔ hp h_le_hyp_12504 hK hj h_step_hyp_35954
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := prime_spectrum_val_lt_of_prime_lem F hp
  obtain ⟨v, D, h_ideal_eq_hyp_44⟩ := h_step_hyp_16950 F w
  have h_eq_hyp_8526 : IsNonarchimedean v := h_ideal_eq_hyp_44.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using abelian_heights_lt_of_prime_spectrum_val_lem_8 h_ideal_eq_hyp_44 hp0 hw
  have h_step_hyp_55418 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_eq_hyp_1426 : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have h_ne_hyp_74 := abelian_heights_le_of_prime_spectrum_val_lem_24 h_ideal_eq_hyp_44 (jInv W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos h_step_hyp_55418
    simp only [jInv, map_div₀, map_pow] at h_ne_hyp_74
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at h_ne_hyp_74
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have prop_fld_1748 : 5 ≤ p := by omega
  have matrix_linear_le_lem_796 : ∀ T : SchemesCurvesStruct92 W, addOrderOf T = p →
      1 ≤ v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [h_eq_hyp_8652 _ v _ δ p T h_eq_hyp_8526 h_step_hyp_55418 hp prop_fld_1748 hvp h_eq_hyp_1426 hδ hT]
    exact prod_le_lem_4 fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_6928 F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := h_step_hyp_40656 F W p K w v D e hΔ prop_fld_1748 hK hw h_ideal_eq_hyp_44 he mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_35954 matrix_linear_le_lem_796 hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have h_le_hyp_10326 := le_antisymm hρ (matrix_linear_le_lem_796 T₀ hT₀)
    rw [h_eq_hyp_8652 _ v _ δ p T₀ h_eq_hyp_8526 h_step_hyp_55418 hp prop_fld_1748 hvp h_eq_hyp_1426 hδ hT₀] at h_le_hyp_10326
    intro k hk
    have schemes_curves_mem_lem_272 := abelian_heights_le_of_prod_lem (fun i _ => one_le_pow₀ (le_max_left _ _)) h_le_hyp_10326 hk
    have hmax : max 1 (v (abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp schemes_curves_mem_lem_272
    exact (le_max_right _ _).trans hmax
  have h_eq_hyp_322 : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have val_fld_2864 : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have h_log_le_hyp_390 : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := h_step_hyp_29716 F W p K w v D T₀ hΔ hp h_le_hyp_12504 hK hw h_ideal_eq_hyp_44 h_step_hyp_35954 hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (h_step_hyp_35954 σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have h_step_hyp_61424 : v (abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := h_step_hyp_11486 F W v δ p σ T₀ c h_eq_hyp_8526 hΔ hp prop_fld_1748 hvp hδ hσ.2 hc.symm h_step_hyp_61424
    have hinj : Function.Injective (schemesCurvesDef_452 W σ) := by
      unfold schemesCurvesDef_452
      exact WeierstrassCurve.Affine.Point.map_injective _
    have h_step_hyp_53056 : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (h_eq_hyp_322 _ h0)
      have h_card_hyp_30 : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply val_fld_2864
      apply hinj
      rw [← hc, h_card_hyp_30, map_zero]
    have hsep := h_step_hyp_9082 _ v _ δ p T₀ h_eq_hyp_8526 h_step_hyp_55418 hp prop_fld_1748 hvp h_eq_hyp_1426 hδ hT₀ hint (c ^ 6) 1 h_step_hyp_53056 h_log_le_hyp_390
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h_eq_hyp_322 _ hz)
      push_cast at hd
      have core_arithmetic_eq_lem_23628 : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [core_arithmetic_eq_lem_23628, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h_eq_hyp_322 _ hz)
      push_cast at hd
      have core_arithmetic_eq_lem_23628 : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [core_arithmetic_eq_lem_23628]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end Corollaries
