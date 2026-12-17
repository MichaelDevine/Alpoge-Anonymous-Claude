module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField19

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma lt_of_number_field_prime_lem (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, h_step_30683, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have h_step_26873 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h_step_26873 Q
  refine ⟨⟨Q, h_step_30683.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma ideal_lt_lem {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma alg_hom_lt_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (aux_sym_6589 : numberFieldIdealAlgHomDef w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [aux_sym_6589.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < aux_sym_7900 w x := by
    rw [aux_sym_7900, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (ideal_lt_lem w) (by omega)

private lemma alg_hom_le_of_number_field_lem_4 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (aux_sym_6589 : numberFieldIdealAlgHomDef w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [aux_sym_6589.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ aux_sym_7900 w x := by
    rw [aux_sym_7900, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (ideal_lt_lem w).le (by omega)

private lemma prod_le_of_finset_lem {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma le_of_finset_prod_lem {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (aux_sym_8200 : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have h_step_12352 : 1 ≤ ∏ i ∈ s.erase k, f i :=
    prod_le_of_finset_lem fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [aux_sym_8200] at hsplit
  nlinarith [h k hk]

theorem aux_lem_6625 : auxDef_1011 := by
  classical
  intro h_step_49374 h_step_35923 h_step_7988 h_step_10086 h_step_26262 h_step_14940 h_step_6052 F _ _ W p K hΔ hp h_step_44895 hK hj h_step_31723
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := lt_of_number_field_prime_lem F hp
  obtain ⟨v, D, h_step_50115⟩ := h_step_14940 F w
  have h_step_48820 : IsNonarchimedean v := h_step_50115.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using alg_hom_lt_of_number_field_lem_2 h_step_50115 hp0 hw
  have h_step_49070 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_step_8279 : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have h_step_9721 := alg_hom_le_of_number_field_lem_4 h_step_50115 (aux_sym_4971 W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos h_step_49070
    simp only [aux_sym_4971, map_div₀, map_pow] at h_step_9721
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at h_step_9721
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have aux_sym_8215 : 5 ≤ p := by omega
  have aux_sym_3753 : ∀ T : auxDef_4766 W, addOrderOf T = p →
      1 ≤ v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [h_step_49374 _ v _ δ p T h_step_48820 h_step_49070 hp aux_sym_8215 hvp h_step_8279 hδ hT]
    exact prod_le_of_finset_lem fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, aux_sym_8200⟩ := h_step_6052 F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := h_step_35923 F W p K w v D e hΔ aux_sym_8215 hK hw h_step_50115 he aux_sym_8200 h_step_31723 aux_sym_3753 hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have h_step_36804 := le_antisymm hρ (aux_sym_3753 T₀ hT₀)
    rw [h_step_49374 _ v _ δ p T₀ h_step_48820 h_step_49070 hp aux_sym_8215 hvp h_step_8279 hδ hT₀] at h_step_36804
    intro k hk
    have aux_sym_6640 := le_of_finset_prod_lem (fun i _ => one_le_pow₀ (le_max_left _ _)) h_step_36804 hk
    have hmax : max 1 (v (weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp aux_sym_6640
    exact (le_max_right _ _).trans hmax
  have h_step_2030 : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have aux_sym_4786 : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have h_step_19614 : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := h_step_26262 F W p K w v D T₀ hΔ hp h_step_44895 hK hw h_step_50115 h_step_31723 hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (h_step_31723 σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have h_step_54353 : v (weierstrassDef_48 (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := h_step_10086 F W v δ p σ T₀ c h_step_48820 hΔ hp aux_sym_8215 hvp hδ hσ.2 hc.symm h_step_54353
    have hinj : Function.Injective (aux_sym_5431 W σ) := by
      unfold aux_sym_5431
      exact WeierstrassCurve.Affine.Point.map_injective _
    have h_step_46974 : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (h_step_2030 _ h0)
      have h_step_14040 : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply aux_sym_4786
      apply hinj
      rw [← hc, h_step_14040, map_zero]
    have hsep := h_step_7988 _ v _ δ p T₀ h_step_48820 h_step_49070 hp aux_sym_8215 hvp h_step_8279 hδ hT₀ hint (c ^ 6) 1 h_step_46974 h_step_19614
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h_step_2030 _ hz)
      push_cast at hd
      have aux_sym_10106 : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [aux_sym_10106, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h_step_2030 _ hz)
      push_cast at hd
      have aux_sym_10106 : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [aux_sym_10106]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end AuxNs3019
