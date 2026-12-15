module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section WittSubspaceNs1140

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma abelian_heights_eq_lem_828 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x * y) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma val_iff_lem_470 (x : K) (n : ℕ) : valPrimeSpectrumDef_6 w (x ^ n) = n * valPrimeSpectrumDef_6 w x := by
  simp [valPrimeSpectrumDef_6, WithZero.log_pow]

private lemma sum_prod_mem_lem_44 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    valPrimeSpectrumDef_6 w (∏ i ∈ s, f i) = ∑ i ∈ s, valPrimeSpectrumDef_6 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valPrimeSpectrumDef_6]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, abelian_heights_eq_lem_828 w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end WittSubspaceNs1140

private lemma abelian_heights_eq_lem_2240 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

theorem abelian_heights_eq_lem_1538 : IsAbelianHeightsEqPred848 := by
  classical
  intro h_step_hyp_26678 h_eq_hyp_5778 h_step_hyp_20468 h_step_hyp_26900 h_step_hyp_6928 F _ _ W p L hΔ hp hp3 hfin h_step_hyp_49662 hpL hL v core_arithmetic_eq_lem_15176
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, h_step_hyp_30152, hdvd⟩ := h_eq_hyp_5778 F L v
  obtain ⟨E, ⟨h_inj_hyp_298, -⟩, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_6928 F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine h_step_hyp_20468 F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E h_inj_hyp_298]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    h_step_hyp_26900 L (W.baseChange L) p (T u) h_witt_ne_zero_hyp hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = abelianHeightsDef_502 (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have h_prod_mem_hyp_42 : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : abelianHeightsDef_502 _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact h_step_hyp_26678 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using mvpoly_poly_tot_deg_le_lem_206
  have h_lt_hyp_894 (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * valPrimeSpectrumDef_6 v (p : F)) +
      ∑ u ∈ univ.erase 0, valPrimeSpectrumDef_6 w (ρ u) = 0 := by
    have := congrArg (valPrimeSpectrumDef_6 w) h_prod_mem_hyp_42
    have h_eq_hyp_6708 : valPrimeSpectrumDef_6 w (p : L) = e * valPrimeSpectrumDef_6 v (p : F) := by
      rw [← h_step_hyp_30152, map_natCast]
    rw [abelian_heights_eq_lem_828 w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 h_lt_hyp_894),
      val_iff_lem_470, sum_prod_mem_lem_44 w _ _ h_lt_hyp_894, h_eq_hyp_6708] at this
    simpa [Nat.cast_sub hp.one_le, valPrimeSpectrumDef_6] using this
  have hj : valPrimeSpectrumDef_6 w (jInv (W.baseChange L)) = e * valPrimeSpectrumDef_6 v (jInv W) := by
    rw [abelian_heights_eq_lem_2240, h_step_hyp_30152]
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd h_step_hyp_49662))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    h_step_hyp_57490.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have h_step_hyp_29518 : valPrimeSpectrumDef_6 w (jInv (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) core_arithmetic_eq_lem_15176
  by_cases h_step_hyp_47216 : ∃ u ∈ univ.erase 0, ¬ valPrimeSpectrumDef_6 w (ρ u) ≤ (p - 1) * (e * valPrimeSpectrumDef_6 v (jInv W))
  · obtain ⟨u, hu, hlt⟩ := h_step_hyp_47216
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 h_step_hyp_29518
    rw [← hρ, hj] at h
    have log_height_le_lem_26 : (p : ℤ) ∣ (p - 1) * (e * valPrimeSpectrumDef_6 v (jInv W)) :=
      ⟨-valPrimeSpectrumDef_6 w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases h_step_hyp_57490.dvd_or_dvd log_height_le_lem_26 with h1 | h2
    · exact absurd h1 hpp
    · exact (h_step_hyp_57490.dvd_or_dvd h2).resolve_left hpe
  · push Not at h_step_hyp_47216
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ h_step_hyp_47216
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end Corollaries
