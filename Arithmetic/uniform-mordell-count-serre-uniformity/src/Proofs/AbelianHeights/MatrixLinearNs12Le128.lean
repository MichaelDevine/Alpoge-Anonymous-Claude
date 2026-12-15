module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

namespace AbelianHeightsNs396

private lemma val_le_lem_128 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma val_eq_of_prime_spectrum_lem_20 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have core_arithmetic_eq_lem_23628 := val_le_lem_128 v 6
  have hp := val_le_lem_128 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' core_arithmetic_eq_lem_23628 le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma val_eq_of_prime_spectrum_lem_28 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have core_arithmetic_eq_lem_23628 := val_le_lem_128 v 6
  have hp := val_le_lem_128 v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using core_arithmetic_eq_lem_23628) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma val_eq_of_prime_spectrum_ideal_lem_10 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (core_arithmetic_eq_lem_15176 : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← core_arithmetic_eq_lem_15176, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

private lemma core_arithmetic_le_lem_6210 (m : ℕ) (h : 5 ≤ m) : 20 ≤ IsAbelianHeightsLePred4 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma prime_spectrum_val_eq_zero_lem_4 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : 20 ≤ p :=
  (core_arithmetic_le_lem_6210 (2 ^ 160) (by norm_num)).trans hp

private lemma abelian_heights_ne_zero_of_val_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : valPrimeSpectrumDef_6 v x = 0 := by
  simp [valPrimeSpectrumDef_6, h]

end AbelianHeightsNs396

open AbelianHeightsNs396 in
theorem abelian_heights_eq_lem_292 : AbelianHeightsNs396 := by
  intro h_step_hyp_62562 h_eq_hyp_2228 h_step_hyp_29716 hAlg h_step_hyp_9402 h_step_hyp_31214 h_step_hyp_27640 hNO F _ _ W p hΔ hp h_finrank_le_hyp_52 IsPolyCoeffNatDegLePred6 hN
  have := Fact.mk hp
  have h_le_hyp_11598 : 20 ≤ p := prime_spectrum_val_eq_zero_lem_4 h_finrank_le_hyp_52
  obtain ⟨h_step_hyp_59630, log_height_le_lem_26⟩ := hNO F W p hΔ hp h_le_hyp_11598 hN
  rcases h_step_hyp_27640 F W p hΔ hp h_finrank_le_hyp_52 IsPolyCoeffNatDegLePred6 hN with h_step_hyp_47216 | zmodDef_48
  · exact Or.inl h_step_hyp_47216
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have h_le_hyp_6414 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have h_step_hyp_11646 : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ valPrimeSpectrumDef_6 v (jInv W) → (3 : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨h_le_hyp_6414 h2, fun v core_arithmetic_eq_lem_15176 hj => log_height_le_lem_26 (by omega) v (by simpa using core_arithmetic_eq_lem_15176) hj⟩
  refine h_step_hyp_31214 F W p k hΔ (by omega) h_step_hyp_11646 h_step_hyp_59630 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩ := zmodDef_48
  set j := algebraMap F L (jInv W) with h_step_hyp_56164
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with h_step_hyp_7710
  have h_witt_ne_zero_hyp : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_witt_ne_zero_hyp)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_23628 => h_step_hyp_29716 F L p hcyc v w core_arithmetic_eq_lem_15176 (val_eq_of_prime_spectrum_lem_20 v p core_arithmetic_eq_lem_23628)
  have h_lt_hyp_4 : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [h_step_hyp_56164, jInv, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have h_step_hyp_30152 : ∀ w, 3 * min 0 (valPrimeSpectrumDef_6 w j) - 144 * valPrimeSpectrumDef_6 w (p : L) +
      (primeSpectrumDef_10 (6 * p) k j w : ℤ) ≤ valPrimeSpectrumDef_6 w φ := by
    intro w
    by_cases hg : primeSpectrumDef_10 (6 * p) k j w = 0
    · simpa [hg] using polynomial_rings_le_of_mvpoly_poly_lem_152 w
    unfold primeSpectrumDef_10 at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨h_step_hyp_16442, hj0⟩ := hc
      have h_eq_hyp_6708 : valPrimeSpectrumDef_6 w (p : L) = 0 := abelian_heights_ne_zero_of_val_lem w _ (val_eq_of_prime_spectrum_lem_20 w p h_step_hyp_16442)
      have artin_galois_exists_of_submodule_matrix_lem : min 0 (valPrimeSpectrumDef_6 w j) = 0 := min_eq_left hj0
      have h_ne_zero_hyp_34 : 0 ≤ valPrimeSpectrumDef_6 w φ := by simpa [artin_galois_exists_of_submodule_matrix_lem, h_eq_hyp_6708] using polynomial_rings_le_of_mvpoly_poly_lem_152 w
      have h_le_hyp_5788 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ valPrimeSpectrumDef_6 w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨h_le_hyp_6414 h2, ?_⟩
        obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hAlg F L).1 w
        have h_val_hyp_182 : v.valuation F ((6 * p : ℕ) : F) = 1 := val_eq_of_prime_spectrum_ideal_lem_10 v w core_arithmetic_eq_lem_15176 _ h_step_hyp_16442
        have he := hunr v w core_arithmetic_eq_lem_15176 h_val_hyp_182
        have h_ne_hyp_74 : 0 ≤ valPrimeSpectrumDef_6 v (jInv W) := by
          have := (hAlg F L).2 v w (jInv W) core_arithmetic_eq_lem_15176
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have h_step_hyp_44362 := (hAlg F L).2 v w W.Δ core_arithmetic_eq_lem_15176
        rw [he, Nat.cast_one, one_mul] at h_step_hyp_44362
        rw [h_step_hyp_44362]
        exact log_height_le_lem_26 (by omega) v (by simpa using h_val_hyp_182) h_ne_hyp_74
      have := h_eq_hyp_2228 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel h_witt_ne_zero_hyp hy
        (val_eq_of_prime_spectrum_lem_28 w p h_step_hyp_16442) (h_lt_hyp_4 ▸ hj0) h_le_hyp_5788 h_ne_zero_hyp_34
      rw [artin_galois_exists_of_submodule_matrix_lem, h_eq_hyp_6708, h_lt_hyp_4]
      simpa using this
    · simp at hg
  have h_eq_hyp_4688 := h_step_hyp_62562 L φ j p (primeSpectrumDef_10 (6 * p) k j) hφ (by omega) h_step_hyp_30152 mvpoly_poly_ideal_exists_lem_42
  have hdesc := h_step_hyp_9402 F L (jInv W) (6 * p) k hunr
  rw [h_step_hyp_56164, witt_subspace_eq_lem_1570] at h_eq_hyp_4688
  exact le_trans hdesc h_eq_hyp_4688

end Arithmetic2.Variants.MatrixLinearNs12
