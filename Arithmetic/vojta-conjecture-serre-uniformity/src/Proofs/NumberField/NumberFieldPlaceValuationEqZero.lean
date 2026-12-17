module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_zero_lem_701 (v : HeightOneSpectrum (𝓞 F)) : aux_sym_7900 v (0 : F) = 0 := by
  simp [aux_sym_7900]

private theorem ideal_log_lt_lem_2 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem place_ideal_eq_lem_12 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [aux_sym_7900, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem place_ideal_lem_10 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [place_ideal_eq_lem_12 v hx, log_zpow]
  push_cast
  ring

private theorem place_ideal_lem_5 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(aux_sym_7900 v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_eq_zero_lem_701]
  rw [posLog, place_ideal_lem_10 v hx, max_mul_of_nonneg _ _ (ideal_log_lt_lem_2 v).le, zero_mul,
    max_comm, neg_mul]

private theorem place_sum_lem (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem place_ring_hom_eq_lem (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem place_norm_eq_lem_3 {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem ring_hom_complex_eq_lem_7 {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, place_ring_hom_eq_lem fun w => log (w x), InfinitePlace.apply]

theorem aux_lem_5344 : AuxNs788 := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [aux_eq_zero_lem_701]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v aux_sym_6589 => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [place_ideal_eq_lem_12 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact aux_sym_6589
  · have h := place_norm_eq_lem_3 hx
    rw [place_sum_lem log x, finsum_congr fun v => place_ideal_lem_10 v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, ring_hom_complex_eq_lem_7 hx]
  · rw [NumberField.logHeight₁_eq, place_sum_lem posLog x,
      place_ring_hom_eq_lem fun w => log⁺ (w x), add_comm,
      finsum_congr (place_ideal_lem_5 · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end AuxNs3019
