module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

namespace Corollaries.AbelianHeightsLiftNs

open Corollaries AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical


section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F]

theorem val_ne_zero_of_prime_spectrum_lem_6 (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    w.valuation F z ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hz

theorem val_iff_of_prime_spectrum_lem_24 (w : HeightOneSpectrum (𝓞 F)) (z : F) :
    valPrimeSpectrumDef_6 w z < 0 ↔ 1 < w.valuation F z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [valPrimeSpectrumDef_6]
  · have h0 := val_ne_zero_of_prime_spectrum_lem_6 w hz
    rw [valPrimeSpectrumDef_6, neg_lt_zero, WithZero.lt_log_iff_exp_lt h0, WithZero.exp_zero]

theorem val_iff_lem_368 (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    0 < valPrimeSpectrumDef_6 w z ↔ w.valuation F z < 1 := by
  have h0 := val_ne_zero_of_prime_spectrum_lem_6 w hz
  rw [valPrimeSpectrumDef_6, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]

theorem abelian_heights_eq_lem_828 (w : HeightOneSpectrum (𝓞 F)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    valPrimeSpectrumDef_6 w (a * b) = valPrimeSpectrumDef_6 w a + valPrimeSpectrumDef_6 w b := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul (val_ne_zero_of_prime_spectrum_lem_6 w ha) (val_ne_zero_of_prime_spectrum_lem_6 w hb)]
  ring

theorem val_le_lem_128 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := (map_natCast _ n).symm
  rw [this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem abelian_heights_le_lem_142 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ valPrimeSpectrumDef_6 w (n : F) := by
  rcases eq_or_ne (w.valuation F (n : F)) 0 with h | h
  · simp [valPrimeSpectrumDef_6, h]
  · rw [valPrimeSpectrumDef_6, neg_nonneg, WithZero.log_le_iff_le_exp h, WithZero.exp_zero]
    exact val_le_lem_128 w n

theorem val_lt_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 F)) : ∃ (P : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      ∀ z : F, P.valuation L (algebraMap F L z) = w.valuation F z ^ e ∧
        valPrimeSpectrumDef_6 P (algebraMap F L z) = e * valPrimeSpectrumDef_6 w z := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
  let P : HeightOneSpectrum (𝓞 L) := ⟨Q, h_eq_hyp_5318.isPrime, hQb⟩
  have : P.asIdeal.LiesOver w.asIdeal := hQ
  refine ⟨P, w.asIdeal.ramificationIdx' P.asIdeal,
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal
      w.ne_bot), fun z => ?_⟩
  have core_arithmetic_eq_lem_15176 := HeightOneSpectrum.valuation_liesOver L w P z
  refine ⟨core_arithmetic_eq_lem_15176.symm, ?_⟩
  rw [valPrimeSpectrumDef_6, ← core_arithmetic_eq_lem_15176, WithZero.log_pow, nsmul_eq_mul, valPrimeSpectrumDef_6]
  ring

end WittSubspaceNs360


theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    ‖FinitePlace.embedding w z‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 w z) := by
  have core_arithmetic_eq_lem_15176 : w.valuation F z ≠ 0 := by simpa using hz
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176,
    WithZero.toAdd_unzero_eq_log core_arithmetic_eq_lem_15176]
  simp [valPrimeSpectrumDef_6]

theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_24 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {z : F} (hz : z ≠ 0) :
    log (FinitePlace.mk w z) = -(valPrimeSpectrumDef_6 w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 w hz, Real.log_zpow]
  push_cast
  ring

theorem ideal_norm_ideal_lt_of_fin_place_lem {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w

theorem abelian_heights_eq_zero_of_prime_spectrum_lem_4 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    valPrimeSpectrumDef_6 w (0 : F) = 0 := by
  simp [valPrimeSpectrumDef_6]

theorem prime_spectrum_supp_eq_lem_2 {F : Type} [Field F] [NumberField F] (z : F) :
    (Function.support fun w : HeightOneSpectrum (𝓞 F) => valPrimeSpectrumDef_6 w z).Finite := by
  by_cases hz : z = 0
  · subst hz
    simp [abelian_heights_eq_zero_of_prime_spectrum_lem_4]
  · have h : (Function.mulSupport fun v : FinitePlace F => v z).Finite :=
      FinitePlace.hasFiniteMulSupport hz
    refine (h.preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Set.mem_preimage, Function.mem_mulSupport, ne_eq]
    change ¬ FinitePlace.mk w z = 1
    rw [FinitePlace.mk_apply, fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 w hz]
    have h1 := ideal_norm_ideal_lt_of_fin_place_lem w
    rw [zpow_eq_one_iff_right₀ (by positivity) h1.ne']
    simpa using hw

theorem prime_spectrum_ideal_norm_prop_of_inf_place_sum_lem {F : Type} [Field F] [NumberField F] {z : F} (hz : z ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 w z : ℝ) * log (Ideal.absNorm w.asIdeal) := by
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v z) =
      log (∏ v : InfinitePlace F, v z ^ v.mult) := by
    rw [Real.log_prod]
    · simp [Real.log_pow]
    · intro v _
      exact pow_ne_zero _ (ne_of_gt (InfinitePlace.pos_iff.mpr hz))
  have hfin : ∑ᶠ w : FinitePlace F, log (w z) = log (∏ᶠ w : FinitePlace F, w z) :=
    (Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hz)).symm
  have hcomp : ∑ᶠ w : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 w z : ℝ) * log (Ideal.absNorm w.asIdeal) =
      -∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun w => ?_
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_24 w hz]
    ring
  have heq : ∑ᶠ w : HeightOneSpectrum (𝓞 F), log (FinitePlace.mk w z) =
      ∑ᶠ w : FinitePlace F, log (w z) :=
    finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm
      (f := fun v : FinitePlace F => log (v z))
  rw [hcomp, heq, hfin, hinf]
  have hpf := prod_abs_eq_one hz
  have hA : 0 < ∏ v : InfinitePlace F, v z ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hz) _
  have hB : ∏ᶠ w : FinitePlace F, w z = (∏ v : InfinitePlace F, v z ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hpf
  rw [hB, Real.log_inv, neg_neg]

open Height in
theorem prime_spectrum_ideal_norm_prop_of_inf_place_log_height_lem {F : Type} [Field F] [NumberField F] (z : F) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) +
      ∑ᶠ w : HeightOneSpectrum (𝓞 F), ((max 0 (-valPrimeSpectrumDef_6 w z) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  refine finsum_congr fun w => ?_
  change log⁺ (FinitePlace.mk w z) = _
  by_cases hz : z = 0
  · subst hz
    simp [abelian_heights_eq_zero_of_prime_spectrum_lem_4]
  · rw [FinitePlace.mk_apply, fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 w hz]
    simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    rw [Real.log_zpow]
    have h1 := ideal_norm_ideal_lt_of_fin_place_lem w
    push_cast
    rw [max_mul_of_nonneg _ _ (Real.log_nonneg h1.le), zero_mul]

theorem inf_place_finrank_eq_of_sum_lem {F : Type} [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq


section Lift

variable {F : Type} [Field F] (W : WeierstrassCurve F)

theorem abelian_heights_eq_lem_942 {K K' : Type} [Field K] [Algebra F K] [Field K']
    [Algebra F K']
    (f : K →ₐ[F] K') (p : ℕ) (P : (W.baseChange K).toAffine.Point) :
    f (abelianHeightsDef_502 (W.baseChange K) p P) =
      abelianHeightsDef_502 (W.baseChange K') p (WeierstrassCurve.Affine.Point.map (W' := W) f P) := by
  have hW : (W.baseChange K).map (f : K →+* K') = W.baseChange K' :=
    WeierstrassCurve.map_baseChange W f
  have hb₂ : (W.baseChange K').b₂ = f (W.baseChange K).b₂ := by
    rw [← hW, WeierstrassCurve.map_b₂]; rfl
  have h_ne_zero_hyp_388 : (W.baseChange K').b₄ = f (W.baseChange K).b₄ := by
    rw [← hW, WeierstrassCurve.map_b₄]; rfl
  have h_eq_hyp_7738 : (W.baseChange K').b₆ = f (W.baseChange K).b₆ := by
    rw [← hW, WeierstrassCurve.map_b₆]; rfl
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by
    rw [← hW, WeierstrassCurve.map_Δ]; rfl
  have hx : ∀ k : ℕ, ((k • WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0) =
      f ((k • P).xRep 0) := by
    intro k
    rw [← map_nsmul]
    generalize k • P = Q
    cases Q with
    | zero => exact (map_one f).symm
    | some x y h => rfl
  unfold abelianHeightsDef_502
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hx k]
  simp only [twoCubic, hb₂, h_ne_zero_hyp_388, h_eq_hyp_7738, map_add, map_mul, map_pow, map_ofNat]

theorem abelian_heights_eq_lem_2240 {K : Type} [Field K] [Algebra F K] :
    jInv (W.baseChange K) = algebraMap F K (jInv W) := by
  simp [jInv, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem abelian_heights_eq_lem_2452 {K : Type} [Field K] [Algebra F K] :
    (W.baseChange K).Δ = algebraMap F K W.Δ := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

end Lift

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_28 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → SchemesCurvesStruct92 W) (x y : F) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h3 : 3 ≤ p)
    (hT : ∀ i, addOrderOf (T i) = p) (hxy : IsAbelianHeightsPropPred22 W p T x y) (hloc : PrimeSpectrumPrimeStruct4)
    (goal : Prop)
    (k : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L), (∀ i, r i ≠ 0) →
      algebraMap F L x = r 0 + r 1 → algebraMap F L y = r 0 * r 1 →
      (∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) → valPrimeSpectrumDef_6 P (r i) ≤ 12 * (p - 1) * valPrimeSpectrumDef_6 P (6 : L)) ∧
        (valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) < 0 →
          valPrimeSpectrumDef_6 P (r i) ≤ (p - 1) * valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) ∨
          p * valPrimeSpectrumDef_6 P (r i) = -(p - 1) * valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)))) → goal) : goal := by
  have coeff_ne_zero_of_val_lem : ∀ i, T i ≠ 0 := fun i h => by
    have h1 := hT i
    rw [h, addOrderOf_zero] at h1
    exact hp.one_lt.ne h1
  have hc : ∀ i, ∃ (a b : AlgebraicClosure F)
      (h : (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular a b),
      T i = WeierstrassCurve.Affine.Point.some a b h := by
    intro i
    cases hTi : T i with
    | zero => exact absurd hTi (coeff_ne_zero_of_val_lem i)
    | some a b h => exact ⟨a, b, h, rfl⟩
  choose a b hns hTi using hc
  let S : Set (AlgebraicClosure F) := Set.range a ∪ Set.range b
  let E := IntermediateField.adjoin F S
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : NumberField E := NumberField.of_module_finite F E
  let f : E →ₐ[F] AlgebraicClosure F := E.val
  have ha : ∀ i, a i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inl ⟨i, rfl⟩)
  have hb : ∀ i, b i ∈ E := fun i => IntermediateField.subset_adjoin F S (Or.inr ⟨i, rfl⟩)
  have h_le_hyp_13498 : ∀ i, (W.baseChange E).toAffine.Nonsingular ⟨a i, ha i⟩ ⟨b i, hb i⟩ := fun i =>
    (WeierstrassCurve.Affine.baseChange_nonsingular (W := W) (f := f) f.injective
      ⟨a i, ha i⟩ ⟨b i, hb i⟩).mp (hns i)
  let T' : Fin 2 → (W.baseChange E).toAffine.Point := fun i =>
    WeierstrassCurve.Affine.Point.some _ _ (h_le_hyp_13498 i)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ i, WeierstrassCurve.Affine.Point.map (W' := W) f (T' i) = T i := by
    intro i
    rw [hTi i]
    rfl
  have h_step_hyp_30152 : ∀ i, addOrderOf (T' i) = p := by
    intro i
    rw [← hT i, ← mvpoly_poly_coeff_eq_lem_106 i, addOrderOf_injective _ (WeierstrassCurve.Affine.Point.map_injective f)]
  have h_tot_deg_le_hyp_76 : (W.baseChange E).Δ ≠ 0 := by
    rw [abelian_heights_eq_lem_2452]
    exact (map_ne_zero _).mpr hΔ
  let r : Fin 2 → E := fun i => abelianHeightsDef_502 (W.baseChange E) p (T' i)
  have hr : ∀ i, f (r i) = abelianHeightsDef_502 _ p (T i) := by
    intro i
    rw [← mvpoly_poly_coeff_eq_lem_106 i]
    exact abelian_heights_eq_lem_942 W f p (T' i)
  have h_step_hyp_32146 := fun i => hloc E (W.baseChange E) p (T' i) h_tot_deg_le_hyp_76 hp h3 (by convert h_step_hyp_30152 i)
  refine k E r (fun i => (h_step_hyp_32146 i).1) ?_ ?_ ?_
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.1, map_add, hr, hr]
  · apply f.injective
    change f _ = f _
    rw [f.commutes, hxy.2, map_mul, hr, hr]
  · intro P i
    have h := (h_step_hyp_32146 i).2 P
    rw [abelian_heights_eq_lem_2240] at h
    exact h


end Corollaries.AbelianHeightsLiftNs
