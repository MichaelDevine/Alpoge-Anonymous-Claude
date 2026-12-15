module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrum

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open AbcStatement IsDedekindDomain NumberField
open scoped NNReal

private lemma abelian_heights_lt_of_prime_spectrum_lem_4 {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < primeSpectrumIdealPrimeSpectrumDef (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem abelian_heights_ne_zero_of_prime_spectrum_lem {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      IsPrimeSpectrumPropPred2 (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(valPrimeSpectrumDef_6 w' y : ℝ) / primeSpectrumIdealPrimeSpectrumDef (F := M) w') := by
  have he : 0 < primeSpectrumIdealPrimeSpectrumDef (F := M) w' := abelian_heights_lt_of_prime_spectrum_lem_4 w'
  set e := primeSpectrumIdealPrimeSpectrumDef (F := M) w' with h_step_hyp_55846
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(valPrimeSpectrumDef_6 w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have core_arithmetic_eq_lem_15176 : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, WithZero.toAdd_unzero_eq_log core_arithmetic_eq_lem_15176,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [valPrimeSpectrumDef_6, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', abelian_heights_eq_of_prime_spectrum_lem_44 hw, ← h_step_hyp_55846, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem abelian_heights_prop_of_prime_spectrum_lem_50 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w'') (h₂ : IsPrimeSpectrumIdealPrimeSpectrumEqPred w'' w) :
    primeSpectrumIdealPrimeSpectrumDef (F := L) w' = primeSpectrumIdealPrimeSpectrumDef (F := M) w' * primeSpectrumIdealPrimeSpectrumDef (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [primeSpectrumIdealPrimeSpectrumDef, primeSpectrumIdealPrimeSpectrumDef, primeSpectrumIdealPrimeSpectrumDef, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end Corollaries.ConvexMeasureNs62
