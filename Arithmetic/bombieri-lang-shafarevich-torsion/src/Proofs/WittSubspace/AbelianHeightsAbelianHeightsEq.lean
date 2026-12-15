module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

private lemma abelian_heights_eq_lem_4 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    Real.log ‖FinitePlace.embedding w c‖ =
      -((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have core_arithmetic_eq_lem_15176 : w.valuation L c ≠ 0 := (w.valuation L).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow,
    Real.log_zpow, abelian_heights_eq_lem_4 core_arithmetic_eq_lem_15176, placeOrder]
  push_cast
  ring

private lemma fin_place_norm_lt_of_prime_spectrum_lem {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    0 < ‖FinitePlace.embedding w c‖ :=
  norm_pos_iff.mpr ((map_ne_zero _).mpr hc)

private lemma prime_spectrum_fin_place_norm_eq_lem {L : Type} [Field L] [NumberField L] {c : L} (hc : c ≠ 0) :
    (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖).Finite ∧
      ∏ᶠ w : HeightOneSpectrum (𝓞 L), ‖FinitePlace.embedding w c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖) =
      (fun v : FinitePlace L => v c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext w
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply w c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => v c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ w, f w) key

theorem witt_subspace_eq_lem_1458 : PrimeSpectrumIdealNormIdealStruct24 := by
  intro L _ _ c hc
  obtain ⟨hfin, mvpoly_poly_tot_deg_le_lem_206⟩ := prime_spectrum_fin_place_norm_eq_lem hc
  have h_eq_hyp_9734 : (fun w : HeightOneSpectrum (𝓞 L) =>
      (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) =
      fun w => -Real.log ‖FinitePlace.embedding w c‖ := by
    funext w
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_18 w hc, neg_neg]
  rw [h_eq_hyp_9734]
  refine ⟨hfin.subset fun w hw => ?_, ?_⟩
  · intro h1
    apply hw
    simp [show ‖FinitePlace.embedding w c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun w => fin_place_norm_lt_of_prime_spectrum_lem w hc, mvpoly_poly_tot_deg_le_lem_206,
      Real.log_inv, neg_neg]
