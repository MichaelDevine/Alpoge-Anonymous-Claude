import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open NumberField

namespace WittSubspaceNs106

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem complex_analytic_mem_lem_6 (v : FinitePlace E) (a : E) : a ∈ core_arithmetic_mem_lem_4 v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem witt_subspace_ne_of_fin_place_lem_2 (v : FinitePlace E) : core_arithmetic_mem_lem_4 v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have coeff_ne_zero_of_val_lem : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ core_arithmetic_mem_lem_4 v := by rw [h]; trivial
  rw [complex_analytic_mem_lem_6, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr coeff_ne_zero_of_val_lem)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem artin_galois_mem_lem_808 (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have core_arithmetic_eq_lem_15176 := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (core_arithmetic_eq_lem_15176.mem_of_integral hi)

theorem convex_measure_mem_lem_6 (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem mvpoly_poly_abs_exists_lem_12 (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, core_arithmetic_mem_lem_4 v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => artin_galois_mem_lem_808 O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have core_arithmetic_prop_lem_3428 : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have h_le_hyp_8214 : b ∈ P' := hm
      rw [hbot] at h_le_hyp_8214
      exact polynomial_rings_eq_lem_496 ((Submodule.mem_bot _).mp h_le_hyp_8214)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (artin_galois_mem_lem_808 O a) (convex_measure_mem_lem_6 O (f b) core_arithmetic_prop_lem_3428)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : core_arithmetic_mem_lem_4 (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [core_arithmetic_mem_lem_4, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have core_arithmetic_exists_lem_828 : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have coeff_ne_zero_of_val_lem : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr core_arithmetic_exists_lem_828
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ coeff_ne_zero_of_val_lem]
  rw [hy']
  exact O.mul_mem _ _ (artin_galois_mem_lem_808 O n) (convex_measure_mem_lem_6 O (f d) hd)

end WittSubspaceNs106

theorem WittSubspaceNs106 : IsSchemesCurvesEqPred370 := fun _ _ _ =>
  ⟨WittSubspaceNs106.complex_analytic_mem_lem_6, fun O => ⟨WittSubspaceNs106.mvpoly_poly_abs_exists_lem_12 O, fun ⟨v, core_arithmetic_eq_lem_15176⟩ => core_arithmetic_eq_lem_15176 ▸ WittSubspaceNs106.witt_subspace_ne_of_fin_place_lem_2 v⟩⟩

end Arithmetic2.Parshin.SchemeSetting
