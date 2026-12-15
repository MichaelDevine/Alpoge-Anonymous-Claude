module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.SchemesCurves.CoreArithmeticNs3454SchemesCurves494
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField

namespace PolynomialRingsNs1860

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_iff_lem_52 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (core_arithmetic_eq_lem_15176 : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem artin_galois_eq_lem_7626 {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem polynomial_rings_prop_of_val_lem_10 {O : ValuationSubring K} (hO : IsArtinGaloisMemPred28 k K O) {π : K} (nat_deg_lt_fld_2 : π ≠ 0)
    (core_arithmetic_eq_lem_15176 : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have h_integrable_hyp_18 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_integrable_hyp_18
  exact val_iff_lem_52 nat_deg_lt_fld_2 core_arithmetic_eq_lem_15176 (hy ▸ y.2)

theorem polynomial_rings_ne_zero_lem_42 [CharZero k] (matrix_linear_mem_lem_1702 : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : mvpolyPolyDerivDef_20 k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := SchemesCurvesNs378.sum_exists_lem matrix_linear_mem_lem_1702 t ht
  obtain ⟨c, hc⟩ := SchemesCurvesNs378.sum_exists_lem matrix_linear_mem_lem_1702 π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [mvpolyPolyDerivDef_20, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem polynomial_rings_iff_of_irred_lem [CharZero k] (hD : ArtinGaloisNs1610) (h_le_hyp_10214 : ArtinGaloisNs2790) (h_step_hyp_34740 : ArtinGaloisNs2198)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : IsPolynomialRingsEqPred4 k K t P O) {π : K} (hπ : IsValIffPred K O π) (s : K) :
    IsSubmoduleAbsExistsPred64 k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have prop_fld_54 : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : mvpolyPolyDerivDef_20 k K t π ≠ 0 := polynomial_rings_ne_zero_lem_42 (artin_galois_eq_lem_7626 ht hfin) ht
    (polynomial_rings_prop_of_val_lem_10 hO.1 hπ.2.1 prop_fld_54)
  have h_step_hyp_29500 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have nat_deg_lt_fld_2 := hπ.2.1
  obtain ⟨hu, hu'⟩ := h_step_hyp_34740 hD k K t P O π ht hfin hP hO hπ
  rw [h_le_hyp_10214 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end PolynomialRingsNs1860

open PolynomialRingsNs1860 in
theorem polynomial_rings_ne_zero_lem_296 : PolynomialRingsNs1860 := by
  intro hU hD h_le_hyp_10214 h_step_hyp_34740 val_fld_256 h_step_hyp_54246 k K _ _ _ _ t P ht hfin hP s
  rw [h_step_hyp_54246 val_fld_256 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (polynomial_rings_iff_of_irred_lem hD h_le_hyp_10214 h_step_hyp_34740 ht hfin hP hO hπ s).1 hreg
  · have h_step_hyp_29500 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, val_iff_lem_52 h_step_hyp_29500 hO.2.2⟩
    exact (polynomial_rings_iff_of_irred_lem hD h_le_hyp_10214 h_step_hyp_34740 ht hfin hP hO hπ s).2 (h π hπ)

end Arithmetic2.CoreArithmeticNs3454
