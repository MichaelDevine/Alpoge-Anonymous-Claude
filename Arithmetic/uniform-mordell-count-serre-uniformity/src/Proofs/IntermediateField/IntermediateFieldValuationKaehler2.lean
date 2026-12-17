module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly9
public import Proofs.Kaehler.KaehlerPolyLocalization
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField

namespace AuxNs5541

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_2296 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (aux_sym_6589 : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem aux_eq_lem_12114 {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem aux_lem_8648 {O : ValuationSubring K} (hO : algHomDef_96 k K O) {π : K} (aux_sym_5293 : π ≠ 0)
    (aux_sym_6589 : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have h_step_8567 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_step_8567
  exact aux_lem_2296 aux_sym_5293 aux_sym_6589 (hy ▸ y.2)

theorem aux_ne_zero_lem_97 [CharZero k] (aux_sym_6778 : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : auxDef_3016 k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := AuxNs2665.aux_lem_44 aux_sym_6778 t ht
  obtain ⟨c, hc⟩ := AuxNs2665.aux_lem_44 aux_sym_6778 π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [auxDef_3016, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem kaehler_aeval_iff_of_poly_lem [CharZero k] (hD : AuxNs3611) (h_step_36402 : AuxNs6054) (h_step_30612 : aux_sym_7555)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : aux_decl_277 k K t P O) {π : K} (hπ : auxDef_7 K O π) (s : K) :
    kaehlerSubmoduleDef_2 k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have aux_sym_681 : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : auxDef_3016 k K t π ≠ 0 := aux_ne_zero_lem_97 (aux_eq_lem_12114 ht hfin) ht
    (aux_lem_8648 hO.1 hπ.2.1 aux_sym_681)
  have h_step_26073 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have aux_sym_5293 := hπ.2.1
  obtain ⟨hu, hu'⟩ := h_step_30612 hD k K t P O π ht hfin hP hO hπ
  rw [h_step_36402 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end AuxNs5541

open AuxNs5541 in
theorem aux_lem_21540 : AuxNs5541 := by
  intro hU hD h_step_36402 h_step_30612 aux_sym_812 h_step_48026 k K _ _ _ _ t P ht hfin hP s
  rw [h_step_48026 aux_sym_812 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (kaehler_aeval_iff_of_poly_lem hD h_step_36402 h_step_30612 ht hfin hP hO hπ s).1 hreg
  · have h_step_26073 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, aux_lem_2296 h_step_26073 hO.2.2⟩
    exact (kaehler_aeval_iff_of_poly_lem hD h_step_36402 h_step_30612 ht hfin hP hO hπ s).2 (h π hπ)

end aux_sym_5167.aux_sym_9420
