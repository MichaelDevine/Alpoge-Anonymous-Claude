import Proofs.AbelianHeights.ParshinPrimeSpectrumExists
import Proofs.LinearRecurrence.ArtinGaloisNs512LinearRecurrenceEq
import Proofs.ArtinGalois.ArtinGaloisNs512WittSubspaceEq
import Proofs.SchemesCurves.ArtinGaloisNs512IdealDerivPrime
import Proofs.ArtinGalois.ArtinGaloisNs2700ZmodExists60

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs512

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ConvexMeasureNs34
open ConvexMeasureNs34.SchemesCurvesNs424 (ConvexMeasureNs174 core_arithmetic_prop_of_prime_lem_32 schemes_curves_eq_lem_562 core_arithmetic_exists_lem_6 schemes_curves_prop_of_coeff_lem)

theorem done (g : WittSubspaceLawsNs2.PolynomialRingsStruct232) (derivDef_58 : CoreArithmeticNs3662.ArtinGaloisNs3152.ArtinGaloisStruct266) (hb : CoreArithmeticStruct334) (hj : AbelianHeightsStateNs.WittSubspaceStruct26)
    (hr : AbelianHeightsStateNs.ConvexMeasureNs60) (hc : AbelianHeightsStateNs.MatrixLinearNs724) (hs : AbelianHeightsStateNs.IsIdealPrimeExistsPred) : IsPrimeSpectrumValExistsPred := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    SchemesCurvesNs902 hb (A.map ConvexMeasureNs174.subtype) poly_separable_eq_lem.squarefree (by rw [linear_recurrence_eq_lem_492.natDegree_map, deg_nat_deg_eq_lem_20])
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime A.reverse A.reverse.derivative := poly_deriv_eq_lem_90 ▸ deriv_coprime_eq_lem_2
  have h_step_hyp_22606 : IsUnit (A.coeff 8) := coeff_eq_lem_882 ▸ isUnit_one
  have sq := schemes_curves_prop_of_coeff_lem _ 8 h_step_hyp_22606 poly_separable_eq_lem.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal ConvexMeasureNs174 ^ 2 := by
    rw [coeff_eq_zero_lem_140, show (25 : ConvexMeasureNs174) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow schemes_curves_eq_lem_562 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg ConvexMeasureNs174.subtype (coeff_eq_zero_lem_140 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := logDef hb (schemes_curves_eq_lem_2738 hr hc hs) hc two_pos hK hd.1
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x y A core_arithmetic_prop_of_prime_lem_32 hd sq ⟨8, h_step_hyp_22606⟩ discr_log_prime_le_lem)
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x⁻¹ (y / x ^ 4) A.reverse core_arithmetic_prop_of_prime_lem_32
      (schemes_curves_eq_of_inj_lem_6 (f := ConvexMeasureNs174.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree core_arithmetic_eq_of_prime_lem_4)
      ⟨0, by rw [poly_deriv_eq_lem_90, coeff_eq_lem_1026]; exact isUnit_one⟩ (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4)) core_arithmetic_eq_of_prime_lem_4
    (schemes_curves_prop_of_ideal_deriv_lem hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hd sq discr_log_prime_le_lem mvpoly_poly_mem_lem_184 a0 a1 ideal_deriv_coeff_eq_zero_lem) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (InjMvpolyPolyStruct k c h.1 h.2).trans (InjMvpolyPolyStruct k d h'.1 h'.2).symm
  obtain ⟨l, core_arithmetic_le_lem_6338, hl⟩ := ArtinGaloisNs2700.zmod_exists_lem_60 g.place
  replace core_arithmetic_le_lem_6338 : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) core_arithmetic_le_lem_6338 two_ne_zero
  have h3 := schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg
  have h0 : ¬IsSchemeExistsPred8 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := WittSubspaceLawsNs2.ArtinGaloisNs1980 g.scheme_eq_lem_210 ℚ C
    obtain ⟨K', _, _, _, _, j, P, abs_exists_lem_148, gen, -, -, rat⟩ :=
      WittSubspaceLawsNs2.SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, separable_eq_lem_10]
      simp [map_ofNat]
    have top : adjoin ArtinGaloisStruct462 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (abs_exists_lem_148.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin ArtinGaloisStruct462 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin ArtinGaloisStruct462 {ι _, ι y} (by simp)
        · exact subset_adjoin ArtinGaloisStruct462 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 ArtinGaloisStruct462 K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap ArtinGaloisStruct462 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := CoreArithmeticNs3662.MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := ArtinGaloisStruct462) (F := K')
      have h2 : adjoin ArtinGaloisStruct462 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have convexMeasureDef_866 : P.WittSubspaceNs42 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact artin_galois_not_of_fin_place_lem g.polynomial_rings_mem_of_has_deriv_deriv_lem derivDef_58 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 convexMeasureDef_866 core_arithmetic_le_lem_6338
      (WittSubspaceLawsNs2.artin_galois_eq_lem_9734 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.artin_galois_iff_of_mvpoly_poly_lem_72 g.val_fld_5884 ℚ K' C j abs_exists_lem_148 n P _ l 0 (by omega) rat convexMeasureDef_866 h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.scheme_eq_lem_232 ℚ C _ (hl ▸ core_arithmetic_exists_lem_6) h)⟩

end Arithmetic2.Parshin.ArtinGaloisNs512
