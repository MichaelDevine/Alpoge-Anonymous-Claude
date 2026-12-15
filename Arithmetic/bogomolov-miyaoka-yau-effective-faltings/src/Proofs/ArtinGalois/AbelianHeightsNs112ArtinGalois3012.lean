import Proofs.SchemesCurves.AbelianHeightsNs112IdealPrimeExists
import Proofs.ArtinGalois.LinearRecurrenceNs34WittSubspaceEq

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ConvexMeasureNs34 LinearRecurrenceNs34 IsLocalRing
open ConvexMeasureNs34.SchemesCurvesNs424 (ConvexMeasureNs174 core_arithmetic_prop_of_prime_lem_32 ideal_prime_eq_lem_46 schemes_curves_eq_lem_562 schemes_curves_prop_of_coeff_lem)

theorem artin_galois_prop_lem_3012 (g : WittSubspaceLawsNs2.PolynomialRingsStruct232) (derivDef_58 : CoreArithmeticNs3662.ArtinGaloisNs3152.ArtinGaloisStruct266) (hb : CoreArithmeticStruct334) (hj : AbelianHeightsStateNs.WittSubspaceStruct26)
    (hr : AbelianHeightsStateNs.ConvexMeasureNs60) (hc : AbelianHeightsStateNs.MatrixLinearNs724) (hs : AbelianHeightsStateNs.IsIdealPrimeExistsPred) : IsPrimeSpectrumValExistsPred12 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_2572⟩ := coeff_nat_deg_eq_zero_lem_28 (c : ConvexMeasureNs174)
  have a1 : (c : ConvexMeasureNs174) ∈ maximalIdeal ConvexMeasureNs174 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow schemes_curves_eq_lem_562 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : ConvexMeasureNs174) ^ 3) ^ 2) := .mul (by simpa using ideal_prime_eq_lem_46 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : ConvexMeasureNs174.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : ConvexMeasureNs174)).map ConvexMeasureNs174.subtype) := by
    rw [separable_eq_lem_10]
    exact (separable_eq_lem_2 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map ConvexMeasureNs174.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := SchemesCurvesNs902 hb _ sep (by rw [separable_eq_lem_10, deg_nat_deg_eq_lem_20])
  have : CharZero K := algebraRat.charZero K
  have sumDef_200 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have core_arithmetic_eq_of_prime_lem_4 := deriv_coprime_eq_lem_2 u
  have h_step_hyp_22606 : IsUnit ((A (c : ConvexMeasureNs174)).coeff 8) := core_arithmetic_eq_lem_17608 ▸ isUnit_one
  have sq := schemes_curves_prop_of_coeff_lem _ 8 h_step_hyp_22606 sep
  rw [schemes_curves_eq_of_inj_lem_6 (f := ConvexMeasureNs174.subtype) Subtype.val_injective, poly_deriv_eq_lem_90] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := AbelianHeightsNs112.logDef hb (schemes_curves_eq_lem_2738 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero sumDef_200)
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x y _ core_arithmetic_prop_of_prime_lem_32 hd sq ⟨8, h_step_hyp_22606⟩ (discr_log_prime_le_lem u))
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x⁻¹ (y / x ^ 4) _ core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4)
      ⟨0, core_arithmetic_eq_lem_2572 ▸ isUnit_one⟩ (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4)) core_arithmetic_eq_of_prime_lem_4
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem (n := m) hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hd sq (discr_log_prime_le_lem u)
      (.inr ⟨mvpoly_poly_mem_lem_184 u, fun h => q0 (by rw [← linear_recurrence_eq_lem_476, h, map_zero]), by rwa [linear_recurrence_eq_lem_476], linear_recurrence_eq_lem_486⟩))
    (AbelianHeightsNs112.schemes_curves_prop_of_ideal_deriv_lem hj SchemesCurvesNs548 core_arithmetic_prop_of_prime_lem_32 hdr (Separable.squarefree core_arithmetic_eq_of_prime_lem_4) (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4) (.inl rfl))
    (by rwa [linear_recurrence_eq_lem_476]) linear_recurrence_eq_lem_486 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (InjMvpolyPolyStruct u k a h.1 h.2).trans (InjMvpolyPolyStruct u k d h'.1 h'.2).symm
  obtain ⟨l, core_arithmetic_le_lem_6338, hl⟩ := ArtinGaloisNs2700.zmod_exists_lem_60 g.place
  have h3 := schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg
  have h0 : ¬IsSchemeExistsPred8 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := WittSubspaceLawsNs2.ArtinGaloisNs1980 g.scheme_eq_lem_210 ℚ C
    obtain ⟨K', _, _, _, _, j, P, abs_exists_lem_148, gen, -, -, rat⟩ :=
      WittSubspaceLawsNs2.SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, separable_eq_lem_10, map_natCast]
      simp [A]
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
    obtain ⟨D, hD⟩ := g.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 ArtinGaloisStruct462 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap ArtinGaloisStruct462 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := CoreArithmeticNs3662.MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := ArtinGaloisStruct462) (F := K')
      have h2 : adjoin ArtinGaloisStruct462 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have convexMeasureDef_866 : P.WittSubspaceNs42 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact artin_galois_not_of_fin_place_lem g.polynomial_rings_mem_of_has_deriv_deriv_lem derivDef_58 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr sumDef_200) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 convexMeasureDef_866 core_arithmetic_le_lem_6338
      (WittSubspaceLawsNs2.artin_galois_eq_lem_9734 g.polynomial_rings_mem_of_has_deriv_deriv_lem g.scheme_eq_lem_210 g.val_fld_6100 g.artin_galois_iff_of_mvpoly_poly_lem_72 g.val_fld_5884 ℚ K' C j abs_exists_lem_148 n P _ l 0 (by omega) rat convexMeasureDef_866 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end Arithmetic2.Parshin.AbelianHeightsNs112
