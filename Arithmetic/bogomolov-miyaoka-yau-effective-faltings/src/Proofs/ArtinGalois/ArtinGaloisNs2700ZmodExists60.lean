import Proofs.AbelianHeights.ParshinPrimeSpectrumExistsPart3
import Proofs.ArtinGalois.ArtinGaloisNs2700Split
import Proofs.CoreArithmetic.ConvexMeasureNs34Done
import Proofs.CoreArithmetic.WittSubspaceLawsNs2Done

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2700

open SmoothCurve Polynomial IntermediateField NumberField DynamicalSetting ConvexMeasureNs34 ConvexMeasureNs34.SchemesCurvesNs424

theorem zmod_exists_lem_60 (pl : WittSubspaceNs2.WittSubspaceNs188) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ ConvexMeasureNs174 = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj primeSpectrumIdealPrimeDef_4.asIdeal.primeCompl (⟨q, hq⟩ : ConvexMeasureNs174)
    replace e : q * s = a := by simpa using congrArg ConvexMeasureNs174.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, prime_spectrum_ideal_prime_eq_lem, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : WittSubspaceLawsNs2.PolynomialRingsStruct232) (derivDef_58 : CoreArithmeticNs3662.ArtinGaloisNs3152.ArtinGaloisStruct266) (hb : CoreArithmeticStruct334) (hj : AbelianHeightsStateNs.WittSubspaceStruct26)
    (hr : AbelianHeightsStateNs.ConvexMeasureNs60) (hc : AbelianHeightsStateNs.MatrixLinearNs724) (hs : AbelianHeightsStateNs.IsIdealPrimeExistsPred) : IsPrimeSpectrumValExistsPred6 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    SchemesCurvesNs902 hb (A.map ConvexMeasureNs174.subtype) poly_separable_eq_lem.squarefree (by rw [linear_recurrence_eq_lem_492.natDegree_map, deg_nat_deg_eq_lem_20])
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime A.reverse A.reverse.derivative := poly_deriv_eq_lem_90 ▸ deriv_coprime_eq_lem_2
  have h_step_hyp_22606 : IsUnit (A.coeff 8) := coeff_eq_lem_882 ▸ isUnit_one
  obtain ⟨C, 𝒳, h_mem_hyp_1302, t, i, ⟨e⟩, hiff⟩ := SchemesCurvesNs570 hb (schemes_curves_eq_lem_2738 hr hc hs) (SchemesCurvesNs678 hc) ℚ K ConvexMeasureNs174 x A A.reverse hK hd.1
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x y A core_arithmetic_prop_of_prime_lem_32 hd (schemes_curves_prop_of_coeff_lem _ 8 h_step_hyp_22606 poly_separable_eq_lem.squarefree)
      ⟨8, h_step_hyp_22606⟩ discr_log_prime_le_lem)
    (SchemesCurvesAdjoinNs hj SchemesCurvesNs548 ℚ K ConvexMeasureNs174 x⁻¹ (y / x ^ 4) A.reverse core_arithmetic_prop_of_prime_lem_32
      (schemes_curves_eq_of_inj_lem_6 (f := ConvexMeasureNs174.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree core_arithmetic_eq_of_prime_lem_4)
      ⟨0, by rw [poly_deriv_eq_lem_90, coeff_eq_lem_1026]; exact isUnit_one⟩ (ideal_deriv_prop_of_coprime_lem _ core_arithmetic_eq_of_prime_lem_4)) core_arithmetic_eq_of_prime_lem_4
  obtain ⟨l, core_arithmetic_le_lem_6338, hl⟩ := zmod_exists_lem_60 g.place
  have h3 := schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg
  have h0 : ¬IsSchemeExistsPred8 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := WittSubspaceLawsNs2.ArtinGaloisNs1980 g.scheme_eq_lem_210 ℚ C
    obtain ⟨K', _, _, _, _, j, P, abs_exists_lem_148, gen, -, -, rat⟩ :=
      WittSubspaceLawsNs2.SchemesCurvesNs60 g.scheme_eq_lem_210 g.val_fld_6100 g.galois_finrank_exists_lem_2 g.val_fld_4454 g.val_fld_5400 g.tower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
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
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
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
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, h_mem_hyp_1302, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.scheme_eq_lem_232 ℚ C _ (hl ▸ core_arithmetic_exists_lem_6) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [InjMvpolyPolyStruct k c c1 c2, InjMvpolyPolyStruct k d d1 d2]

end Arithmetic2.Parshin.ArtinGaloisNs2700
