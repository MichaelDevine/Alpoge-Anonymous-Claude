module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
import Proofs.WittSubspace.CorollariesFinrankLt70
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart54

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain AbcStatement CombinatoricsGraphPointsNs

variable {F : Type} [Field F] [NumberField F]

private lemma mvpoly_poly_prime_spectrum_le_lem {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def IsPrimeSpectrumValNeZeroPred (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (primeSpectrumFinPlaceValDef (mvpoly_poly_finrank_eq_zero_lem x - β)).filter fun v ↦ v.valuation F (mvpoly_poly_finrank_eq_zero_lem x - β) < 1
  else ∅

private lemma log_height_le_lem_62 (x : Fin 2 → F) : 0 ≤ primeSpectrumLogHeightFinrankDef x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma abelian_heights_le_lem_920 (β : F) (x : Fin 2 → F) :
    primeSpectrumIdealNormIdealDef_10 (IsPrimeSpectrumValNeZeroPred β x) ≤ primeSpectrumLogHeightFinrankDef x + (ht β + 1) := by
  classical
  unfold IsPrimeSpectrumValNeZeroPred
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : mvpoly_poly_finrank_eq_zero_lem x - β ≠ 0 := by
      rw [mvpoly_poly_finrank_eq_zero_lem, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := witt_subspace_le_of_prime_spectrum_val_lem hy
      ((primeSpectrumFinPlaceValDef (mvpoly_poly_finrank_eq_zero_lem x - β)).filter fun v ↦ v.valuation F (mvpoly_poly_finrank_eq_zero_lem x - β) < 1) 1
      fun v core_arithmetic_eq_lem_15176 ↦ mvpoly_poly_prime_spectrum_le_lem (by simpa using hy) (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
    have hsub := abelian_heights_le_lem_870 (mvpoly_poly_finrank_eq_zero_lem x) β
    rw [abelian_heights_eq_lem_1474 F x h1] at hsub
    have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [primeSpectrumIdealNormIdealDef_10, Finset.sum_empty, zero_div]
    have := log_height_le_lem_62 x
    have := log_height_le_lem_88 β
    linarith

private lemma abelian_heights_mem_of_prime_spectrum_lem_2 {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (core_arithmetic_eq_lem_15176 : SchemesCurvesNs516 v β x) : v ∈ IsPrimeSpectrumValNeZeroPred β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [SchemesCurvesNs516, h, map_zero] at core_arithmetic_eq_lem_15176
    exact not_lt_zero core_arithmetic_eq_lem_15176
  have hy : mvpoly_poly_finrank_eq_zero_lem x - β = (x 0 - β * x 1) / x 1 := by
    rw [mvpoly_poly_finrank_eq_zero_lem]
    field_simp
  have hlt : v.valuation F (mvpoly_poly_finrank_eq_zero_lem x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact core_arithmetic_eq_lem_15176
  have coeff_ne_zero_of_val_lem : mvpoly_poly_finrank_eq_zero_lem x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [IsPrimeSpectrumValNeZeroPred, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, val_iff_of_prime_spectrum_lem_14 coeff_ne_zero_of_val_lem]
  exact ⟨hlt.ne, hlt⟩

theorem abs_eq_lem_722 : PrimeSpectrumSumStruct2 := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ IsPrimeSpectrumValNeZeroPred β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [primeSpectrumIdealNormIdealDef_10]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := witt_subspace_le_of_prime_spectrum_lem (IsPrimeSpectrumValNeZeroPred β (x N))
        ((Finset.range N).biUnion fun m ↦ IsPrimeSpectrumValNeZeroPred β (x m))
      have hN := abelian_heights_le_lem_920 β (x N)
      push_cast
      linarith
  · intro v core_arithmetic_eq_lem_15176 m hm h0 h_step_hyp_35970
    exact core_arithmetic_eq_lem_15176 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, abelian_heights_mem_of_prime_spectrum_lem_2 h0 h_step_hyp_35970⟩)

end Corollaries.AbelianHeightsNs156
