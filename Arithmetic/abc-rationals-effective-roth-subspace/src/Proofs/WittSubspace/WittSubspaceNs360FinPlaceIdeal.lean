import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs360

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def IsFinPlaceIdealFinPlaceIffPred (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem ideal_iff_of_fin_place_lem_4 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ IsFinPlaceIdealFinPlaceIffPred w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

private theorem ideal_norm_ideal_dvd_of_fin_place_lem (w : FinitePlace F) :
    IsFinPlaceIdealFinPlaceIffPred w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (ideal_iff_of_fin_place_lem_4 w _).1 (Ideal.absNorm_mem _)

private theorem ideal_norm_ideal_ne_of_fin_place_lem (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem prime_eq_of_fin_place_lem (w : FinitePlace F) : (IsFinPlaceIdealFinPlaceIffPred w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) _).resolve_right fun h ↦ ?_
  have := ideal_norm_ideal_dvd_of_fin_place_lem w
  rw [IsFinPlaceIdealFinPlaceIffPred, h, zero_dvd_iff] at this
  exact (ideal_norm_ideal_ne_of_fin_place_lem w).ne_bot this

private theorem ideal_norm_ideal_le_of_fin_place_lem_22 (w : FinitePlace F) :
    IsFinPlaceIdealFinPlaceIffPred w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (zero_lt_one.trans (ideal_norm_ideal_ne_of_fin_place_lem w)) (ideal_norm_ideal_dvd_of_fin_place_lem w)

private theorem ideal_mem_of_fin_place_lem_2 (w : FinitePlace F) :
    ((IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F) ∈ w.maximalIdeal.asIdeal :=
  (ideal_iff_of_fin_place_lem_4 w _).2 dvd_rfl

theorem ideal_eq_of_fin_place_lem (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (IsFinPlaceIdealFinPlaceIffPred w : ℤ) := Nat.prime_iff_prime_int.mp (prime_eq_of_fin_place_lem w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using ideal_mem_of_fin_place_lem_2 w)
  have mvpoly_poly_coeff_eq_lem_106 : (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F)} := by
    simp [Ideal.map_span]
  have coeff_ne_zero_of_val_lem : (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [mvpoly_poly_coeff_eq_lem_106, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (prime_eq_of_fin_place_lem w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ coeff_ne_zero_of_val_lem, mvpoly_poly_coeff_eq_lem_106]

private theorem ideal_norm_ideal_eq_of_fin_place_lem_4 (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  simpa using FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)

theorem ideal_norm_ideal_eq_of_fin_place_lem (w : FinitePlace F) :
    w (IsFinPlaceIdealFinPlaceIffPred w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := ideal_norm_ideal_eq_of_fin_place_lem_4 w (prime_eq_of_fin_place_lem w).ne_zero
  rw [ideal_eq_of_fin_place_lem] at h
  exact eq_inv_of_mul_eq_one_left h

theorem ideal_norm_ideal_eq_of_fin_place_lem_8 (F : Type) [Field F] [NumberField F]
    (w : FinitePlace F) :
    2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
      ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e) := by
  refine ⟨ideal_norm_ideal_ne_of_fin_place_lem w, fun x hx ↦ ?_⟩
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero core_arithmetic_eq_lem_15176).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow, NNReal.coe_natCast]

theorem fin_place_ideal_norm_ideal_ne_zero_lem (F : Type) [Field F] [NumberField F] :
    ∃ q : FinitePlace F → ℕ,
    (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
      (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
      (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
    ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 →
      ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m := by
  refine ⟨IsFinPlaceIdealFinPlaceIffPred, fun w ↦ ⟨prime_eq_of_fin_place_lem w, ideal_norm_ideal_le_of_fin_place_lem_22 w, ?_, ?_, ?_⟩, ?_⟩
  · have := w.maximalIdeal.isPrime
    rw [ideal_norm_ideal_eq_of_fin_place_lem]
    have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := mod_cast (ideal_norm_ideal_ne_of_fin_place_lem w).le
    refine inv_anti₀ (mod_cast (prime_eq_of_fin_place_lem w).pos) ?_
    calc (IsFinPlaceIdealFinPlaceIffPred w : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
          mod_cast ideal_norm_ideal_le_of_fin_place_lem_22 w
      _ ≤ _ := le_self_pow₀ hN (Ideal.ramificationIdx_pos _ ℤ).ne'
  · intro q' hq' coeff_ne_zero_of_val_lem
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [ideal_iff_of_fin_place_lem_4]
      exact fun hd ↦ coeff_ne_zero_of_val_lem ((Nat.prime_dvd_prime_iff_eq (prime_eq_of_fin_place_lem w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) _).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  · intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (IsFinPlaceIdealFinPlaceIffPred w : ℤ) := Nat.prime_iff_prime_int.mp (prime_eq_of_fin_place_lem w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using ideal_mem_of_fin_place_lem_2 w)
    rw [ideal_norm_ideal_eq_of_fin_place_lem, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  · intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle (w : FinitePlace F) : w (m : F) ≤ 1 := by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
    have hpos (w : FinitePlace F) : 0 < w (m : F) := FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F ↦ w (m : F))
      (s := U) fun w hw ↦
        Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [FinitePlace.prod_eq_inv_abs_norm hm0, hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod fun w _ ↦ (hpos w).ne', ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow, neg_neg]
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end ExplicitBounds.WittSubspaceNs360
