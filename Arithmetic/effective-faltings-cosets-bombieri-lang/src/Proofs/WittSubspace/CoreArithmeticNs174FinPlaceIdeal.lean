module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open NumberField Module

namespace WittSubspaceNs824

variable {F : Type} [Field F] [NumberField F]

def IsFinPlaceIdealFinPlaceIffPred (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem ideal_iff_of_fin_place_lem_12 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ IsFinPlaceIdealFinPlaceIffPred w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

theorem ideal_norm_ideal_dvd_of_fin_place_lem (w : FinitePlace F) :
    IsFinPlaceIdealFinPlaceIffPred w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (ideal_iff_of_fin_place_lem_12 w _).1 (Ideal.absNorm_mem _)

theorem ideal_norm_ideal_ne_of_fin_place_lem (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem prime_eq_of_fin_place_lem (w : FinitePlace F) : (IsFinPlaceIdealFinPlaceIffPred w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (IsFinPlaceIdealFinPlaceIffPred w)).resolve_right ?_
  intro h
  have := ideal_norm_ideal_dvd_of_fin_place_lem w
  rw [h, zero_dvd_iff] at this
  exact absurd this (ideal_norm_ideal_ne_of_fin_place_lem w).ne_bot

theorem ideal_norm_ideal_le_of_fin_place_lem_22 (w : FinitePlace F) : IsFinPlaceIdealFinPlaceIffPred w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := ideal_norm_ideal_ne_of_fin_place_lem w; omega) (ideal_norm_ideal_dvd_of_fin_place_lem w)

theorem ideal_norm_ideal_eq_of_fin_place_lem_4 (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem ideal_eq_of_fin_place_lem (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (IsFinPlaceIdealFinPlaceIffPred w : ℤ) := Nat.prime_iff_prime_int.mp (prime_eq_of_fin_place_lem w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (ideal_iff_of_fin_place_lem_12 w (IsFinPlaceIdealFinPlaceIffPred w)).2 dvd_rfl)
  have mvpoly_poly_coeff_eq_lem_106 : (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((IsFinPlaceIdealFinPlaceIffPred w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have coeff_ne_zero_of_val_lem : (Ideal.span {(IsFinPlaceIdealFinPlaceIffPred w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [mvpoly_poly_coeff_eq_lem_106, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (prime_eq_of_fin_place_lem w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ coeff_ne_zero_of_val_lem, mvpoly_poly_coeff_eq_lem_106]

theorem ideal_norm_ideal_eq_of_fin_place_lem (w : FinitePlace F) :
    w (IsFinPlaceIdealFinPlaceIffPred w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := ideal_norm_ideal_eq_of_fin_place_lem_4 w (prime_eq_of_fin_place_lem w).ne_zero
  rw [ideal_eq_of_fin_place_lem] at h
  exact eq_inv_of_mul_eq_one_left h

end WittSubspaceNs824

open WittSubspaceNs824 in
theorem primeSpectrumIdealPrimeSpectrumDef_12 : FinPlaceIdealNormIdealStruct2 := by
  intro F _ _
  refine ⟨IsFinPlaceIdealFinPlaceIffPred, fun w => ⟨prime_eq_of_fin_place_lem w, ideal_norm_ideal_le_of_fin_place_lem_22 w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [ideal_norm_ideal_eq_of_fin_place_lem]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (ideal_norm_ideal_ne_of_fin_place_lem w).le
    have hq : (0 : ℝ) < (IsFinPlaceIdealFinPlaceIffPred w : ℝ) := by exact_mod_cast (prime_eq_of_fin_place_lem w).pos
    apply inv_anti₀ hq
    calc (IsFinPlaceIdealFinPlaceIffPred w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast ideal_norm_ideal_le_of_fin_place_lem_22 w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' coeff_ne_zero_of_val_lem
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [ideal_iff_of_fin_place_lem_12]
      intro hd
      exact coeff_ne_zero_of_val_lem ((Nat.prime_dvd_prime_iff_eq (prime_eq_of_fin_place_lem w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (IsFinPlaceIdealFinPlaceIffPred w : ℤ) := Nat.prime_iff_prime_int.mp (prime_eq_of_fin_place_lem w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (ideal_iff_of_fin_place_lem_12 w (IsFinPlaceIdealFinPlaceIffPred w)).2 dvd_rfl)
    rw [ideal_norm_ideal_eq_of_fin_place_lem, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end Arithmetic2.V.CoreArithmeticNs174
