import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs238

theorem witt_subspace_eq_lem_1374 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : extend_2 A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [extend_2, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem log_sum_le_lem_188 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem fin_place_log_height_abs_exists_lem {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem fin_place_log_supp_eq_lem_6 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (fin_place_log_height_abs_exists_lem hx).subset fun v core_arithmetic_eq_lem_15176 => ?_
  intro h1
  have h2 := Function.mem_support.mp core_arithmetic_eq_lem_15176
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem fin_place_supp_eq_lem_4 {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (fin_place_log_height_abs_exists_lem hc).subset fun v core_arithmetic_eq_lem_15176 => ?_
  intro h1
  have h2 := Function.mem_support.mp core_arithmetic_eq_lem_15176
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end WittSubspaceNs238

theorem WittSubspaceNs238 : IsWittSubspaceEqPred886 := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ h_step_hyp_27092 h0 h_deriv_hyp_28 hint hle
  classical
  rw [WittSubspaceNs238.witt_subspace_eq_lem_1374] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let h_fin_place_finite_hyp_14 : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (h_fin_place_finite_hyp_14 v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v c
    · simp only [h_fin_place_finite_hyp_14, ite_eq_left core_arithmetic_eq_lem_15176, h_deriv_hyp_28]
    · simp only [h_fin_place_finite_hyp_14, ite_eq_right core_arithmetic_eq_lem_15176, h0]
  have matrix_linear_eq_lem_5202 : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176 hc
    rw [hc, map_zero] at core_arithmetic_eq_lem_15176
    linarith
  have matrix_linear_exists_lem_288 : ∀ v : FinitePlace F, Real.log (v ((h_fin_place_finite_hyp_14 v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v c
    · have hc := matrix_linear_eq_lem_5202 v core_arithmetic_eq_lem_15176
      rw [ite_eq_left core_arithmetic_eq_lem_15176, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact core_arithmetic_eq_lem_15176)]
    · rw [ite_eq_right core_arithmetic_eq_lem_15176, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp core_arithmetic_eq_lem_15176).le), add_zero]
  have key := hle η h_fin_place_finite_hyp_14 hη ?_ ?_
  rotate_left
  · intro v
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v c
    · refine ⟨by simpa only [h_fin_place_finite_hyp_14, ite_eq_left core_arithmetic_eq_lem_15176] using h_step_hyp_27092, ?_,
        by simpa only [h_fin_place_finite_hyp_14, ite_eq_left core_arithmetic_eq_lem_15176] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left core_arithmetic_eq_lem_15176]
      exact div_ne_zero (mul_ne_zero hR' (matrix_linear_eq_lem_5202 v core_arithmetic_eq_lem_15176)) hb
    · refine ⟨by simpa only [h_fin_place_finite_hyp_14, ite_eq_right core_arithmetic_eq_lem_15176] using hθ, ?_,
        by simpa only [h_fin_place_finite_hyp_14, ite_eq_right core_arithmetic_eq_lem_15176] using (hint v).1 (not_le.mp core_arithmetic_eq_lem_15176)⟩
      rw [hcoeff v, ite_eq_right core_arithmetic_eq_lem_15176]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (WittSubspaceNs238.fin_place_log_height_abs_exists_lem hRb).subset fun v core_arithmetic_eq_lem_15176 => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply core_arithmetic_eq_lem_15176
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((WittSubspaceNs238.fin_place_log_height_abs_exists_lem hRb).union (WittSubspaceNs238.fin_place_log_height_abs_exists_lem hc)).subset
        fun v core_arithmetic_eq_lem_15176 => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply core_arithmetic_eq_lem_15176
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((h_fin_place_finite_hyp_14 v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr matrix_linear_exists_lem_288, finsum_add_distrib (WittSubspaceNs238.fin_place_log_supp_eq_lem_6 hRb)
      (WittSubspaceNs238.fin_place_supp_eq_lem_4 c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have h_sum_hyp_62 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have core_arithmetic_eq_lem_15176 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => core_arithmetic_eq_lem_15176 v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_eq_hyp_7930 := WittSubspaceNs238.log_sum_le_lem_188 hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, h_sum_hyp_62, h_eq_hyp_7930]

end Arithmetic2.MilnorWood.ArtinGaloisNs490
