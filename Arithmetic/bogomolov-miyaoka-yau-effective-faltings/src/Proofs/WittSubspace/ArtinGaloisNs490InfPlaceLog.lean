import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs826

variable {F : Type} [Field F] [NumberField F]

lemma inf_place_log_prop_of_fin_place_lem_2 {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma fin_place_log_height_abs_exists_lem {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma abs_lt_lem_72 (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (core_arithmetic_eq_lem_15176 : 1 < v a) => ?_
    rw [ha, map_zero] at core_arithmetic_eq_lem_15176
    exact absurd core_arithmetic_eq_lem_15176 (by norm_num)
  · exact (fin_place_log_height_abs_exists_lem ha).subset fun v core_arithmetic_eq_lem_15176 => ne_of_gt core_arithmetic_eq_lem_15176

lemma fin_place_log_finite_of_inf_place_log_height_lem {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have h_mem_hyp_3984 : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div h_mem_hyp_3984 hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero h_mem_hyp_3984 (pow_ne_zero _ hva)) hvb,
      Real.log_mul h_mem_hyp_3984 (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma convex_measure_eq_of_measurable_lem {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((fin_place_log_height_abs_exists_lem hR').union (fin_place_log_height_abs_exists_lem hb)).union (abs_lt_lem_72 a)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply core_arithmetic_eq_lem_15176
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end WittSubspaceNs826

theorem witt_subspace_lt_lem_60 : WittSubspaceNs826 := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨WittSubspaceNs826.convex_measure_eq_of_measurable_lem hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have zmodDef_400 : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (WittSubspaceNs826.fin_place_log_height_abs_exists_lem hR').subset fun v core_arithmetic_eq_lem_15176 h1 => core_arithmetic_eq_lem_15176 (by simp [h1])
  have artin_galois_le_lem_508 : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (WittSubspaceNs826.fin_place_log_height_abs_exists_lem hb).subset fun v core_arithmetic_eq_lem_15176 h1 => core_arithmetic_eq_lem_15176 (by simp [h1])
  have coreArithmeticDef_2880 : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (WittSubspaceNs826.abs_lt_lem_72 a).subset fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Function.mem_support] at core_arithmetic_eq_lem_15176
    by_contra h
    apply core_arithmetic_eq_lem_15176
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [WittSubspaceNs826.fin_place_log_finite_of_inf_place_log_height_lem hb hR]
  rw [finsum_sub_distrib (zmodDef_400.union coreArithmeticDef_2880 |>.subset (Function.support_add _ _)) artin_galois_le_lem_508,
    finsum_add_distrib zmodDef_400 coreArithmeticDef_2880, ← mul_finsum, WittSubspaceNs826.inf_place_log_prop_of_fin_place_lem_2 hR', WittSubspaceNs826.inf_place_log_prop_of_fin_place_lem_2 hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end Arithmetic2.MilnorWood.ArtinGaloisNs490
