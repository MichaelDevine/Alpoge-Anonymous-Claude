import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2
import Proofs.WittSubspace.WittSubspaceNs64IdealNormIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module Arithmetic2.WittSubspaceNs70
open scoped nonZeroDivisors

namespace WittSubspaceNs490

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_inf_place_lem_18 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F :=
  div_nonneg Arithmetic2.WittSubspaceNs64.WittSubspaceNs920.discr_abs_le_lem_22 (Nat.cast_nonneg _)

theorem log_le_lem_152 : Real.log (finrankExpDef_4 F) ≤ 2 * finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := log_le_lem_1510 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [finrankExpDef_4, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, finrankLogDef_14]
  push_cast
  nlinarith

theorem finrank_le_lem_222 : 2 ≤ finrankExpDef_4 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp log_le_lem_1510
  have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [finrankExpDef_4]
  nlinarith

end WittSubspaceNs490

open Arithmetic2.WittSubspaceNs64.WittSubspaceNs920 WittSubspaceNs490 in
theorem witt_subspace_le_lem_254 : WittSubspaceNs490 := by
  intro h_step_hyp_9298 F _ _ n A hA hfin hn
  classical
  have core_arithmetic_le_lem_1142 : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (ideal_norm_ideal_lt_of_fin_place_lem_2 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have h_step_hyp_1454 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg core_arithmetic_le_lem_1142
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ finrankLogDef_14 F :=
    add_nonneg (by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242]) (log_le_lem_1510 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases h_step_hyp_45116 : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
        rw [logHeightFinrankDef_2, max_eq_left (witt_subspace_le_of_inf_place_lem_18 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [h_step_hyp_45116] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => ideal_mem_of_fin_place_lem w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have h_le_hyp_12792 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have h_le_hyp_13734 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have h_lt_hyp_1346 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr h_lt_hyp_1466
  obtain ⟨u', hu', polynomial_rings_eq_lem_148⟩ := h_step_hyp_9298 F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) h_lt_hyp_1346
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, mvpoly_poly_tot_deg_le_lem_206, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := witt_subspace_mem_of_ideal_lem_14 _ _ (ha w) (ha' w) (hy w hw)
    apply witt_subspace_mem_of_ideal_lem_14 _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (h_le_hyp_12792 w hw hj)
  have h_step_hyp_7002 : ∀ w : InfinitePlace F, w (z : F) ≤ finrankExpDef_4 F * N₀ := by
    intro w
    have h := polynomial_rings_eq_lem_148 w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_step_hyp_45116
  have h_step_hyp_21172 : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have zmodDef_48 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => ideal_norm_ideal_eq_of_fin_place_lem_14 w z _ (hzw w hw).1 (hzw w hw).2
  have diff_on_diff_exists_lem_8 : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [zmodDef_48 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (core_arithmetic_le_lem_1142 w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have h_eq_hyp_6070 : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => witt_subspace_le_lem_642 hA (hpos w hw) (ideal_norm_ideal_lt_of_fin_place_lem_2 w)
  have schemes_curves_mem_lem_272 : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := ideal_norm_ideal_lt_of_fin_place_lem_2 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, h_step_hyp_21172, ?_, ?_, ?_, ?_⟩
  · have h_log_le_hyp_1168 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [matrix_eq_zero_lem_168, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := ideal_norm_ideal_le_of_fin_place_lem_14 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (h_eq_hyp_6070 w hw)
    have hμ := finrank_le_lem_222 (F := F)
    have hlh : logHeightFinrankDef_2 z ≤ Real.log (finrankExpDef_4 F) + Real.log N₀ := by
      rw [logHeightFinrankDef_2, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (witt_subspace_le_of_inf_place_lem_18 _ _ h_step_hyp_7002))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h_log_le_hyp_1168 hd.le
    linarith [log_le_lem_152 (F := F)]
  · intro w hw
    obtain ⟨h_mem_hyp_3222, core_arithmetic_eq_lem_1694⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [zmodDef_48 w h_mem_hyp_3222]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := ideal_norm_ideal_le_of_fin_place_lem_14 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [diff_on_diff_exists_lem_8 w h_mem_hyp_3222]
      exact (hb w h_mem_hyp_3222).1
  · intro w hw
    by_cases h_mem_hyp_3222 : w ∈ T
    · right
      have core_arithmetic_eq_lem_1694 : k w = 1 := by
        have := schemes_curves_mem_lem_272 w h_mem_hyp_3222
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨h_mem_hyp_3222, by omega⟩)
      refine ⟨by rw [zmodDef_48 w h_mem_hyp_3222, core_arithmetic_eq_lem_1694, pow_one], ?_⟩
      have := (hb w h_mem_hyp_3222).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from core_arithmetic_eq_lem_1694] at this
      simpa using this
    · left
      by_contra h
      exact h_mem_hyp_3222 (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨h_mem_hyp_3222, core_arithmetic_eq_lem_1694⟩ := Finset.mem_filter.mp hw
          rw [diff_on_diff_exists_lem_8 w h_mem_hyp_3222]
          exact (hb w h_mem_hyp_3222).2.2 core_arithmetic_eq_lem_1694
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [core_arithmetic_le_lem_1142 w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
