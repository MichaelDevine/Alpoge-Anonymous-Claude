import Proofs.WittSubspace.FlatExt
import Proofs.WittSubspace.WittSubspaceNs10FinrankLe226
import Proofs.CoreArithmetic.Data2ExpLt4

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module
open Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10.WittSubspaceNs224 (inf_place_le_lem_24 witt_subspace_le_of_inf_place_lem_12 log_exp_le_lem_52)

namespace WittSubspaceNs370

private lemma log_exp_abs_le_lem_14 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end WittSubspaceNs370

open WittSubspaceNs370 in
theorem witt_subspace_ne_zero_lem_102 : IsWittSubspaceEqPred778 := by
  intro h_le_hyp_2146 F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have polynomial_rings_eq_lem_496 : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := logHeightFinrankDef_2 u + Fintype.card Φ * b with h_step_hyp_60346
  have hA : 0 ≤ A := add_nonneg (WittSubspaceNs70.log_height_ne_zero_lem_4 u) polynomial_rings_eq_lem_496
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with h_step_hyp_2560
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set CombinatoricsGraphNs300 : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [h_step_hyp_2560, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, CombinatoricsGraphNs300 w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have matrix_linear_eq_lem_5150 : ∏ w : InfinitePlace F, CombinatoricsGraphNs300 w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have matrixLinearDef_1242 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    rw [e, matrix_linear_eq_lem_5150, matrixLinearDef_1242]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (logHeightFinrankDef_2 u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [logHeightFinrankDef_2, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (inf_place_le_lem_24 w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * logHeightFinrankDef_2 u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * logHeightFinrankDef_2 u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [h_step_hyp_60346]; ring
          linarith
  obtain ⟨t, ht, h_eq_hyp_3334⟩ := h_le_hyp_2146 F I CombinatoricsGraphNs300 hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ finrankExpDef_4 F * CombinatoricsGraphNs300 w := by
    intro w
    have h := h_eq_hyp_3334 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, h_le_hyp_15306, -⟩ := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F
  have hμ : 0 < finrankExpDef_4 F := by linarith
  have hB1 : 1 ≤ finrankExpDef_4 F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (finrankExpDef_4 F * Real.exp A) ≤ logHeightFinrankDef_2 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef_4 F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (finrankExpDef_4 F) ≤ Real.log (3 * finrankExpDef_4 F) := Real.log_le_log hμ (by linarith)
    linarith
  have h_deg_tot_deg_le_hyp : ∀ w, CombinatoricsGraphNs300 w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (log_exp_le_lem_52 hB1 (witt_subspace_le_of_inf_place_lem_12 fun w => ?_)).trans diff_on_diff_exists_lem_8
    exact (hw w).trans (mul_le_mul_of_nonneg_left (h_deg_tot_deg_le_hyp w) hμ.le)
  · refine (log_exp_le_lem_52 hB1 (witt_subspace_le_of_inf_place_lem_12 fun w => ?_)).trans diff_on_diff_exists_lem_8
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : CombinatoricsGraphNs300 w * w (y f : F) ≤ Real.exp A := by
      calc CombinatoricsGraphNs300 w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (log_exp_abs_le_lem_14 hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ finrankExpDef_4 F * CombinatoricsGraphNs300 w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = finrankExpDef_4 F * (CombinatoricsGraphNs300 w * w (y f : F)) := by ring
      _ ≤ finrankExpDef_4 F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end Arithmetic2.Flat
