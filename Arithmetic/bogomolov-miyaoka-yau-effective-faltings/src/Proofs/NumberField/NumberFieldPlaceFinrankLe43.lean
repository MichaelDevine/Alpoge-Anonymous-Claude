import Proofs.NumberField.NumberFieldPlaceMvpolyMem5
import Proofs.NumberField.NumberFieldPlaceFinrankLe3
import Proofs.NumberField.NumberFieldFinrankExpLt

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module
open aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42.AuxNs1492 (le_of_place_lem_115 aux_le_lem_1985 aux_le_lem_2355)

namespace AuxNs2269

private lemma exp_le_lem_114 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end AuxNs2269

open AuxNs2269 in
theorem aux_lem_12065 : auxDef_6701 := by
  intro h_step_7875 F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_989 : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := aux_sym_2211 u + Fintype.card Φ * b with h_step_53407
  have hA : 0 ≤ A := add_nonneg (aux_sym_349.aux_le_lem_8466 u) aux_sym_989
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with h_step_2211
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set aux_sym_3053 : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have h_step_5457 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [h_step_2211, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, aux_sym_3053 w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have aux_sym_4200 : ∏ w : InfinitePlace F, aux_sym_3053 w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have aux_sym_8385 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457]
    rw [e, aux_sym_4200, aux_sym_8385]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (aux_sym_2211 u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [aux_sym_2211, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (le_of_place_lem_115 w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * aux_sym_2211 u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * aux_sym_2211 u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [h_step_53407]; ring
          linarith
  obtain ⟨t, ht, h_step_18966⟩ := h_step_7875 F I aux_sym_3053 hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ finrankExpDef F * aux_sym_3053 w := by
    intro w
    have h := h_step_18966 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, h_step_55639, -⟩ := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F
  have hμ : 0 < finrankExpDef F := by linarith
  have hB1 : 1 ≤ finrankExpDef F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have aux_sym_5417 : Real.log (finrankExpDef F * Real.exp A) ≤ aux_sym_2211 u + Fintype.card Φ * b + Real.log (3 * finrankExpDef F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (finrankExpDef F) ≤ Real.log (3 * finrankExpDef F) := Real.log_le_log hμ (by linarith)
    linarith
  have h_step_12667 : ∀ w, aux_sym_3053 w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (aux_le_lem_2355 hB1 (aux_le_lem_1985 fun w => ?_)).trans aux_sym_5417
    exact (hw w).trans (mul_le_mul_of_nonneg_left (h_step_12667 w) hμ.le)
  · refine (aux_le_lem_2355 hB1 (aux_le_lem_1985 fun w => ?_)).trans aux_sym_5417
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have aux_sym_9274 : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : aux_sym_3053 w * w (y f : F) ≤ Real.exp A := by
      calc aux_sym_3053 w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (exp_le_lem_114 hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ finrankExpDef F * aux_sym_3053 w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = finrankExpDef F * (aux_sym_3053 w * w (y f : F)) := by ring
      _ ≤ finrankExpDef F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end aux_sym_5167.Flat
