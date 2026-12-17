module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset NumberField IsDedekindDomain Height Module

variable {K : Type} [Field K] [NumberField K]

private lemma place_ideal_eq_lem_11 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk q x = (Ideal.absNorm q.asIdeal : ℝ) ^ (-aux_sym_61 q x) := by
  have h0 : q.valuation K x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    WithZero.toAdd_unzero_eq_log]
  simp [aux_sym_61]

private lemma place_eq_lem_9 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk q x) = max 0 (-aux_sym_61 q x) * aux_sym_4393 q := by
  have hN : (0 : ℝ) ≤ aux_sym_4393 q := Real.log_natCast_nonneg _
  rw [place_ideal_eq_lem_11 q hx]
  change max 0 (Real.log _) = _
  rw [Real.log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN, zero_mul]
  rfl

private lemma aux_eq_lem_10546 (q : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_61 q (x / y) = aux_sym_61 q x - aux_sym_61 q y := by
  have hx0 : q.valuation K x ≠ 0 := by simpa using hx
  have hy0 : q.valuation K y ≠ 0 := by simpa using hy
  simp only [aux_sym_61, map_div₀, WithZero.log_div hx0 hy0]
  ring

theorem aux_sym_8002 : numberFieldFinrankLogDef_24 := by
  intro K _ _ S c c' hc hc' h_step_26621 h_step_4221
  set x := c' / c with h_step_20676
  have hx : x ≠ 0 := div_ne_zero hc' hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) ≤ finrank ℚ K * Real.log 2 := by
    have hw : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ Real.log 2 := fun w => by
      have hpos : 0 < w c := w.pos_iff.mpr hc
      have hlt : w x < 2 := by
        rw [h_step_20676, map_div₀, div_lt_iff₀ hpos]
        exact h_step_4221 w
      calc Real.posLog (w x) ≤ Real.posLog 2 :=
            Real.posLog_le_posLog (by linarith [apply_nonneg w x]) hlt.le
        _ = Real.log 2 := Real.posLog_eq_log (by norm_num)
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = finrank ℚ K * Real.log 2 := by
          rw [← sum_mul]; exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log 2) InfinitePlace.sum_mult_eq
  have hoff : ∀ q ∉ S, Real.posLog (FinitePlace.mk q x) = 0 := fun q hq => by
    rw [place_eq_lem_9 q hx, aux_eq_lem_10546 q hc' hc, h_step_26621 q hq]
    simp
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤
      ∑ q ∈ S, |(aux_sym_61 q c' : ℝ) - aux_sym_61 q c| * aux_sym_4393 q := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    calc ∑ᶠ q : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk q x)
        = ∑ q ∈ S, Real.posLog (FinitePlace.mk q x) :=
          finsum_eq_sum_of_support_subset _ fun q hq => by
            by_contra hS
            exact hq (hoff q hS)
      _ ≤ ∑ q ∈ S, |(aux_sym_61 q c' : ℝ) - aux_sym_61 q c| * aux_sym_4393 q := by
          refine sum_le_sum fun q _ => ?_
          rw [place_eq_lem_9 q hx, aux_eq_lem_10546 q hc' hc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
          push_cast
          exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
  have h_step_25190 : logHeight₁ x ≤ finrank ℚ K * Real.log 2 + ∑ q ∈ S, |(aux_sym_61 q c' : ℝ) - aux_sym_61 q c| * aux_sym_4393 q := by
    rw [NumberField.logHeight₁_eq]
    exact add_le_add hinf hfin
  rw [aux_decl_372, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end AuxNs3019.AuxNs6261
