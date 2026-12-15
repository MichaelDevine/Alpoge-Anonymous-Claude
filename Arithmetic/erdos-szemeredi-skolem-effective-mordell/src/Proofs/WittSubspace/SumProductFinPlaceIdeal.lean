module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain Height Module

variable {K : Type} [Field K] [NumberField K]

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_22 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk q x = (Ideal.absNorm q.asIdeal : ℝ) ^ (-nat_deg_exists_lem q x) := by
  have h0 : q.valuation K x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    WithZero.toAdd_unzero_eq_log]
  simp [nat_deg_exists_lem]

private lemma fin_place_eq_of_prime_spectrum_lem_6 (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk q x) = max 0 (-nat_deg_exists_lem q x) * logNorm q := by
  have hN : (0 : ℝ) ≤ logNorm q := Real.log_natCast_nonneg _
  rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_22 q hx]
  change max 0 (Real.log _) = _
  rw [Real.log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN, zero_mul]
  rfl

private lemma sum_prod_ne_zero_lem_10 (q : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nat_deg_exists_lem q (x / y) = nat_deg_exists_lem q x - nat_deg_exists_lem q y := by
  have hx0 : q.valuation K x ≠ 0 := by simpa using hx
  have hy0 : q.valuation K y ≠ 0 := by simpa using hy
  simp only [nat_deg_exists_lem, map_div₀, WithZero.log_div hx0 hy0]
  ring

theorem witt_subspace_eq_lem_2580 : LogHeightFinrankLogStruct2 := by
  intro K _ _ S c c' hc hc' h_step_hyp_30152 h_mem_hyp_368
  set x := c' / c with h_step_hyp_23350
  have hx : x ≠ 0 := div_ne_zero hc' hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) ≤ finrank ℚ K * Real.log 2 := by
    have hw : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ Real.log 2 := fun w => by
      have hpos : 0 < w c := w.pos_iff.mpr hc
      have hlt : w x < 2 := by
        rw [h_step_hyp_23350, map_div₀, div_lt_iff₀ hpos]
        exact h_mem_hyp_368 w
      calc Real.posLog (w x) ≤ Real.posLog 2 :=
            Real.posLog_le_posLog (by linarith [apply_nonneg w x]) hlt.le
        _ = Real.log 2 := Real.posLog_eq_log (by norm_num)
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = finrank ℚ K * Real.log 2 := by
          rw [← sum_mul]; exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log 2) InfinitePlace.sum_mult_eq
  have hoff : ∀ q ∉ S, Real.posLog (FinitePlace.mk q x) = 0 := fun q hq => by
    rw [fin_place_eq_of_prime_spectrum_lem_6 q hx, sum_prod_ne_zero_lem_10 q hc' hc, h_step_hyp_30152 q hq]
    simp
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤
      ∑ q ∈ S, |(nat_deg_exists_lem q c' : ℝ) - nat_deg_exists_lem q c| * logNorm q := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    calc ∑ᶠ q : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk q x)
        = ∑ q ∈ S, Real.posLog (FinitePlace.mk q x) :=
          finsum_eq_sum_of_support_subset _ fun q hq => by
            by_contra hS
            exact hq (hoff q hS)
      _ ≤ ∑ q ∈ S, |(nat_deg_exists_lem q c' : ℝ) - nat_deg_exists_lem q c| * logNorm q := by
          refine sum_le_sum fun q _ => ?_
          rw [fin_place_eq_of_prime_spectrum_lem_6 q hx, sum_prod_ne_zero_lem_10 q hc' hc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
          push_cast
          exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
  have h_le_hyp_7034 : logHeight₁ x ≤ finrank ℚ K * Real.log 2 + ∑ q ∈ S, |(nat_deg_exists_lem q c' : ℝ) - nat_deg_exists_lem q c| * logNorm q := by
    rw [NumberField.logHeight₁_eq]
    exact add_le_add hinf hfin
  rw [affineHeight, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end Corollaries.SumProduct
