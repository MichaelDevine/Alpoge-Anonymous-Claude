module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial

private lemma norm_le_lem_456 {p : ℂ[X]} (x : ℂ) (k : ℕ) (B : ℝ)
    (log_height_le_lem_26 : (X - C x) ^ k ∣ p) (h_step_hyp_41202 : ∀ u : ℂ, ‖u - x‖ = 1 → ‖p.eval u‖ ≤ B) :
    ‖(p /ₘ (X - C x) ^ k).eval x‖ ≤ B := by
  have h_step_hyp_18768 : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hp : (X - C x) ^ k * (p /ₘ (X - C x) ^ k) = p := by
    have h := modByMonic_add_div p ((X - C x) ^ k)
    rwa [(modByMonic_eq_zero_iff_dvd h_step_hyp_18768).2 log_height_le_lem_26, zero_add] at h
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball x 1)
    Metric.isBounded_ball (Polynomial.differentiable _).diffContOnCl ?_
    (subset_closure (Metric.mem_ball_self one_pos))
  intro u hu
  rw [frontier_ball x one_ne_zero, mem_sphere_iff_norm] at hu
  have h := h_step_hyp_41202 u hu
  rw [← hp, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow, hu, one_pow,
    one_mul] at h
  exact h

private lemma combinatorics_graph_lt_lem_234 {t M : ℝ} (d : ℕ) (hM : 0 ≤ M) (ht : 2 * d * M < t) :
    (t + M) ^ d < 2 * t ^ d := by
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_le_of_lt (by positivity) ht
  have h_le_hyp_4090 : 0 < t + M := by linarith
  set a := M / (t + M) with ha
  have ha0 : 0 ≤ a := div_nonneg hM h_le_hyp_4090.le
  have hda : (d : ℝ) * a < 1 / 2 := by
    rw [ha, mul_div_assoc', div_lt_iff₀ h_le_hyp_4090]
    nlinarith
  have polynomial_rings_lt_lem_106 : a ≤ 1 := by
    rw [ha, div_le_one h_le_hyp_4090]
    linarith
  have hb : 1 + (d : ℝ) * -a ≤ (1 + -a) ^ d := one_add_mul_le_pow (by linarith) d
  have hs : t = (1 + -a) * (t + M) := by
    rw [ha]; field_simp; ring
  have hpos : 0 < (t + M) ^ d := pow_pos h_le_hyp_4090 d
  calc (t + M) ^ d < 2 * ((1 + -a) ^ d * (t + M) ^ d) := by nlinarith
    _ = 2 * t ^ d := by rw [← mul_pow, ← hs]

theorem nat_deg_norm_le_of_coeff_lem {Q : ℂ[X][X]} (hQ : Q.Monic) (x : ℂ) (e : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (log_height_le_lem_26 : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i)
    (h_step_hyp_41202 : ∀ i (u : ℂ), ‖u - x‖ = 1 →
      ‖(Q.coeff i).eval u‖ ≤ (Q.natDegree.choose i : ℝ) * M ^ (Q.natDegree - i))
    (y : ℂ) (hy : (coeffNatDegSumDef_4 Q x e).IsRoot y) : ‖y‖ ≤ 2 * Q.natDegree * M := by
  set d := Q.natDegree with hd
  set c : ℕ → ℂ := fun i => ((Q.coeff i) /ₘ (X - C x) ^ ((d - i) * e)).eval x with hc
  have hcd : c d = 1 := by
    simp only [hc, Nat.sub_self, zero_mul, pow_zero, divByMonic_one]
    rw [hd, hQ.coeff_natDegree, eval_one]
  have hcb : ∀ i, ‖c i‖ ≤ (d.choose i : ℝ) * M ^ (d - i) := fun i =>
    norm_le_lem_456 x _ _ (log_height_le_lem_26 i) (h_step_hyp_41202 i)
  have hsum : ∑ i ∈ Finset.range d, c i * y ^ i + y ^ d = 0 := by
    have h := hy.eq_zero
    simp only [coeffNatDegSumDef_4, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
    rw [Finset.sum_range_succ, ← hd] at h
    have h2 : ∑ i ∈ Finset.range d, c i * y ^ i + c d * y ^ d = 0 := h
    rwa [hcd, one_mul] at h2
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set t := ‖y‖
  have hle : t ^ d ≤ ∑ i ∈ Finset.range d, (d.choose i : ℝ) * M ^ (d - i) * t ^ i := by
    have h1 : y ^ d = -∑ i ∈ Finset.range d, c i * y ^ i := by linear_combination hsum
    calc t ^ d = ‖y ^ d‖ := (norm_pow y d).symm
      _ = ‖∑ i ∈ Finset.range d, c i * y ^ i‖ := by rw [h1, norm_neg]
      _ ≤ ∑ i ∈ Finset.range d, ‖c i * y ^ i‖ := norm_sum_le _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hcb i) (by positivity)
  have matrix_linear_eq_lem_5150 : ∑ i ∈ Finset.range d, (d.choose i : ℝ) * M ^ (d - i) * t ^ i + t ^ d =
      (t + M) ^ d := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have := combinatorics_graph_lt_lem_234 d hM hlt
  linarith

end Corollaries.ConvexMeasureNs62
