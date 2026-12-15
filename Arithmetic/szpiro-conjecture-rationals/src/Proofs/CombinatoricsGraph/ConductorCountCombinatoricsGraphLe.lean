module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem combinatorics_graph_le_lem_1414 (A B : ℤ) : 1 ≤ IsProdLePred24 A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem combinatorics_graph_le_lem_962 (A B : ℤ) :
    (wittSubspaceDef_222 A B).natAbs ≤ 31 * artin_galois_eq_lem_3504 A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [wittSubspaceDef_222, artin_galois_eq_lem_3504]
  linarith

private theorem combinatorics_graph_le_lem_1870 {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (h_mem_hyp_2734 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT h_mem_hyp_2734 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem combinatorics_graph_prop_lem_420 (hfac : IsPrimeIffPred20) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (h_step_hyp_26672 : IsPrimeDvdPred4 A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : wittSubspaceDef_222 A B ≠ 0) (hN : (IsProdLePred24 A B : ℝ) ≤ X)
    (h_supp_mem_hyp_60 : X / s < IsProdLePred24 A B) (matrix_eq_zero_lem_168 : s ^ 2 < wittSubspaceDef_476 A B) :
    IsConvexMeasureNeZeroPred6 X (X * s / 31) A B := by
  refine ⟨h_step_hyp_26672, hA, hB, hD, hN, ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 : (IsProdLePred24 A B : ℝ) * wittSubspaceDef_476 A B = (wittSubspaceDef_222 A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have h_le_hyp_3772 : ((wittSubspaceDef_222 A B).natAbs : ℝ) ≤ 31 * artin_galois_eq_lem_3504 A B := by
    exact_mod_cast combinatorics_graph_le_lem_962 A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (IsProdLePred24 A B : ℝ) * wittSubspaceDef_476 A B :=
    hXs ▸ mul_lt_mul'' h_supp_mem_hyp_60 matrix_eq_zero_lem_168 (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem combinatorics_graph_lt_lem_556 : IsCoreArithmeticEqPred2850 := by
  intro hfac h_step_hyp_54604 C₁ C₂ log_height_finrank_log_le_lem_8 h_mem_hyp_2010 n X T hX hT S hS
  have h_step_hyp_61424 : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (convexMeasureDef_114 n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases val_fld_1524 : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast combinatorics_graph_le_lem_1870 (k := 12) (by norm_num) hT (by norm_num [val_fld_1524])
    have h := h_mem_hyp_2010 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at val_fld_1524
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have h_sum_hyp_338 : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have h_step_hyp_22218 := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (IsProdLePred24 q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (IsProdLePred24 q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (IsProdLePred24 q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := h_step_hyp_54604 n X hX S₀ fun q hq => by
    obtain ⟨h_mem_hyp_2486, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q h_mem_hyp_2486).1, hq, (hS q h_mem_hyp_2486).2.1, (hS q h_mem_hyp_2486).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            h_mem_hyp_2010 n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨h_step_hyp_16228, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp h_step_hyp_16228).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow h_step_hyp_61424.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [h_sum_hyp_338]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ IsProdLePred24 q.1 q.2 := by
          exact_mod_cast combinatorics_graph_le_lem_1414 q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have IsConvexMeasureExistsPred82 : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast combinatorics_graph_le_lem_1870 (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add h_step_hyp_61424]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          log_height_finrank_log_le_lem_8 n X _ hX IsConvexMeasureExistsPred82 S₂ fun q hq => by
            obtain ⟨h_step_hyp_16228, h_supp_mem_hyp_60⟩ := Finset.mem_filter.mp hq
            obtain ⟨h_mem_hyp_2486, hax⟩ := Finset.mem_filter.mp h_step_hyp_16228
            obtain ⟨h_step_hyp_26672, hD, hN, matrix_eq_zero_lem_168⟩ := hS q h_mem_hyp_2486
            push Not at hax h_supp_mem_hyp_60
            exact combinatorics_graph_prop_lem_420 hfac h_step_hyp_61424.le hs0 h_step_hyp_26672 hax.1 hax.2 hD hN h_supp_mem_hyp_60
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow h_step_hyp_61424.le hs0.le, h_sum_hyp_338,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end Corollaries.ConductorCount
