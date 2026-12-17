module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Topology.FilterFinsetCard7
public import Proofs.Topology.FilterExpLog9
public import Proofs.Topology.FilterLogLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter.AuxNs1883

theorem exp_log_le_lem_108 (hH : expNnrealDef_4) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ aux_sym_2776 : ℝ, 1 ≤ aux_sym_2776 → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∃ (sc' : AuxStruct286) (g' : aux_sym_6503) (k : Fin (m + 1) → ℕ),
      aux_sym_6649 c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * aux_sym_2776 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ AuxNs3837 ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, aux_sym_2776 * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.aux_sym_2084 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.AuxNs3805 sc' (2 ^ k i) (aux_sym_9833.Cone.auxDef_5939 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := aux_sym_9833.nnreal_le_lem_23 hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h_step_30259 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have h_step_20673 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at h_step_30259 hcF h_step_20673 ⊢
  have h_step_39564 : (c' + 20 + 1) * 20 ≤ c := by linarith only [h_step_20673]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS aux_sym_2776 hR1 h_step_40940
  obtain ⟨⟨⟨he, h_step_37521⟩, -, h_step_27655, h_step_49283, hlo, hΛ, h_step_21306, h_step_12496, h_step_33477⟩, h_step_34892, h_step_52205, h_step_15874⟩ := hE
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_49552
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) h_step_49552
  have h_step_16016 : 100 ≤ Θ := hS.aux_sym_1209
  have h_step_23845 : 0 ≤ Θ := by linarith only [h_step_16016]
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_7662 : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := h_step_49552
      _ ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
      _ ≤ g.β := h_step_49283
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le (by linarith only [h_step_7662])
  have hP0 : 0 < g.β * sc.T := mul_pos h_step_45916 aux_sym_4786
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_40926 : sc.lo ≤ sc.Y := (sc.aux_sym_7862 p hp).1.trans (sc.aux_sym_7862 p hp).2
  have h_step_11548 : 1 ≤ sc.lo := (one_le_pow₀ (aux_sym_9572.trans hP1)).trans hlo
  have h_step_40752 : 1 ≤ sc.Y := h_step_11548.trans h_step_40926
  have h_step_39010 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
  have h_step_8188 : Real.log sc.Y ≤ Θ := hS.log_fld_49
  have h_step_32110 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (aux_sym_9572.trans hP1)
  have aux_sym_10160 : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans h_step_40926)).trans h_step_8188
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast h_step_20673
  have h_step_42729 : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_step_32110).trans aux_sym_10160
  have h_step_8625 : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log aux_sym_4786 hP1
  have h_step_52863 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_step_32110
    linarith only [this, h_step_8625, h_step_42729]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ aux_sym_2565).trans hS.fld_750
  have h_step_25833 := g.fld_2681
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_step_48790 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ h_step_25833.le)).trans h_step_27655
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have h_step_49543 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.exp_fld_16]; ring
  have h_step_30403 : 4 * g.β ≤ β' := by rw [h_step_49543]; nlinarith only [h_step_34010, h_step_45916]
  have h_step_19589 : β' ≤ 4 * g.β * sc.T := by rw [h_step_49543]; nlinarith only [h_step_48790, h_step_45916]
  have h_step_28917 : 0 < β' := by linarith only [h_step_30403, h_step_45916]
  have h_step_22577 : β'⁻¹ ≤ sc.τ := (inv_anti₀ h_step_45916 (by linarith only [h_step_30403, h_step_45916])).trans h_step_37521
  let g' : aux_sym_6503 := logDef_70 β' sc.T h_step_28917 h_step_49552
  have h_step_19415 : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := exp_eq_lem_108 β' sc.T h_step_28917 h_step_49552
  have h_step_15411 : (g'.K : ℝ) ≤ sc.T := Nat.floor_le aux_sym_4786.le
  have h_step_44630 : 0 < 2 / sc.T := div_pos two_pos aux_sym_4786
  have h_step_45719 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [h_step_19415]; linarith only [h_step_44630, h_step_49552]
  have h_step_12408 : 0 < aux_sym_2776 := by linarith only [hR1]
  have hX : 1 ≤ 4 * aux_sym_2776 * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ aux_sym_9572
    nlinarith only [this, hR1]
  set n' := aux_decl_193 (4 * aux_sym_2776 * sc.T ^ 20) with h_step_52835
  have h_step_54665 : 1 ≤ n' := aux_le_lem_8881 _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_16016 h_step_23845; linarith only [this]
  have aux_sym_1930 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (aux_le_lem_5125 hX)
    rw [Real.log_pow, show 4 * (4 * aux_sym_2776 * sc.T ^ 20) = 2 ^ 4 * aux_sym_2776 * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) h_step_12408).ne' (pow_pos aux_sym_4786 20).ne',
      Real.log_mul (by norm_num) h_step_12408.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have aux_sym_7560 := Real.log_two_gt_d9
    have h_step_24669 := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [aux_sym_7560]) aux_sym_1930
    linarith only [h, h1, h_step_24669, h_step_40940, h_step_52863, hsq, h_step_16016]
  have hB := aux_sym_3816 (M := 3 + cF + 5 * c') (by linarith only [h_step_16016] : (2 : ℝ) ≤ Θ) h_step_30259 hS.fld_748
  push_cast at hB
  have h_step_50977 : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have h_step_51377 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have h_step_48058 : 0 ≤ Θ ^ 3 := pow_nonneg h_step_23845 3
  have h_step_2990 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg h_step_50977 h_step_48058, mul_nonneg h_step_51377 h_step_48058, h_step_48058]
  have h_step_23329 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_43506 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' h_step_8188 h_step_39010 (by positivity)
    linarith only [this, h_step_2990, hB]
  have h_step_29055 : 0 < sc.T ^ (c' + 20) := pow_pos aux_sym_4786 _
  have h_step_51717 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_7478 : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ h_step_29055 h_step_51717)) aux_sym_4786.le) 4)
  have aux_sym_4939 : 1 ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith only [aux_sym_4939]
  have h_step_54253 : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg h_step_41509.le h_step_29055.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le sc.aux_sym_10381 _) h_step_41509.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ aux_sym_4939 h_step_39564
      _ ≤ sc.ω.Λ := h_step_52205
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := h_step_54665, log_fld_46 := h_step_43506.trans h_step_23329, aux_sym_5686 := sc.aux_sym_5686,
      aux_sym_10381 := sc.aux_sym_10381, aux_sym_1729 := inv_pos.2 h_step_29055, aux_sym_2272 := h_step_7478, aux_sym_3445 := sc.aux_sym_3445, fld_2523 := hτ_le,
      fld_1990 := h_step_54253 }
  have aux_sym_4267 : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      aux_sym_4585 d sc' g' T₁ := by
    intro d T₁ h_step_13033 h_step_23456 h_step_38061
    have h_step_42665 : 0 < T₁ := by linarith only [h_step_13033, aux_sym_4786]
    refine ⟨h_step_15411.trans h_step_13033, h_step_45719.trans h_step_13033, h_step_23456.trans (h_step_49283.trans (show g.β ≤ β' by linarith only [h_step_30403, h_step_45916])),
      h_step_38061.trans hlo, h_step_38061.trans hΛ, h_step_21306, fun q hq => ⟨(h_step_12496 q hq).1, (h_step_12496 q hq).2.trans ?_⟩, h_step_33477⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos h_step_42665 d) h_step_23456]) (Nat.cast_nonneg _)
  have h_step_21631 : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_step_19589 aux_sym_4786.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h_step_7662]) (mul_nonneg h_step_45916.le (sq_nonneg _))
    linarith only [h1, h4]
  have h_step_30085 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos h_step_28917 aux_sym_4786).le h_step_21631 c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (aux_sym_9572.trans hP1) (by omega)
  have h_step_20843 : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg aux_sym_4786.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have h_step_31412 : aux_sym_6649 c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega)), h_step_22577⟩,
      aux_sym_4267 c' sc.T le_rfl (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_30085⟩,
      h_step_30085.trans h_step_34892, (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_52205, ⟨h_step_15874.1, h_step_43506, h_step_20843⟩⟩
  have h_step_28528 : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [h_step_30403, h_step_7662]) aux_sym_9572
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ aux_sym_9572 (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with h_step_49587
  have h_step_8187 : 1 ≤ Q := one_le_pow₀ (aux_sym_9572.trans hP1)
  have h_step_38158 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos aux_sym_4786 (c' + 21), h_step_49552]
    have h_step_44770 : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [h_step_7662]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right h_step_19589 h_step_29055.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul h_step_44770 e2 (mul_nonneg (by norm_num) (pow_pos aux_sym_4786 _).le) (pow_pos h_step_45916 _).le
      _ = Q := by rw [h_step_49587, mul_pow]
  have h_step_42576 : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' h_step_28917.le).trans h_step_38158
  have h_step_13276 : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have h_step_24307 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos h_step_28917 h_step_29055).le h_step_38158 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [h_step_49587, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (aux_sym_9572.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with h_step_53510
  have h_step_27581 : 1 ≤ K0 := one_le_pow₀ h_step_28528
  set E : ℕ := cF + c' * (n' + 2) with h_step_41183
  have h_step_29079 : 1 ≤ sc.Y ^ n' := one_le_pow₀ h_step_40752
  have h_step_25420 : 1 ≤ Q ^ E := one_le_pow₀ h_step_8187
  set A : ℝ := aux_sym_2776 * sc.Y ^ n' * Q ^ E with h_step_53407
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 h_step_29079 zero_le_one h_step_12408.le) h_step_25420 zero_le_one
          (mul_nonneg h_step_12408.le (by linarith only [h_step_29079]))
  have h_step_37854 : 0 < A := by linarith only [hA1]
  have h_step_852 : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ h_step_8187 he)
  have h_step_30366 : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [h_step_29079])
      _ ≤ aux_sym_2776 * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [h_step_29079]) (by linarith only [h_step_25420])) hR1
      _ = A := by rw [h_step_53407, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with h_step_48490
  have h_step_26906 : A ≤ 2 ^ b := by
    have h := aux_le_lem_5673 h_step_37854 0
    simp only [pow_zero, one_mul, auxDef_2990, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * auxDef_2990 K0 m
  have h_step_2843 : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h_step_256 : ∀ i, aux_sym_2776 * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (h_step_852 _ _ (mul_pos h_step_28917 aux_sym_4786).le h_step_42576 ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [h_step_25420]) h_step_29079)
    calc aux_sym_2776 * (β' * sc.T) ^ c' ≤ aux_sym_2776 * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 h_step_12408.le
      _ = A := by rw [h_step_53407, mul_assoc]
      _ ≤ _ := h_step_26906.trans (h_step_2843 i)
  have h_step_42554 : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (h_step_30366 _ (h_step_852 _ _ (mul_pos h_step_28917 aux_sym_4786).le h_step_42576
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (h_step_26906.trans (h_step_2843 i))
  have h_step_18070 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (h_step_30366 _ (h_step_852 _ _ (mul_pos h_step_28917 h_step_29055).le h_step_38158 (Nat.le_add_right _ _))).trans (h_step_26906.trans (h_step_2843 i))
  have h_step_6634 : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [h_step_49587, Real.log_pow]; push_cast; ring
    rw [this]; exact h_step_42729
  have h_step_46586 : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log aux_sym_2776 + n' * Real.log sc.Y + E * Real.log Q := by
      rw [h_step_53407, Real.log_mul (mul_pos h_step_12408 (pow_pos (by linarith only [h_step_40752]) n')).ne' (pow_pos (by linarith only [h_step_8187]) E).ne',
        Real.log_mul h_step_12408.ne' (pow_pos (by linarith only [h_step_40752]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left h_step_8188 aux_sym_1930
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left h_step_6634 (Nat.cast_nonneg _)
    linarith only [h_step_40940, h1, h2]
  have h_step_51460 : Real.log K0 ≤ c' * Θ := by
    rw [h_step_53510, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos h_step_28917 aux_sym_4786) h_step_42576).trans h_step_6634) h_step_51377
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.fld_1062
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_7328 : (E : ℝ) = cF + c' * (n' + 2) := by rw [h_step_41183]; push_cast; ring
  have h_step_7507 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_step_16016 (sq_nonneg Θ); linarith only [this]
  have h_step_50349 : Θ ≤ Θ ^ 3 := by linarith only [hsq, h_step_7507, h_step_16016]
  have h_step_30389 : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, h_step_7507, h_step_16016]
  have h_step_50216 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_step_18308 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h aux_sym_7560.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ aux_sym_7560.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * auxDef_2990 K0 m := by
      have : k i ≤ b + m * auxDef_2990 K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right aux_sym_1930 h_step_18308.le
      rw [h_step_48490]; push_cast; linarith only [h1, h2, h_step_18308]
    have hd : (auxDef_2990 K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 h_step_27581
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) h_step_18308.le
      simp only [auxDef_2990]; push_cast; linarith only [h1, h2, h_step_18308, h_step_51460]
    have aux_sym_5302 : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((auxDef_2990 K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki aux_sym_7560.le]
    have h_step_23904 : (m : ℝ) * ((auxDef_2990 K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' h_step_23845]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 h_step_51377
    have aux_sym_838 : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg h_step_51377 h_step_23845, hm0]) h_step_23845
    have aux_sym_2364 : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left h_step_50349 h_step_50977
    have aux_sym_7726 : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_step_50349 h_step_51377
    have aux_sym_8279 : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_step_30389 h_step_51377
    rw [h_step_7328] at h_step_46586
    have h_step_7688 : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [aux_sym_5302, hb, h_step_23904, h_step_46586, hn', p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, h_step_7507, hsq, h_step_16016]
    linarith only [h_step_7688, hB]
  have h_step_15022 : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]; linarith only [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr aux_sym_9572, aux_sym_9572]
    have h_step_1097 : sc.τ ≤ sc.e :=
      sc.fld_2523.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.aux_sym_1729.le aux_sym_9572))
    exact h_step_1097.trans (he.trans (inv_anti₀ (pow_pos h_step_29055 _) h_step_13276))
  have h_step_38262 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((h_step_50216 i).trans (by linarith only [h_step_23329, Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)]))
  have h_step_8023 : aux_sym_4585 cF sc' g' (sc.T ^ (c' + 20)) := aux_sym_4267 cF _ hTT' h_step_13276 h_step_24307
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
  refine ⟨sc', g', k, h_step_31412, rfl, rfl, rfl, rfl, rfl, aux_le_lem_7531 _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), aux_lem_14868 h_step_27581 m b, h_step_256, h_step_42554, h_step_50216,
    exp_nnreal_mem_lem g', ?_⟩
  · rw [h_step_19415]; linarith only [h23]
  · rw [h_step_19415]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl h_step_8023 (h_step_24307.trans h_step_34892) h_step_15022 h_step_22577 _ (2 ^ k i)
      (nnreal_indicator_lem_2 sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (exp_nnreal_lem g' _)
      (nnreal_indicator_le_lem_3 _ _ _) (by push_cast; exact h_step_18070 i) (by push_cast; exact h_step_38262 i)).some⟩

end aux_sym_10207.Filter
