module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeProdStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs192
open AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_exp_le_of_prime_lem {w : CombinatoricsGraphNs232 L} {c c' IsSumEqPred54 cH m : ℕ} {q₀ : Nat.Primes} (P : PrimeProdStruct w c c' IsSumEqPred54 cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.sumDef_204 n ≤ P.matrix_linear_exists_lem_1364) ∧ 1 ≤ P.matrix_linear_exists_lem_1364 ∧
      (Fintype.card w.D : ℝ) * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.matrix_linear_exists_lem_1364 ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.artinGaloisDef_1328 ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := P.prop_fld_1668.trans P.prop_fld_1780
  have hm0 : (0 : ℝ) < m := by linarith only [matrix_linear_eq_zero_lem_508]
  have hη := P.g.val_fld_6058
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_step_hyp_7750 : (0 : ℝ) ≤ P.ℓ := by linarith [P.prop_fld_1668]
  have h_lt_hyp_842 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_step_hyp_868
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with IsConvexMeasureExistsPred82
  have val_fld_2864 : 100 ≤ T := P.sc.artin_galois_le_lem_1846
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [matrix_linear_eq_zero_lem_508])
  have h_exp_le_hyp_120 : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have val_fld_588 : 1 ≤ Z := polynomial_rings_eq_lem_774.trans h_exp_le_hyp_120
  have h_card_le_hyp_94 : (4 * Z) ^ Fintype.card w.D ≤ T := P.card_le_fld_2
  have h_le_hyp_5912 : 4 * Z ≤ T := (le_self_pow₀ (by linarith) h_lt_hyp_842.ne').trans h_card_le_hyp_94
  have hZT : Z ≤ T := by linarith only [h_le_hyp_5912, val_fld_588]
  have h_log_height_hyp_12 : Real.log T ≤ ℓ := P.log_abs_le_lem_82
  have h_log_card_le_hyp_24 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans h_log_height_hyp_12
  have h_le_hyp_2004 : vr ≤ (q₀ : ℝ) := by
    have h := P.exp_le_fld_16
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, polynomial_rings_eq_lem_774]
    linarith only [h, this]
  have h_le_hyp_3356 : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (h_le_hyp_2004.trans (h_exp_le_hyp_120.trans hZT))).trans h_log_height_hyp_12
  have h_exp_hyp_134 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_step_hyp_868, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.core_arithmetic_ne_lem_180
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have h_le_hyp_8862 : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [IsConvexMeasureExistsPred82, sq]; exact this
  have h_abs_le_hyp_20 : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul h_le_hyp_2004 h_le_hyp_2004 (by positivity) (by linarith)
    linarith only [h_exp_hyp_134, this, h_le_hyp_8862, hZT]
  have h_le_hyp_13776 : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) polynomial_rings_eq_lem_774
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, IsConvexMeasureExistsPred82]; exact pow_le_pow_left₀ (by positivity) e 2
  have h_le_hyp_3382 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) h_le_hyp_13776).trans h_log_card_le_hyp_24
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h_le_hyp_7224 : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, h_le_hyp_13776, hZT]
  have h_step_hyp_25622 : ∀ n ≤ 2 * m, P.sumDef_204 n ≤ P.matrix_linear_exists_lem_1364 := by
    intro n hn
    rw [P.prop_fld_516, P.prop_fld_952, P.prop_fld_952]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.matrix_linear_eq_lem_4676 n hn)))
  have h_le_hyp_14900 : 1 ≤ P.matrix_linear_exists_lem_1364 := by rw [P.prop_fld_516]; exact P.prop_fld_956 _
  have h_log_card_le_hyp_2 : (Fintype.card w.D : ℝ) * Real.log (P.matrix_linear_exists_lem_1364 : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.log_le_fld_26 (by positivity)).trans P.card_le_fld
  have h_lt_hyp_496 : 0 < P.N₀ := by rw [P.prod_mem_fld]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_hyp_496
  have h_le_hyp_5060 : P.N₀ ≤ P.matrix_linear_exists_lem_1364 := by
    have h := P.prop_fld_956 (2 * m)
    rw [P.prop_fld_516, P.prop_fld_952]; rw [P.prop_fld_952] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have h_log_ne_zero_hyp : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast h_le_hyp_5060)).trans P.log_le_fld_26
  have h_mem_hyp_2258 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.prop_fld_276 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_le_hyp_7728 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.core_arithmetic_ne_lem_180
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_le_hyp_3356]
  have h_norm_sum_le_hyp_2 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.val_fld_6436.convex_measure_le_lem_1108.trans P.artin_galois_le_lem_1856
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [polynomial_rings_eq_lem_774]) P.prop_fld_2394).trans h_log_height_hyp_12
    linarith only [this, h_step_hyp_7750]
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := by have := w.val_fld_6436.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_le_hyp_3382, P.prop_fld_1668]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, h_step_hyp_7750]
  exact ⟨val_fld_588, h_le_hyp_5912, hZT, h_log_card_le_hyp_24, h_exp_le_hyp_120, h_le_hyp_2004, h_le_hyp_3356, h_exp_hyp_134, h_abs_le_hyp_20, h_le_hyp_3382, h_le_hyp_7224, h_step_hyp_25622, h_le_hyp_14900, h_log_card_le_hyp_2, h_lt_hyp_496, h_le_hyp_5060, h_log_ne_zero_hyp,
    h_mem_hyp_2258, h_le_hyp_7728, h_norm_sum_le_hyp_2, hlq, h_step_hyp_40126, hY⟩

theorem log_card_le_of_prime_lem_2 {w : CombinatoricsGraphNs232 L} {c c' IsSumEqPred54 cH m : ℕ} {q₀ : Nat.Primes} (P : PrimeProdStruct w c c' IsSumEqPred54 cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.matrix_linear_exists_lem_1364 = P.sumDef_204 n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.sumDef_204 n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (IsSumEqPred54 : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.sumDef_204 n : ℝ) ∧ Real.log (P.sumDef_204 n : ℝ) ≤ Real.log (P.matrix_linear_exists_lem_1364 : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_hyp_25622, -, -, h_lt_hyp_496, -⟩ := log_exp_le_of_prime_lem P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.prop_fld_956 n),
    Real.log_le_log (by exact_mod_cast P.prop_fld_956 n) (by exact_mod_cast h_step_hyp_25622 n hn)⟩⟩
  · rw [P.prop_fld_516, P.prop_fld_952, P.prop_fld_952]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.matrix_linear_eq_lem_4676 _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_hyp_496
    have h := P.prop_fld_956 n
    rw [P.prop_fld_952] at h
    have h_ne_zero_hyp_2012 : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_ne_zero_hyp_1958 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_step_hyp_58120 : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast h_ne_zero_hyp_2012) (by positivity)) (by exact_mod_cast h_ne_zero_hyp_1958)
    rw [P.prop_fld_952]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) h_step_hyp_58120.ne']
    have := P.prop_fld_426 _ hn
    linarith only [this]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs192
