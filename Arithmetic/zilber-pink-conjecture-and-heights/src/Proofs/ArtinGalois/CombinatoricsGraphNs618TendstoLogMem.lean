module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart44
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumMemMono
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogHeightLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.WittSubspaceNs8

namespace ArtinGaloisNs2102

private theorem tendsto_log_mem_of_abs_lem {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.convexMeasureDef_266 L) ∧
      t.IsSumLtPred4 L = ∑ d ∈ Finset.range n', core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.exp_mono_sum_exists_lem hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, h_le_hyp_14560, hpi⟩ := hi d
    rw [hpi, CoreArithmeticNs2422.convexMeasureDef_266, CoreArithmeticNs2422.expDef_32]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_14560) g.val_fld_6058.le)) g.val_fld_5168.le
  · push_neg at hL
    have h0 : t.scheme_eq_lem_284 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have witt_subspace_eq_zero_lem_174 : ∀ i, t.scheme_eq_lem_284 i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : TowerConstants g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.exp_mono_sum_exists_lem (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, matrix_linear_eq_zero_lem_1390, hpi⟩ := hi d
      have h_step_hyp_4400 : i = 0 := by omega
      subst h_step_hyp_4400
      rw [hpi, CoreArithmeticNs2422.convexMeasureDef_266, CoreArithmeticNs2422.expDef_32]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.val_fld_6058.le))
    · rw [← hsum]
      funext m μ
      simp [TowerConstants.IsSumLtPred4, TowerConstants.card_le_lem_910, witt_subspace_eq_zero_lem_174]

end ArtinGaloisNs2102

theorem prime_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : IsLogExpPrimeExistsPred L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (g : CoreArithmeticNs2422) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : TowerConstants g Lp),
      w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q →
      w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.IsSumLtPred4 Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := AnalyticZeroFree.Field.Quantitative.log_le_of_galois_lem L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR core_arithmetic_eq_lem_4152 hB
  obtain ⟨p, hmono, h_step_hyp_47598, hpj, hsum⟩ := ArtinGaloisNs2102.tendsto_log_mem_of_abs_lem t core_arithmetic_eq_lem_4152
  have h_mem_hyp_1262 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.artin_galois_eq_lem_2404.1
  have h_le_hyp_5492 : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.prop_fld_1016
  have h_step_hyp_7750 : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.prop_fld_920
  have h_mem_hyp_1648 : ℓ ≤ m := by
    have h_le_hyp_5018 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.prop_fld_920]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ h_le_hyp_5018 (by omega)
      _ ≤ m := hR.1.prop_fld_428
  have hpr : 1 ≤ g.expDef_32 Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.val_fld_6058.le)
  have hX1 : 1 ≤ S * g.expDef_32 Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have h_step_hyp_6392 : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.prop_fld_2196
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) h_step_hyp_6392
  have h_step_hyp_42764 : g.β ≤ g.convexMeasureDef_266 Lp := le_mul_of_one_le_right (by linarith) hpr
  have h_le_hyp_5470 : ∀ e ≤ 40 * (c + 31) + 2, g.convexMeasureDef_266 Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.prop_fld_1486
  have h_le_hyp_952 : g.convexMeasureDef_266 Lp ≤ wd := by simpa using h_le_hyp_5470 0 (Nat.zero_le _)
  have h_step_hyp_41892 : 1 ≤ wd := by linarith
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_le_hyp_10870 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have h_step_hyp_53576 : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (h_le_hyp_952.trans h_le_hyp_10870)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [h_step_hyp_47598 d]
  have h_eq_hyp_526 : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (h_step_hyp_53576 d) c).trans (pow_le_pow_right₀ hA1 h_mem_hyp_1262)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_lt_hyp_362 : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have h_step_hyp_31808 : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.prop_fld_48
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have prop_fld_212 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_log_hyp_70 : Real.log q ≤ (m : ℝ) ^ 3 := by
    have h_le_hyp_12394 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 h_mem_hyp_1648 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_12394 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have h_step_hyp_39642 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_5492
  have h_le_hyp_4916 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have h_le_hyp_4048 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le matrix_linear_eq_zero_lem_508 h_step_hyp_41892
    have h_le_hyp_2812 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) h_le_hyp_2812 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have h_sum_hyp_90 : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2) := by
    have h_le_hyp_4158 : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.convexMeasureDef_266 Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.convexMeasureDef_266 Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_4158 (by positivity)) (by linarith)
      _ = g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.log_height_le_lem (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.artin_galois_eq_lem_2404 ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (h_mem_hyp_1648.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_5492
  ·
    exact CombinatoricsGraphNs232.ArtinGaloisNs718.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_mem_hyp_1262)) hR.2.1
  ·
    have h_lt_hyp_424 : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) h_lt_hyp_362.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.log_le_fld_20 P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left h_lt_hyp_424 (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := prop_fld_212
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_5492
    nlinarith
  ·
    exact h_le_hyp_2972.trans (h_step_hyp_47598 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [h_step_hyp_47598 d]
    have log_height_finrank_le_lem_62 : S * p (d + 1) / p d ≤ S * g.expDef_32 Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.expDef_32 Lp * p d :=
        calc p (d + 1) ≤ g.convexMeasureDef_266 Lp := hpj _
          _ = g.β * g.expDef_32 Lp := rfl
          _ ≤ p d * g.expDef_32 Lp := mul_le_mul_of_nonneg_right (h_step_hyp_47598 d) (by linarith)
          _ = g.expDef_32 Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.expDef_32 Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.expDef_32 Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.expDef_32 Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) log_height_finrank_le_lem_62 c
      _ ≤ (S * g.expDef_32 Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 h_mem_hyp_1262
      _ ≤ g.β := hR.1.prop_fld_2196
      _ ≤ p d := h_step_hyp_47598 d
  ·
    exact (h_eq_hyp_526 _).trans hR.1.prop_fld_48
  ·
    exact (h_eq_hyp_526 _).trans hR.1.prop_fld_366
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h_step_hyp_31808 _) (h_eq_hyp_526 _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (h_log_hyp_70.trans prop_fld_212)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.finrank_card_le_lem_22.trans (hR.2.2.trans h_mem_hyp_1648)
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd h_log_hyp_70 h_log_lt_hyp_62 (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_5492
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left h_le_hyp_4916 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2) := h_sum_hyp_90
      _ ≤ wd := h_le_hyp_5470 _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := h_le_hyp_10870
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.prop_fld_36
  ·
    have h_le_hyp_14602 : S ^ 30 ≤ g.convexMeasureDef_266 Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_hyp_6392).trans h_step_hyp_42764
    have hj1 : g.convexMeasureDef_266 Lp ≤ g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.convexMeasureDef_266 Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := h_le_hyp_5470 _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have h_lt_hyp_1844 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ h_lt_hyp_1844.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have h_eq_hyp_7130 : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_hyp_5492
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ h_lt_hyp_1844.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left h_eq_hyp_7130 (by positivity)
    linarith

end AnalyticZeroFree.Field.Quantitative
