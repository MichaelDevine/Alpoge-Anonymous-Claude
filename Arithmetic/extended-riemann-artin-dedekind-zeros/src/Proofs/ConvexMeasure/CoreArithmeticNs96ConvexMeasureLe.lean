module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs96CombinatoricsGraphNe
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.CoreArithmeticNs872CardExists126
public import Proofs.ConvexMeasure.CoreArithmeticNs872CardEq312
public import Proofs.CoreArithmetic.CoreArithmeticNs872LogLe394
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs774Abs170
public import Proofs.CoreArithmetic.CoreArithmeticNs574CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs602SqrtLe138
public import Proofs.CoreArithmetic.CoreArithmeticNs3530PolynomialRingsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2852LogExpLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs958LogLe726
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.ConvexMeasure.ConvexMeasureNs820ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_482 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∀ β₀ cr h_exists_hyp_18 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < h_exists_hyp_18 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ h_exists_hyp_18 * n →
    ∃ (h₀ M' h_step_hyp_3376 : ℕ), 1 ≤ M' ∧ ((coreArithmeticDef_2400 (coreArithmeticDef_1720 β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((h_step_hyp_3376 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h : ℝ), ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((h_step_hyp_3376 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ h_step_hyp_42068 : ℝ)
        (S : CoreArithmeticNs3078 w sc h η (coreArithmeticDef_1720 β₀) r Φ (2 ^ eq) (2 ^ eq₁) h_step_hyp_58240 ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc (2 ^ eq) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          h_exists_hyp_18 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (h_exists_hyp_18 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) → h_step_hyp_42068 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        MatrixLinearExpansionNs S.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (h_step_hyp_42068 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (ConvexMeasureStruct144 w sc h η r (Λ := Fin (coreArithmeticDef_2400 (coreArithmeticDef_1720 β₀) r h₀) × Fin M')
          (fun α => coreArithmeticDef_484 η (coreArithmeticDef_1720 β₀) r h₀ α.1) (fun s => h_step_hyp_3376 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨h_step_hyp_48562, h_step_hyp_23660, hP⟩ := CoreArithmeticNs872.card_exists_lem_126 hH
  obtain ⟨h_step_hyp_29550, h_step_hyp_1392, CoreArithmeticNs2082, val_fld_4704, hL⟩ := CoreArithmeticNs872.log_card_le_lem_44 hH
  obtain ⟨h_step_hyp_19470, hF⟩ := CoreArithmeticNs872.core_arithmetic_le_lem_4942 (max h_step_hyp_23660 h_step_hyp_1392 + 10 ^ 8)
  refine ⟨max h_step_hyp_48562 (max h_step_hyp_29550 h_step_hyp_19470), 3, by norm_num, fun ce hce β₀ cr h_exists_hyp_18 hβ₀ h_step_hyp_11720 h_step_hyp_41694 h_lt_hyp_1420 => ?_⟩
  have h_le_hyp_2746 : h_step_hyp_48562 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_hyp_5672 : h_step_hyp_29550 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_hyp_5750 : h_step_hyp_19470 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < coreArithmeticDef_1720 β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, mvpoly_poly_eq_lem_1628, h_le_hyp_1434, hP'⟩ := hP ce h_le_hyp_2746 (coreArithmeticDef_1720 β₀) h_exists_hyp_18 hβ h_lt_hyp_1420
  obtain ⟨artinGaloisDef_1328, hL'⟩ := hL ce h_le_hyp_5672
  obtain ⟨cF, hF'⟩ := hF ce h_le_hyp_5750
  refine ⟨CoreArithmeticNs2082 * (CP + 1), by positivity, fun ϑ C' A'' cg val_fld_2606 => ?_⟩
  set K : ℕ := max h_step_hyp_23660 h_step_hyp_1392 + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have val_fld_5760 : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max mvpoly_poly_eq_lem_1628 (max (artinGaloisDef_1328 * 2100) (max cF cg)) + 1 with h_mem_hyp_1054
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨h_step_hyp_21266, h_mem_hyp_2762, hS⟩ := CoreArithmeticNs872.log_le_lem_394 K cS ϑ (100 * (6 * A + 8)) B val_fld_2606
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := coreArithmeticDef_1720 β₀ with h_step_hyp_31898
  have h_le_hyp_9972 : β ≤ 1 / 500 := min_le_right _ _
  have h_le_hyp_1840 : β ≤ β₀ / 3 := min_le_left _ _
  have h_step_hyp_54798 : mvpoly_poly_eq_lem_1628 ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have prop_fld_2202 : artinGaloisDef_1328 * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_le_hyp_5246 : h_step_hyp_23660 ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have h_le_hyp_4746 : h_step_hyp_1392 ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_exists_hyp_18 + CP + |a| + A + 1) with h_step_hyp_40176
  obtain ⟨x₁, hx₁, hN⟩ := CombinatoricsGraphNs958.log_le_lem_726 Λ ϑ (10 ^ 4 * (CP + 1)) val_fld_2606
  refine ⟨max (max h_step_hyp_21266 x₁) 1, le_max_right _ _, fun x hx η hη val_fld_128 n hn hn' r Φ _ _ _ h_step_hyp_58240 eq eq₁ G'
    h_step_hyp_3618 hrn hΦ hG' heq heq' h_le_hyp_3394 h_step_hyp_24572 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : h_step_hyp_21266 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨h_le_hyp_1126, h_step_hyp_21372, h_step_hyp_17220, h_eq_hyp_2686, h_step_hyp_4590⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have h_val_hyp_2 : 0 < 1 / β := one_div_pos.mpr hβ
  have h_eq_hyp_7690 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have h_eq_hyp_34 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have h_le_hyp_15100 := abs_nonneg C'
  have ha0 := abs_nonneg a
  have h_le_hyp_7142 : 10 ^ 6 / β₀ ≤ Λ := by
    rw [h_step_hyp_40176]; linarith only [h_eq_hyp_7690, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have h_step_hyp_6306 : 10 ^ 4 / β ≤ Λ := by
    rw [h_step_hyp_40176]; linarith only [h_eq_hyp_34, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have h_card_le_hyp_262 : 10 ^ 4 * (|B| + |C'| + h_exists_hyp_18 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_step_hyp_40176]; linarith only [h_eq_hyp_7690, h_eq_hyp_34]
  have h_step_hyp_17324 : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_exists_hyp_18 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_step_hyp_40176]; linarith only [h_eq_hyp_34]
  have h_lt_hyp_2296 : 0 < 300 / β := div_pos (by norm_num) hβ
  have h_le_hyp_4022 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have val_fld_1586 : 10 ^ 4 ≤ Real.log x := by linarith only [h_step_hyp_21372, h_card_le_hyp_262, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have h_le_hyp_7894 : 10 ^ 4 ≤ x := by linarith only [h_le_hyp_1126, h_card_le_hyp_262, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have hPL : 3 * |B| + |C'| + h_exists_hyp_18 + 300 / β + 30 ≤ Real.log x := by
    have h_lt_hyp_26 : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [h_step_hyp_21372, h_step_hyp_17324, h_lt_hyp_26, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have h_step_hyp_21112 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_step_hyp_6306, h_le_hyp_1126]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have h_step_hyp_20190 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have h_step_hyp_7336 : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have val_fld_2546 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have core_arithmetic_eq_lem_23628 := pow_nonneg h_le_hyp_4022 6
    nlinarith only [h1, h_step_hyp_4590, core_arithmetic_eq_lem_23628, h_le_hyp_1434]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have h_le_hyp_8176 : 10 ^ 4 ≤ (n : ℝ) := by linarith only [h_step_hyp_17220, hn, h_card_le_hyp_262, hB0, h_le_hyp_15100, ha0, h_lt_hyp_1420, h_le_hyp_1434, val_fld_5760]
  have h_finrank_hyp_52 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have h_eq_hyp_702 : (convexMeasureDef_68 β r : ℝ) ≤ 60 * n / β + 1 := (CombinatoricsGraphNs958.convex_measure_prop_lem_442 hβ h_le_hyp_9972 h_le_hyp_7894 h_step_hyp_21112 hnx h_finrank_hyp_52).1
  have h_le_hyp_5782 : (convexMeasureDef_68 β r : ℝ) + 1 ≤ x ^ 2 := (CombinatoricsGraphNs958.convex_measure_prop_lem_442 hβ h_le_hyp_9972 h_le_hyp_7894 h_step_hyp_21112 hnx h_finrank_hyp_52).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [h_finrank_hyp_52, hnx, h_le_hyp_7894]
  have h_step_hyp_48670 : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_hyp_4022)
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with h_step_hyp_4054
  have h_le_hyp_3464 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with h_le_hyp_8866
  have h_sum_hyp_128 : x ≤ Θ := h_step_hyp_7336 b (by linarith only [ha0, val_fld_5760])
  have h_le_hyp_11990 : 10 ^ 4 ≤ Θ := le_trans h_le_hyp_7894 h_sum_hyp_128
  have h_eq_hyp_4984 : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith only [h_le_hyp_11990]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [schemes_curves_mem_lem_272]
  have h_le_hyp_15194 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := CombinatoricsGraphNs958.combinatorics_graph_le_lem_2514 (one_le_pow₀ h_le_hyp_10286)
  have h_le_hyp_2554 : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := CombinatoricsGraphNs958.combinatorics_graph_le_lem_2514 (one_le_pow₀ (one_le_pow₀ h_le_hyp_10286))
  have h_le_hyp_216 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := CombinatoricsGraphNs958.combinatorics_graph_le_lem_2514 (one_le_pow₀ (one_le_pow₀ h_le_hyp_10286))
  have h_card_le_hyp_68 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos h_eq_hyp_4984 _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos h_eq_hyp_4984 _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos h_eq_hyp_4984 _) _))
  have h_card_abs_le_hyp : ((coreArithmeticDef_2400 β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    CombinatoricsGraphNs958.abs_le_lem_226 (w := convexMeasureDef_68 β r) (c := Fintype.card Φ) h_le_hyp_7894 (by linarith only [val_fld_5760]) h_step_hyp_4054
      (by linarith only [ha0, val_fld_5760, hA₁]) h_le_hyp_5782 h2h h_step_hyp_48670 h_le_hyp_15194 h_le_hyp_2554 h_le_hyp_216
  have h_le_hyp_636 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := h_step_hyp_7336 (2 * A + 2) (by linarith only [val_fld_5760]); linarith only [this, core_arithmetic_eq_lem_1694, h_le_hyp_7142, h_le_hyp_1126]
  have h_log_le_hyp_604 : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    CombinatoricsGraphNs958.tot_deg_le_lem_36 (by linarith only [hPL, hB0, h_lt_hyp_1420, h_lt_hyp_2296]) (by linarith only [val_fld_1586]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, h_card_le_hyp_68, h_card_abs_le_hyp, h_le_hyp_636, h_log_le_hyp_604, fun w sc h h_sum_hyp_216 core_arithmetic_le_lem_1142 => ?_⟩
  subst core_arithmetic_le_lem_1142
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [h_le_hyp_13692])).trans h_sum_hyp_216.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith only [h_step_hyp_26740]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [val_fld_5760, hA₁]
  have h_le_hyp_5666 : A₁ + 2 ≤ b := by linarith only [ha0, val_fld_5760, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, val_fld_5760, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max h_step_hyp_23660 h_step_hyp_1392))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, val_fld_5760, hA₁]
  have h_le_hyp_11104 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    val_fld_128.trans (hmono _ _ (by linarith only [val_fld_5760]))
  have hW : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_le_hyp_12 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact CombinatoricsGraphNs958.card_le_of_matrix_lem_2 h_le_hyp_7894 h_step_hyp_48670 hr1 h_le_hyp_5782 (by linarith only [val_fld_5760, hA₁])
  obtain ⟨hSt, h_ne_zero_hyp_1976⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (ArtinGaloisNs1314 Φ β r))
    hxS h_sum_hyp_216 hn hn' hb₀ h_le_hyp_5666 hab hη h_le_hyp_11104 h_card_le_hyp_12
  obtain ⟨h_step_hyp_56632, heF, h_eq_hyp_1070, h_le_hyp_9464, h_le_hyp_11400, h_le_hyp_8786, h_eq_hyp_1778, h_step_hyp_44408, h_eq_hyp_7612, h_step_hyp_45110⟩ :=
    hF' hx1 (CoreArithmeticNs872.MatrixLinearNs1402.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [h_le_hyp_8176])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with h_step_hyp_5066
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_hyp_8892
  set δ' : ℝ := x ^ (-(A₁ / 4)) with prop_fld_1140
  refine ⟨?_, fun E D R o ν U δ δ₁ h_step_hyp_42068 S ζ h_step_hyp_4904 hE hD hR ho hν hU hU' hδ hδ₁ hζ h_step_hyp_6340 h_eq_hyp_9768 => ?_⟩
  · exact CombinatoricsGraphNs958.log_le_lem_916 hrn h_le_hyp_8176 h_le_hyp_13692 (Real.log_le_log (by linarith only [h_le_hyp_13692]) h_eq_hyp_1070) hcg.le hSt.log_le_fld_56
  set h_step_hyp_55508 : ℝ := max h_step_hyp_42068 0 with h_step_hyp_8750
  obtain ⟨S', hS'⟩ := ArtinDedekindLSeries.Base.CoreArithmeticNs3078.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have h_step_hyp_11104 : MatrixLinearExpansionNs S'.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (h_step_hyp_55508 * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (h_eq_hyp_9768 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have h_le_hyp_13594 : η ≤ x⁻¹ := by
    refine val_fld_128.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, val_fld_5760, hA₁])
  have h_step_hyp_54252 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [h_le_hyp_7894])
  have h_le_hyp_6070 : η ≤ 1 := by linarith only [h_le_hyp_13594, h_step_hyp_54252]
  have h_le_hyp_5230 : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (h_step_hyp_6306.trans h_le_hyp_1126)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact h_le_hyp_13594.trans h2
  have h_le_hyp_11036 : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_step_hyp_41694 (by linarith only [h_le_hyp_8176])) h_step_hyp_3618
    have : 0 < r := by exact_mod_cast h1
    omega
  have h_le_hyp_5134 : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ h_lt_hyp_1032.le
    rw [Real.log_rpow hx0]; nlinarith only [h_le_hyp_4022, val_fld_5760, hA₁]
  have h_step_hyp_62594 : CutOutInWeight.CombinatoricsGraphNs h η β r k₀ := ⟨infPlaceFinPlaceDiscrDef, hβ, by linarith only [h_le_hyp_9972], h_lt_hyp_1032, h_le_hyp_5230, h_le_hyp_11036, h_le_hyp_5134⟩
  have hxA : x ≤ x ^ (A₁ + 2) := h_step_hyp_7336 _ (by linarith only [val_fld_5760, hA₁])
  have h_le_hyp_11284 : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [val_fld_5760, hA₁])
  have h_le_hyp_840 : (convexMeasureDef_68 β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [h_le_hyp_5782, h_le_hyp_11284]
  have h_le_hyp_10698 : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_step_hyp_6306, h_le_hyp_1126, hxA]
  have h_exp_hyp_162 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    CoreArithmeticNs2852.log_exp_le_lem_74 (by linarith only [h_le_hyp_7894]) (by linarith only [val_fld_5760, hA₁]) h_lt_hyp_1032 h_le_hyp_6070
  have h_card_eq_hyp_20 : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [h_step_hyp_8892]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_le_hyp_362 : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [h_card_eq_hyp_20]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have h_abs_le_hyp_40 : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [h_card_eq_hyp_20]; exact mul_le_mul h_step_hyp_48670 hr1 (by positivity) (hxr _)
  have h_sqrt_le_hyp_102 : x * Real.sqrt M₀ ≤ Θ := CombinatoricsGraphNs958.core_arithmetic_eventually_lem_2 h_le_hyp_7894 h_le_hyp_362 h_abs_le_hyp_40 (by linarith only [val_fld_5760, hA₁])
  have h_eq_hyp_8650 : (eq : ℝ) ≤ x ^ 2 := CombinatoricsGraphNs958.combinatorics_graph_le_of_log_lem (by linarith only [val_fld_1586]) val_fld_2546 (Nat.cast_nonneg _) hnx heq'
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_step_hyp_20832 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_eq_hyp_6).trans h_eq_hyp_8650
  have h_log_le_hyp_1020 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := h_step_hyp_20832.trans h_le_hyp_11284
  have h_le_hyp_3096 : δ' ≤ 1 / 100 := CombinatoricsGraphNs958.convex_measure_le_lem_880 (by linarith only [h_le_hyp_7894]) (by linarith only [val_fld_5760, hA₁])
  have h_le_hyp_3186 : h_step_hyp_55508 ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := CombinatoricsGraphNs958.convex_measure_le_lem_880 (by linarith only [h_le_hyp_8176]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := CombinatoricsGraphNs958.convex_measure_le_lem_880 (by linarith only [h_le_hyp_7894]) (by linarith only [val_fld_5760, hA₁])
    exact max_le (by linarith only [h_step_hyp_6340, hnr, hx3]) zero_le_one
  have h_le_hyp_2570 : ∀ α, 0 ≤ AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => CoreArithmeticNs800.prime_spectrum_log_le_lem_2 _ h_lt_hyp_1032.le _ _ _
  have h_sum_le_hyp_114 := CombinatoricsGraphNs958.card_sum_le_lem_6 h_step_hyp_58240 (fun α j k => (S.prop_fld_376 α j k).trans (ConvexMeasureNs820.convex_measure_le_lem_3310 _ _ _ _ _ _))
    (c := 1.9) h_lt_hyp_1032 h_le_hyp_6070 (by norm_num) (by norm_num) (h_finrank_hyp_52.trans hnx)
  have hS0 : 0 ≤ ∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => h_le_hyp_2570 α
  have h_eq_hyp_6460 : 5 + 2 * h_exists_hyp_18 ≤ x := by linarith only [h_card_le_hyp_262, h_le_hyp_1126, hB0, h_le_hyp_15100, ha0, h_le_hyp_1434, val_fld_5760, h_lt_hyp_1420]
  have h_le_hyp_12584 : 5 + 2 * CP ≤ x := by linarith only [h_card_le_hyp_262, h_le_hyp_1126, hB0, h_le_hyp_15100, ha0, h_le_hyp_1434, val_fld_5760, h_lt_hyp_1420]
  have h_le_hyp_6832 : 0 ≤ h * (∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_exists_hyp_18 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg h_lt_hyp_1420.le infPlaceFinPlaceDiscrDef.le) (Nat.cast_nonneg _)) (by positivity))
  have h_step_hyp_60818 : h * (∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_exists_hyp_18 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact CoreArithmeticNs3530.polynomial_rings_le_lem hx1 infPlaceFinPlaceDiscrDef.le h_lt_hyp_1420.le hS0 h_sum_le_hyp_114 h_abs_le_hyp_40 (by positivity) h_step_hyp_20832 h_step_hyp_4904 hE hnx h_eq_hyp_6460
      (CombinatoricsGraphNs958.artin_galois_le_lem_1904 h_le_hyp_7894 (by linarith only [val_fld_5760, hA₁]))
  obtain ⟨h_step_hyp_12502, h_step_hyp_15992, h_step_hyp_24964⟩ := CoreArithmeticNs774.absDef_170 (Y := sc.Y) (w := convexMeasureDef_68 β r) hβ h_lt_hyp_1420 hPL val_fld_1586 hn1 hrn h_eq_hyp_702
    hG'' heq h_le_hyp_3394 h_step_hyp_24572 h_sum_hyp_216.log_le_fld_68
  have h_le_hyp_6332 : eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h_le_hyp_3394)
  obtain ⟨h_step_hyp_41342, h_step_hyp_33894, h_step_hyp_36566, h_step_hyp_63270⟩ := CoreArithmeticNs574.core_arithmetic_prop_of_log_lem_18 (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (h_step_hyp_42068 := h_step_hyp_55508) (eq := eq) (eA := eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n) val_fld_5760 hA₁
    (by nlinarith only [hKA, val_fld_5760, hA₁]) (by nlinarith only [hKA, val_fld_5760, hA₁]) h_le_hyp_1434 h_le_hyp_7894 h_lt_hyp_1032 val_fld_128 hn1 hnx h_le_hyp_4022 val_fld_2546
    (h_eq_hyp_2686.trans hn) heq' h_le_hyp_6332 core_arithmetic_eq_lem_1694 h2h (le_max_right _ _)
    (max_le h_step_hyp_6340 (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨h_step_hyp_42204⟩ := hP' (h_step_hyp_47426 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (CoreArithmeticNs872.MatrixLinearNs1402.mono hx1 h_step_hyp_54798 h_le_hyp_5246 le_rfl hSt) h_step_hyp_62594 h_le_hyp_840 h_le_hyp_10698 h_exp_hyp_162 S' ζ hζ h_step_hyp_11104 hU hU'
    (by positivity) h_sqrt_le_hyp_102 (Real.rpow_nonneg (by linarith only [h_le_hyp_13692]) _) le_rfl hrn h_log_le_hyp_1020
    (Real.rpow_nonneg hx0.le _) h_le_hyp_3096 (Real.rpow_nonneg hx0.le _) h_le_hyp_3096 (le_max_right _ _) h_le_hyp_3186 h_step_hyp_4904 hE
    h_le_hyp_6832 h_step_hyp_60818 le_rfl (Real.sqrt_nonneg _) le_rfl h_le_hyp_3394 h_step_hyp_24572 h_step_hyp_12502 h_step_hyp_41342
  set eA : ℕ := eq₁ - 3 * convexMeasureDef_68 β r - 9 * sc.n with h_step_hyp_44916
  have h_card_eq_hyp_64 : (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) : ℝ) = Fintype.card (ArtinGaloisNs1314 Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_mem_hyp_2698 : (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [h_card_eq_hyp_64]
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul h_card_le_hyp_12 h_le_hyp_15194 (Nat.cast_nonneg _) h_le_hyp_3464
      _ = 2 * Θ ^ 451 := by ring
  have h_le_hyp_12120 : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos h_eq_hyp_4984 _)
  have h_le_hyp_1932 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have h_le_hyp_9806 : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have h_le_hyp_1252 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [h_le_hyp_11990, pow_nonneg h_le_hyp_3464 451]
  have h_card_le_hyp_156 : (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    h_mem_hyp_2698.trans (h_le_hyp_1252.trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)))
  have h_step_hyp_46594 : CoreArithmeticNs872.MatrixLinearNs1402 ce artinGaloisDef_1328 h_step_hyp_1392 B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂)) :=
    CoreArithmeticNs872.MatrixLinearNs1402.pow hx1 (by norm_num) h_card_le_hyp_156 (CoreArithmeticNs872.MatrixLinearNs1402.mono hx1 prop_fld_2202 h_le_hyp_4746 le_rfl hSt)
  have h_le_hyp_12596 : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast h_le_hyp_6332 : (eA : ℝ) ≤ eq).trans h_eq_hyp_8650
  obtain ⟨h_step_hyp_7658, h_step_hyp_58306⟩ := CombinatoricsGraphNs958.IsSumMemPred8 (b := b) h_le_hyp_7894 (by linarith only [val_fld_5760]) (by linarith only [ha0, val_fld_5760, hA₁])
    h2h core_arithmetic_eq_lem_1694 (h_finrank_hyp_52.trans hnx) h_le_hyp_12596
  have h_le_hyp_13276 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos infPlaceFinPlaceDiscrDef (by linarith only [h_le_hyp_13692]))]
    nlinarith only [Real.exp_one_lt_d9, h_step_hyp_26740, h_le_hyp_13692]
  have h_step_hyp_56016 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    CoreArithmeticNs2852.combinatorics_graph_le_lem_1892 schemes_curves_mem_lem_272 val_fld_5760 (by linarith only [val_fld_1586]) h_le_hyp_13276 h_ne_zero_hyp_1976
  have h_le_hyp_6708 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [h_le_hyp_11990]) (le_self_pow₀ h_le_hyp_10286 (by norm_num))
    rw [pow_succ]; nlinarith only [h_le_hyp_2554, hY, pow_nonneg (pow_nonneg h_le_hyp_3464 2100) 300]
  obtain ⟨h_step_hyp_14580, h_step_hyp_39120, h_step_hyp_27130⟩ := CoreArithmeticNs602.sqrt_le_lem_138 h_le_hyp_11990 h_le_hyp_13692 (Nat.le_add_left _ _) h_eq_hyp_7612 h_le_hyp_2554 h_le_hyp_216
  have h_log_le_hyp_32 : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    CoreArithmeticNs2852.log_le_lem_1572 h_le_hyp_13692 h_eq_hyp_1070 (by linarith only [val_fld_1586]) val_fld_5760 h_ne_zero_hyp_1976
  have h_log_le_hyp_234 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right h_le_hyp_12596 (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) h_log_eq_hyp_6).trans h_le_hyp_11284)
  have h_lt_hyp_758 : ∀ p : ArtinGaloisNs1314 Φ β r × Fin N₂, 0 ≤ AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    fun p => CoreArithmeticNs800.prime_spectrum_log_le_lem_2 _ h_lt_hyp_1032.le _ _ _
  have h_ne_zero_hyp_1978 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => h_lt_hyp_758 p
  have h_step_hyp_16866 := CombinatoricsGraphNs958.card_sum_le_lem_6 (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1)
    (fun p j k => (CoreArithmeticNs3244.combinatorics_graph_prop_lem_146 infPlaceFinPlaceDiscrDef h_lt_hyp_1032 hβ (by linarith only [h_le_hyp_9972]) h_le_hyp_11036 h_le_hyp_5134 p.1).2.1 j k)
    (c := 1.8) h_lt_hyp_1032 h_le_hyp_6070 (by norm_num) (by norm_num) (h_finrank_hyp_52.trans hnx)
  have h_ne_zero_hyp_1666 : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have h_mem_hyp_18 : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_eq_hyp_6).trans h_le_hyp_12596
  have h_step_hyp_39974 : h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine CoreArithmeticNs3530.polynomial_rings_le_lem hx1 infPlaceFinPlaceDiscrDef.le (by linarith only [h_le_hyp_1434]) h_ne_zero_hyp_1978 h_step_hyp_16866 h_mem_hyp_2698 h_ne_zero_hyp_1666 h_mem_hyp_18 h_step_hyp_4904 hE hnx h_le_hyp_12584 ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, val_fld_5760, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [h_le_hyp_11990, pow_nonneg h_le_hyp_3464 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h_le_hyp_5758 : 0 ≤ h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le h_ne_zero_hyp_1978) h_ne_zero_hyp_1666)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h_le_hyp_1434]) infPlaceFinPlaceDiscrDef.le) (Nat.cast_nonneg _)) (by positivity))
  have h_le_hyp_4500 : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg h_le_hyp_3464 _) (add_nonneg (Real.rpow_nonneg (by linarith only [h_le_hyp_13692]) _)
      (Real.rpow_nonneg (by linarith only [h_le_hyp_13692]) _))
  have h_le_hyp_13090 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [h_le_hyp_1434]) (by positivity)
  have h_step_hyp_60090 : h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η)) *
      (eA * Real.log 2) + h * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨h_step_hyp_26854⟩ := hL' (h_step_hyp_47426 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (h_step_hyp_3376 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 h_step_hyp_46594 h_step_hyp_62594 hrn h_le_hyp_12120 h_step_hyp_7658 h_step_hyp_58306 h_step_hyp_56016
    h_le_hyp_1932 h_le_hyp_6708 h_le_hyp_9806 h_step_hyp_14580 h_log_le_hyp_32 h_step_hyp_15992 h_step_hyp_24964 h_log_le_hyp_234 (by omega) (pow_nonneg h_le_hyp_3464 _) le_rfl h_le_hyp_5758 h_step_hyp_39974
    h_le_hyp_4500 h_step_hyp_39120 h_le_hyp_13090 h_step_hyp_60090 (Real.sqrt_nonneg _) h_step_hyp_33894 h_step_hyp_36566 h_step_hyp_42204
  have h_eq_hyp_8336 := CombinatoricsGraphNs958.sum_le_of_prime_lem_10 (by linarith only [val_fld_4704]) (by linarith only [h_le_hyp_1434]) h_step_hyp_4904
    (by linarith only [h_le_hyp_8176] : (3 : ℝ) ≤ sc.n)
  have h_step_hyp_49712 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := h_step_hyp_63270.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have h_step_hyp_48512 : TensorLiouvilleNs168.logCardSumDef_2 h η r
      (fun α : Fin (coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => coreArithmeticDef_484 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (CoreArithmeticNs2082 * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      TensorLiouvilleNs168.logCardSumDef_2 h η r
      (fun α : Fin (coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => coreArithmeticDef_484 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (CoreArithmeticNs2082 * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold TensorLiouvilleNs168.logCardSumDef_2
    have := mul_le_mul_of_nonneg_left h_eq_hyp_8336 (mul_nonneg infPlaceFinPlaceDiscrDef.le (Nat.cast_nonneg (Fintype.card
      ((Fin (coreArithmeticDef_2400 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := AbelianHeightsNs16.mono h_step_hyp_48512 le_rfl h_step_hyp_27130 h_step_hyp_49712 h_step_hyp_26854
  exact ⟨s'⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96
