module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe34
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrimePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1302
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeLe20

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.WittSubspaceNs8

set_option maxHeartbeats 800000 in
open AnalyticZeroFree.ConvexMeasureNs346 in
theorem prime_le_lem_20 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : IsLogSqrtExistsPred L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (g : CoreArithmeticNs2422) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q →
      w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (absDef_2 (2 ^ h) a (logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := log_sqrt_le_of_galois_lem L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r h_step_hyp_40672 hr val_fld_6034
  have h_le_hyp_14146 := h_step_hyp_40672.1
  have hreg := h_step_hyp_40672.artin_galois_eq_lem_2404
  have h_step_hyp_12894 := h_le_hyp_14146.artin_galois_eq_lem_2404
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := h_step_hyp_12894.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_12986 : (10 : ℝ) ^ 6 ≤ m := h_le_hyp_14146.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_hyp_5492 : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_le_hyp_14146.prop_fld_1016
  have h_le_hyp_14742 : (m : ℝ) ≤ S := by simpa using h_le_hyp_5492 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := h_le_hyp_14146.prop_fld_920
  have h_log_le_hyp_546 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_le_hyp_14742).trans h_le_hyp_14146.log_le_fld_66
  have h_le_hyp_5018 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_le_hyp_11902 : (200 * ℓ) ^ (c + 50) ≤ m := h_le_hyp_14146.prop_fld_428
  have h_mem_hyp_1648 : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ h_le_hyp_5018 (show 1 ≤ c + 50 by omega)
    linarith
  have h_step_hyp_17266 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ h_le_hyp_5018 (by omega)).trans h_le_hyp_11902)
  have h_step_hyp_58658 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ h_le_hyp_5018 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have h_step_hyp_61114 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul h_step_hyp_17266 h_mem_hyp_1648 (by linarith) (by linarith)
  have h_le_hyp_11022 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := h_le_hyp_11022.trans h_le_hyp_14146.artin_galois_le_lem_1336
  have h_le_hyp_12958 : 1 ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_le_hyp_14636 : (1 : ℝ) ≤ k * S := by nlinarith
  have prop_fld_236 : g.β ≤ g.convexMeasureDef_266 Lp := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
    have := g.val_fld_5168
    nlinarith
  have h_lt_hyp_588 : 0 < g.convexMeasureDef_266 Lp := lt_of_lt_of_le g.val_fld_5168 prop_fld_236
  have h_le_hyp_15144 : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := h_le_hyp_14146.prop_fld_1486
    nlinarith
  have h_le_hyp_4108 : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := h_le_hyp_14146.prop_fld_1894.trans h_le_hyp_15144
  have h_le_hyp_12148 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ h_le_hyp_14636
  have h_le_hyp_6868 : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have h_step_hyp_54406 : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans h_le_hyp_6868
  have h_step_hyp_41892 : (1 : ℝ) ≤ wd := h_le_hyp_11022.trans h_step_hyp_54406
  have h_eq_hyp_7906 : (0 : ℝ) < wd := by linarith
  have h_le_hyp_12754 : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact h_le_hyp_5492 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have prop_fld_212 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have h_le_hyp_12478 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_1422 : (m : ℝ) ^ 2 ≤ S := h_le_hyp_5492 2 (by omega)
  have h_le_hyp_3330 : (m : ℝ) ^ 4 ≤ S := h_le_hyp_5492 4 (by omega)

  have h_eq_hyp_76 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_le_hyp_14146.core_arithmetic_le_lem_2526
  have hh := convex_measure_le_of_log_lem_20 hm1 h_eq_hyp_76 h_log_le_hyp_546
  have h_step_hyp_53824 : (h : ℝ) ≤ 14 * m := by linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) < 2 ^ h := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have h_le_hyp_6970 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have h_eq_hyp_6562 : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have h_le_hyp_1816 : (q : ℝ) ≤ q₁ := by
    rw [h_eq_hyp_6562]; exact le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le (one_le_pow₀ h_le_hyp_6970)
  have h_log_hyp_70 : Real.log q ≤ m * ℓ ^ 2 := val_fld_6034.2
  have h_log_hyp_482 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := h_le_hyp_14146.log_le_fld_66
    push_cast at h2
    linarith
  have h_log_le_hyp_1216 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg h_le_hyp_6970
  have h_log_le_hyp_402 : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [h_eq_hyp_6562, Real.log_mul polynomial_rings_eq_lem_1442.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh h_log_hyp_482 h_log_le_hyp_1216 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_12986 (sq_nonneg _)
      nlinarith
    linarith
  have h_le_hyp_12394 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_mem_hyp_1648 2
  have h_step_hyp_24668 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_12394 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have h_step_hyp_3496 : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (h_step_hyp_24668.trans hsq)
  have h_le_hyp_9138 : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (h_step_hyp_24668.trans h_le_hyp_3330)
  have h_le_hyp_6458 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have h_le_hyp_6902 : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 h_le_hyp_6458 zero_le_one (by linarith)
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have h_le_hyp_15026 : m * ℓ ^ 2 ≤ S := by linarith
  have h_le_hyp_2540 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_hyp_41892
  have h_eq_hyp_2772 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have h_le_hyp_540 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_eq_hyp_2772 _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ h_le_hyp_540 (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h_norm_lt_hyp_42 : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ h_le_hyp_540
  have h_eq_hyp_1520 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := val_fld_6034.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have h_step_hyp_1110 : (Fintype.card w.D : ℝ) ≤ ℓ := w.finrank_card_le_lem_22.trans h_step_hyp_40672.2.2
  have h_log_lt_hyp_62 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have h_log_le_hyp_860 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have h_step_hyp_9008 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul h_mem_hyp_1648 (mul_le_mul_of_nonneg_left h_le_hyp_12394 hm0.le) (by positivity) hm0.le
    nlinarith
  have h_step_hyp_16140 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have h_le_hyp_12662 : (m : ℝ) ^ 5 ≤ S := h_le_hyp_5492 5 (by omega)
  have h_diff_hyp_96 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul h_step_hyp_1110 h_log_hyp_70 h_log_lt_hyp_62 (by linarith)).trans (h_step_hyp_9008.trans h_le_hyp_3330)
  have h_log_card_le_hyp_22 : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul h_step_hyp_1110 h_log_le_hyp_402 h_log_le_hyp_860 (by linarith)
    linarith
  have h_step_hyp_46940 : w.ArtinGaloisNs1154 ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨h_diff_hyp_96, h_eq_hyp_1520⟩
  have h_step_hyp_45774 : w.ArtinGaloisNs1154 ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨h_log_card_le_hyp_22, fun P hP => (h_eq_hyp_1520 P hP).trans h_le_hyp_1816⟩
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := h_norm_lt_hyp_42.trans h_le_hyp_14146.prop_fld_48
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_log_hyp_74 : Real.log Y ≤ ℓ := by
    have h1 := (h_le_hyp_14146.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (h_le_hyp_14146.log_le_fld_20 P₀ hP₀)
  have h_step_hyp_14172 : w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ :=
    CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_step_hyp_40672.2.1
  have h_le_hyp_9786 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_14636 (by omega : c ≤ c + 50)) core_arithmetic_exists_lem_758.le).trans h_le_hyp_4108
  have h_le_hyp_3770 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ h_le_hyp_540 (by omega)).trans h_le_hyp_14146.prop_fld_48
  have hper := fun B hB => convex_measure_prop_of_log_sqrt_lem_8 (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) h_le_hyp_12986 hr h_step_hyp_41892 hℓ h_log_le_hyp_546
    h_mem_hyp_1648 h_step_hyp_17266 hB hsq h_le_hyp_3330 hS1 core_arithmetic_exists_lem_758 h_le_hyp_9786 h_le_hyp_3770 h_le_hyp_14146.prop_fld_36
  have h_cont_hyp_88 : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B := fun B =>
    Real.coe_toNNReal _ (log_le_lem_570 B)
  obtain ⟨hs1, det_eq_lem_132⟩ := log_sum_le_lem_22 h_le_hyp_12986 hr h_eq_hyp_7906 hℓ h_log_le_hyp_546
  have hcard : ((Finset.Icc 2 (convexMeasureDef_534 m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (convexMeasureDef_534 m)).card ≤ m := by rw [Nat.card_Icc]; unfold convexMeasureDef_534; omega
    exact_mod_cast this
  have h_le_hyp_9092 : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right h_mem_hyp_1648 hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have h_step_hyp_25618 : ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) * (combinatorics_graph_le_lem_1572 B : ℝ) ≤ S := by
    simp only [h_cont_hyp_88]; linarith
  have h_le_hyp_15336 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have h_step_hyp_61742 : ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) *
        ((combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
        (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [h_cont_hyp_88]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h_step_hyp_14216 : (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
        (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have deriv_card_coeff_prop_lem : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) h_le_hyp_15336
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 deriv_card_coeff_prop_lem
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have h_step_hyp_47444 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left h_step_hyp_61114 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ h_step_hyp_41892 : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := h_le_hyp_14146.prop_fld_36
    have h_step_hyp_61424 : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have h_le_hyp_12414 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_58658 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (combinatorics_graph_le_lem_1572 B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [h_cont_hyp_88]
    have hsplit : ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
        convexMeasureDef_444 B * (10 * (combinatorics_graph_le_lem_1572 B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B * (combinatorics_graph_le_lem_1572 B : ℝ) +
        ((Finset.Icc 2 (convexMeasureDef_534 m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
        convexMeasureDef_444 B * (combinatorics_graph_le_lem_1572 B : ℝ)) + ((Finset.Icc 2 (convexMeasureDef_534 m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
        convexMeasureDef_444 B * (combinatorics_graph_le_lem_1572 B : ℝ)) + ((Finset.Icc 2 (convexMeasureDef_534 m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right h_mem_hyp_1648 hm0.le
    linarith
  have h_sqrt_le_hyp_86 : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have h_step_hyp_22156 : w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal •
          AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (convexMeasureDef_580 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (combinatorics_graph_le_lem_1572 B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) *
          ((combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (combinatorics_graph_le_lem_1572 B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (convexMeasureDef_534 m)) (fun B => convexMeasureDef_580 m wd r B)
      (fun B => B + 5) combinatorics_graph_le_lem_1572 (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal)
      hreg h_step_hyp_40672.2.2 h_step_hyp_14172 (by linarith) h_le_hyp_14146.log_le_fld_66 h_le_hyp_14146.log_le_fld_86 h_log_hyp_74 h_sqrt_le_hyp_86
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_le_hyp_14146.artin_galois_le_lem_1336) h_step_hyp_45774 matrix_linear_eq_lem_13028 h_log_le_hyp_402 h_step_hyp_3496 (hcard.trans h_le_hyp_14742) hper h_step_hyp_25618
      (by rw [h_step_hyp_61742]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [h_step_hyp_12894.2.1])
  have h_eq_hyp_9734 : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal •
          AnalyticZeroFree.card_exists_lem_2 (AnalyticZeroFree.convexMeasureDef_92 k (convexMeasureDef_580 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (combinatorics_graph_le_lem_1572 B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (logSumDef_16 m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [log_sum_mem_lem_28 (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (convex_measure_le_lem_3060 m k wd r μ i)]
  rw [h_eq_hyp_9734] at h_step_hyp_22156
  have h_le_hyp_10010 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h_le_hyp_5018)
  exact AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs346.convex_measure_prop_lem_1302 hreg h_le_hyp_12986 h_le_hyp_12958 h_eq_hyp_7906 hr0 hq₁ h_step_hyp_46940 h_step_hyp_45774 h_eq_hyp_76 h_step_hyp_53824 (h_le_hyp_5492 50 (by omega))
    (by rw [h_step_hyp_61742]) (h_step_hyp_14216.trans h_le_hyp_12414) (h_step_hyp_14216.trans h_step_hyp_47444) h_le_hyp_12754 h_le_hyp_10010 he₀ h_step_hyp_22156

end AnalyticZeroFree.Field.Quantitative
