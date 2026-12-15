module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe34Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrime
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasure900
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmetic2860
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart31
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe642

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs346
open AnalyticZeroFree.WittSubspaceNs8


theorem convex_measure_prop_lem_1302 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : ConvexMeasureNs2052 ω S G) (h_le_hyp_12986 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_eq_hyp_7906 : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_step_hyp_46940 : ArtinGaloisNs1154 ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_step_hyp_45774 : ArtinGaloisNs1154 ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (h_step_hyp_53824 : (h : ℝ) ≤ 14 * m) (h_le_hyp_5492 : (m : ℝ) ^ 50 ≤ S)
    (h_step_hyp_334 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (h_step_hyp_47444 : T ≤ G / 2)
    (h_le_hyp_12754 : 4 * S ^ 47 ≤ wd) (h_le_hyp_10010 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (h_mem_hyp_342 : w.ConvexMeasureNs74 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (logSumDef_16 m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (absDef_2 (2 ^ h) a (logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have hm0 : (0 : ℝ) < m := by linarith
  have h_le_hyp_1540 : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_le_hyp_5492
  have h_le_hyp_14742 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := convex_measure_le_lem_2014 h_le_hyp_12986
  have hmw : (12 : ℝ) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) ∧ (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_le_hyp_12986 ⊢; linarith)
    unfold convexMeasureDef_900
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (convexMeasureDef_534 m + 1) by omega)
    · exact_mod_cast (show 4 * (convexMeasureDef_534 m + 1) ≤ m by unfold convexMeasureDef_534; omega)
  have h_le_hyp_10286 : 1 ≤ logDef_4 (convexMeasureDef_534 m) := by
    unfold logDef_4
    have h1 : Real.log 2 ≤ Real.log (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have h_eq_hyp_5222 : logDef_4 (convexMeasureDef_534 m) ≤ S := by
    unfold logDef_4
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < convexMeasureDef_900 (convexMeasureDef_534 m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have h_le_hyp_5238 : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply convex_measure_le_lem_826 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, ConvexMeasureNs1910 (2 * m) ((fun (_ : Nat.Primes) i μ => (logSumDef_16 m k wd r μ i).toNNReal) P) :=
    fun _ _ => convex_measure_eq_lem_3890 h_le_hyp_12986 hk h_eq_hyp_7906 hr0
  have h_mem_hyp_3554 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (logSumDef_16 m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ logDef_4 (convexMeasureDef_534 m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (convex_measure_le_lem_3060 m k wd r μ i)]
    exact convex_measure_le_lem_2060 h_le_hyp_12986 hk h_eq_hyp_7906 hr0 μ i
  have h_le_hyp_5700 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have h_le_hyp_9016 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_7396 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have h_exp_hyp_182 : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have h_le_hyp_8850 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans h_exp_hyp_182
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := convex_measure_prop_of_prime_lem_4 w hreg h_le_hyp_5238 h_le_hyp_10286 h_eq_hyp_5222 hq₁ h_step_hyp_46940 h_step_hyp_45774 ha h_mem_hyp_3554 hB he h_mem_hyp_342
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (absDef_2 (2 ^ h) a (logSumDef_16 m k wd r μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (logSumDef_16 m k wd r μ i).toNNReal) P i μ : ℝ) / logDef_4 (convexMeasureDef_534 m) - α))) := by
    funext P α i μ
    rw [convex_measure_eq_lem_7536]
    simp only [Real.coe_toNNReal _ (convex_measure_le_lem_3060 m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine convex_measure_prop_of_prime_lem_56 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_10010 h_eq_hyp_7906.le
      linarith
    have h_step_hyp_61424 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_10010 h_eq_hyp_7906.le
      linarith
    calc (2 : ℝ) ^ h / logDef_4 (convexMeasureDef_534 m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / logDef_4 (convexMeasureDef_534 m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_le_hyp_10286) h_step_hyp_61424
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / logDef_4 (convexMeasureDef_534 m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have h_step_hyp_4904 : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / logDef_4 (convexMeasureDef_534 m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / logDef_4 (convexMeasureDef_534 m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_le_hyp_10286) h_step_hyp_4904
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := h_exp_hyp_182
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

theorem convex_measure_prop_of_log_sqrt_lem_8 {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (h_le_hyp_12986 : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_step_hyp_41892 : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (h_log_le_hyp_546 : Real.log m ≤ ℓ) (h_mem_hyp_1648 : ℓ ≤ m)
    (h_step_hyp_17266 : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (convexMeasureDef_534 m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (h_le_hyp_3330 : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (core_arithmetic_exists_lem_758 : (0 : ℝ) < k) (h_le_hyp_6868 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((combinatorics_graph_le_lem_1572 B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ convexMeasureDef_580 m wd r B / k ∧ convexMeasureDef_580 m wd r B ^ c ≤ Y ∧ convexMeasureDef_580 m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (combinatorics_graph_le_lem_1572 B : ℝ) / S) ≤ 1 / 2 ∧
      (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨val_fld_2436, h_card_le_hyp_130⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_le_hyp_12986 ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_hyp_7750 : (0 : ℝ) ≤ ℓ := by linarith
  have h_eq_hyp_7906 : (0 : ℝ) < wd := by linarith
  have val_fld_3706 : B ≤ m := by unfold convexMeasureDef_534 at h_card_le_hyp_130; omega
  have h_le_hyp_3052 : (B : ℝ) ≤ m := by exact_mod_cast val_fld_3706
  have h_le_hyp_6156 : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
  have h_log_le_hyp_1030 : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) h_le_hyp_3052).trans h_log_le_hyp_546
  have hN := convex_measure_le_of_log_lem_12 val_fld_2436 hℓ h_log_le_hyp_1030
  obtain ⟨h_prod_ne_zero_hyp_6, hW⟩ := log_le_lem_642 val_fld_2436
  obtain ⟨h_step_hyp_54602, h_step_hyp_17370⟩ := convex_measure_le_lem_3954 h_le_hyp_12986 val_fld_2436 h_card_le_hyp_130 hr h_eq_hyp_7906
  rw [Real.coe_toNNReal _ h_prod_ne_zero_hyp_6]
  have h_le_hyp_2228 : 0 ≤ convexMeasureDef_580 m wd r B := by linarith
  have h_le_hyp_11790 : convexMeasureDef_580 m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h_le_hyp_6156
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have h_le_hyp_6124 : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_3052 2
  have h_eq_hyp_1912 : (combinatorics_graph_le_lem_1572 B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_6124 h_step_hyp_7750
    linarith
  have val_fld_4070 : (0 : ℝ) ≤ combinatorics_graph_le_lem_1572 B := Nat.cast_nonneg _
  have h_le_hyp_8788 : Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B * combinatorics_graph_le_lem_1572 B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN val_fld_4070 (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have prop_fld_212 : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have h_le_hyp_10670 : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_1648 (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) h_step_hyp_41892
    linarith
  have h_step_hyp_46850 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have h_step_hyp_41014 : 18200 * (m : ℝ) ≤ S := by linarith
  have h_le_hyp_2946 : convexMeasureDef_580 m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_508 h_eq_hyp_7906.le
    linarith
  refine ⟨by omega, by unfold convexMeasureDef_534 at h_card_le_hyp_130; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ core_arithmetic_exists_lem_758]
    linarith
  · refine (pow_le_pow_left₀ h_le_hyp_2228 ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc convexMeasureDef_580 m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ h_le_hyp_2228 h_le_hyp_2946 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have val_fld_3474 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h_le_hyp_6156 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) val_fld_3474
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B * (10 * (combinatorics_graph_le_lem_1572 B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B * combinatorics_graph_le_lem_1572 B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h_mem_hyp_1648 (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have h_step_hyp_21172 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have h_le_hyp_15336 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  h_step_hyp_7750 c
    have s1 : (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul h_eq_hyp_1912 h_le_hyp_11790 h_le_hyp_2228 (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 h_step_hyp_21172) h_le_hyp_15336
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_left h_step_hyp_17266 (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   h_step_hyp_41892
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have matrix_linear_eq_lem_9940 : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have h_step_hyp_61424 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := witt_subspace_eq_lem_2272
      _ = 364 * ((m : ℝ) ^ 5 * wd) := matrix_linear_eq_lem_9940
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end ConvexMeasureNs346
end AnalyticZeroFree
