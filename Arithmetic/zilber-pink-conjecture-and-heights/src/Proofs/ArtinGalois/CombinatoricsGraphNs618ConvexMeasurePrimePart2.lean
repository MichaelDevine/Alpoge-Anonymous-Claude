module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart12
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticLe
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2018CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2018CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.CoreArithmeticNs2018

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem convex_measure_prop_of_prime_lem_54 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.ConvexMeasureNs74 ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem convex_measure_prop_of_prime_lem_36 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.ConvexMeasureNs74 ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.ConvexMeasureNs74 ω S n a β q B e := fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs1088.tensorLiouvilleDef_6 h₁ h₂ (h X hX)

theorem convex_measure_eq_lem_5080 (h : IsLogSqrtExistsPred L) : IsLogExpPrimeExistsPred L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg h_lt_hyp_1864 hT hTS h_step_hyp_14172 h_le_hyp_15186 hj hjn hlo hX hlh hY hΛ hq h_step_hyp_43328
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with h_step_hyp_33144
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have val_fld_5610 : 1 ≤ C := by omega
  have h_eq_zero_hyp_128 : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h_le_hyp_15048 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ T := w.val_fld_6436.convex_measure_le_lem_1108.trans h_lt_hyp_1864
  have h_step_hyp_59736 : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul h_step_hyp_60940 hx hx0 val_fld_2864.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.val_fld_6436.hundred]) h_lt_hyp_1864 10).trans (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_eq_hyp_720 : w.artinGaloisDef_1328 ≤ T ^ 2 := h_lt_hyp_1864.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  obtain ⟨h_step_hyp_23234, h_le_hyp_8126, h_eq_hyp_4784, h_le_hyp_828, h_le_hyp_12334⟩ := core_arithmetic_le_lem_346 val_fld_5610 hS hhi (hj.trans hjn) h_le_hyp_15186 hY hq h_step_hyp_43328
  have h_step_hyp_26426 : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) h_le_hyp_8126
  obtain ⟨h_le_hyp_1568, h_step_hyp_60904, h_step_hyp_32856, h_step_hyp_59444, h_eq_hyp_6340, h_step_hyp_18684, h_eq_hyp_2764, h12⟩ := log_le_lem_1072 hC hT h_step_hyp_23234 hTS hhi h_le_hyp_12334 hS
  have h_eq_hyp_8586 : w.ConvexMeasureNs2052 ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨h_le_hyp_1568, h_step_hyp_60904, h_step_hyp_32856, h_step_hyp_59444.trans hΛ⟩, hreg.2.1, h_le_hyp_13716⟩
  obtain ⟨val_fld_3076, val_fld_2436, h_step_hyp_31042, h_step_hyp_61772, h_eq_hyp_4822, matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_le_lem_1426 hT h_step_hyp_26426
  set N : ℕ := (4 * j + 2) ^ 3 with h_step_hyp_57466
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with h_step_hyp_21066
  set n' : ℕ := 2 * B + 5 with h_step_hyp_59706
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have h_sqrt_le_hyp_118 : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ h_step_hyp_31042.trans (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_sqrt_le_hyp_16 : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ val_fld_3076.trans (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_step_hyp_21478 : w.ArtinGaloisNs718 ω Y ((T ^ 24) ^ c)⁻¹ := CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) h_eq_hyp_6340 c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) h_eq_zero_hyp_128) h_step_hyp_14172
  have h_le_hyp_6974 : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := h_le_hyp_8126
      _ ≤ T ^ C := le_self_pow₀ val_fld_5822 (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    core_arithmetic_le_lem_3448 (hj.trans hjn) (by positivity) (by positivity) h_le_hyp_6974 (by positivity) (h_step_hyp_14172.1 P hP).2
  have h_le_hyp_11368 : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with h_step_hyp_2560
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have h_le_hyp_420 : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with h_step_hyp_63242
  set q₁ : ℕ := q₀ * s ^ 40 with h_step_hyp_26406
  have h_lt_hyp_1290 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have h_lt_hyp_1586 : 0 < q₁ := Nat.mul_pos h_lt_hyp_1290 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨h_lt_hyp_1290.ne'⟩
  have : NeZero q₁ := ⟨h_lt_hyp_1586.ne'⟩
  have h_lt_hyp_100 : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [h_step_hyp_63242]; push_cast; rfl
  have h_eq_hyp_6562 : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [h_step_hyp_26406]; push_cast; rfl
  have h_log_le_hyp_284 : Real.log q₁ ≤ T ^ 12 := log_le_lem_280 hT h_step_hyp_43328 (by linarith) h_eq_hyp_4784 h_step_hyp_31042
  have h_le_hyp_14386 : (q₀ : ℝ) ≤ q₁ := by
    rw [h_eq_hyp_6562]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have h_le_hyp_11334 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [h_lt_hyp_100]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have h_step_hyp_14998 : w.ArtinGaloisNs1154 ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact h_step_hyp_59736 _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).mpr h_step_hyp_43328).trans (le_self_pow₀ val_fld_5822 (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have h_step_hyp_14218 : w.ArtinGaloisNs1154 ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨h_step_hyp_59736 _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast h_lt_hyp_1290) h_le_hyp_14386).trans h_log_le_hyp_284), fun P hP' => le_trans (by gcongr; norm_num) (h_le_hyp_11334 P hP')⟩
  have h_step_hyp_24032 : w.ArtinGaloisNs1154 ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨h_step_hyp_59736 _ (Real.log_natCast_nonneg q₁) h_log_le_hyp_284, fun P hP' => ((h_step_hyp_14218 ()).2 P hP').trans h_le_hyp_14386⟩
  have h_le_hyp_9472 : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [h_lt_hyp_100]; gcongr; exact le_max_left _ _
  have h_le_hyp_9214 : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := h_eq_hyp_6562.symm.le
  have h_le_hyp_12244 : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := h_eq_hyp_4784
      _ ≤ T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have h_le_hyp_1628 : 2 * B + 5 ≤ n' := h_step_hyp_59706.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.ConvexMeasureNs74 ω (T ^ 24) n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k val_fld_4140 hk schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170
    have h_log_le_hyp_540 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact polynomial_rings_mem_of_mvpoly_poly_lem_170.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have h_step_hyp_57742 := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ h_eq_hyp_8586 h_eq_hyp_720 h_step_hyp_21478
      hL2 h_eq_hyp_2764 h_step_hyp_18684 h_le_hyp_12244 val_fld_2436 h_le_hyp_1628 h_sqrt_le_hyp_118 h_sqrt_le_hyp_16 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 val_fld_1682 h_log_le_hyp_540 h_step_hyp_24032 (one_le_pow₀ val_fld_5822) h_log_le_hyp_284 hsq.ge
    have heq : convexMeasureDef_92 k lam = ConvexMeasureNs1482.wittSubspaceDef_534 (lam / k) lam :=
      funext fun μ => (ConvexMeasureNs1482.core_arithmetic_eq_lem_25782 val_fld_4140 (by omega) μ).symm
    rw [heq] at h_step_hyp_57742
    exact convex_measure_prop_of_prime_lem_54 h_step_hyp_57742 (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with h_step_hyp_22828
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h_le_hyp_10302 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have h_mem_hyp_2706 : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ val_fld_5822 (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have schemes_curves_mem_lem_272 : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast h_le_hyp_10302.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have h_step_hyp_32612 : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨h_le_hyp_1782, h_step_hyp_49376, h_le_hyp_768⟩ := core_arithmetic_le_lem_1296 (c := c) hT h_le_hyp_15048 hlH h_step_hyp_32612
  obtain ⟨h_step_hyp_32922, h_step_hyp_2816, h_step_hyp_19900⟩ := core_arithmetic_le_lem_5196 hC hT h_eq_hyp_6340 hlo hlh hX hY (by positivity) h_step_hyp_49376 h_le_hyp_768 (h_mem_hyp_2706 _ h_step_hyp_32612)
  have h_ne_zero_hyp_174 := one _ _ (by positivity) (schemes_curves_mem_lem_272 _ h_le_hyp_1782) h_le_hyp_1782 h_step_hyp_32922 h_step_hyp_2816 h_step_hyp_19900
  have hH := ConvexMeasureNs1482.core_arithmetic_le_lem_5592 h_le_hyp_15048 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have h_le_hyp_14004 : lo ≤ 2 * hi := by linarith
  have h_le_hyp_6820 : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ val_fld_5822
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20⟩ := core_arithmetic_le_lem_1296 (c := c) hT h_le_hyp_15048 h_le_hyp_14004 h_le_hyp_6820
  obtain ⟨h_step_hyp_45358, h_step_hyp_30532, h_step_hyp_17896⟩ := core_arithmetic_le_lem_5196 hC hT h_eq_hyp_6340 hlo hlh hX hY (by positivity) polynomial_rings_le_lem_644 h_lt_hyp_20 (h_mem_hyp_2706 _ h_le_hyp_6820)
  have h_le_hyp_1910 := one _ _ (by positivity) (schemes_curves_mem_lem_272 _ val_fld_4958) val_fld_4958 h_step_hyp_45358 h_step_hyp_30532 h_step_hyp_17896
  have hU := ConvexMeasureNs1482.core_arithmetic_le_lem_5592 h_le_hyp_15048 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨val_fld_5668, h_log_height_hyp_48, val_fld_4420, val_fld_1586, val_fld_2330⟩ := core_arithmetic_le_lem_3230 (c := c) hT h_le_hyp_15048 hlh
  set h_eq_hyp_4270 : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with h_step_hyp_2580
  have h_ne_zero_hyp_1572 : (h_eq_hyp_4270 : ℝ) ≠ 0 := by positivity
  have hLc := ConvexMeasureNs1482.core_arithmetic_le_lem_5330 h_le_hyp_15048 hlh val_fld_5668
  set h_step_hyp_60490 : ℝ := 2 * lo * (1 - 1 / (h_eq_hyp_4270 : ℝ)) with h_step_hyp_14468
  have h_step_hyp_16722 : (h_eq_hyp_4270 : ℝ) * h_step_hyp_60490 / h_eq_hyp_4270 = h_step_hyp_60490 := mul_div_cancel_left₀ _ h_ne_zero_hyp_1572
  have h_le_hyp_12380 : lo / (4 * (T ^ 24) ^ c) ≤ (h_eq_hyp_4270 : ℝ) * h_step_hyp_60490 / h_eq_hyp_4270 := by
    rw [h_step_hyp_16722]; exact (div_le_self h_le_hyp_15048.le (by linarith)).trans val_fld_1586
  obtain ⟨h_ne_hyp_148, h_eq_hyp_720, h_le_hyp_15130⟩ := core_arithmetic_le_lem_5196 hC hT h_eq_hyp_6340 hlo hlh hX hY (hLc.1.trans hLc.2.1) val_fld_4420 h_le_hyp_12380 val_fld_2330
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (schemes_curves_mem_lem_272 _ h_log_height_hyp_48) h_log_height_hyp_48 h_ne_hyp_148 h_eq_hyp_720 h_le_hyp_15130
  rw [h_step_hyp_16722] at hLr
  have witt_subspace_eq_zero_lem_174 : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht core_arithmetic_prop_lem_1342 i hi μ
    show (CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [CoreArithmeticNs3406.core_arithmetic_eq_zero_lem_116 (ConvexMeasureNs1482.core_arithmetic_le_lem_1098 ht core_arithmetic_prop_lem_1342 μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have log_height_le_lem_26 : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 (h_eq_hyp_4270 * h_step_hyp_60490)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨witt_subspace_eq_zero_lem_174 hH.1 (log_height_le_lem_26 (by positivity) (schemes_curves_mem_lem_272 _ h_le_hyp_1782)) i hi μ, witt_subspace_eq_zero_lem_174 hU.1 (log_height_le_lem_26 (by positivity) (schemes_curves_mem_lem_272 _ val_fld_4958)) i hi μ,
      witt_subspace_eq_zero_lem_174 hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, h_prime_spectrum_val_lt_hyp, hf1, hfe⟩ := witt_subspace_le_lem_1008 (N := N) hC hT hhi val_fld_3076 h_step_hyp_26426
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have h_lt_hyp_1444 : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ val_fld_5822
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_step_hyp_9594 := w.convex_measure_prop_lem_1140 h_eq_hyp_8586 hj hjn h_step_hyp_61772 h_le_hyp_15048 hlh hde h_lt_hyp_1444 h_eq_hyp_4822 (by positivity) matrix_linear_eq_zero_lem_1192
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz h_step_hyp_24032 h_step_hyp_14218 h_step_hyp_14998 h_le_hyp_9214 h_le_hyp_9472 h_le_hyp_11334 (by positivity) hfG
    (by positivity) hf1 h_ne_zero_hyp_174 h_le_hyp_1910 hLr
  exact convex_measure_prop_of_prime_lem_54 (convex_measure_prop_of_prime_lem_36 h_step_hyp_9594 (by linarith) h_eq_hyp_6340) h_prime_spectrum_val_lt_hyp hfe

end AnalyticZeroFree.Field.Quantitative
