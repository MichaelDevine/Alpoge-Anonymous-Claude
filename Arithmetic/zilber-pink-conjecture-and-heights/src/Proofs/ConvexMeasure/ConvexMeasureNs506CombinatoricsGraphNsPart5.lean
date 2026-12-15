module

public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

structure CombinatoricsGraphNs (s : Sc) (n C₀ p : ℕ) : Prop where
  combinatorics_graph_le_lem_480 : 10 ≤ s.J
  prop_fld_270 : 2 ≤ s.t
  inj_le_lem_42 : (n : ℝ) + 1 ≤ s.t
  convex_measure_le_lem_2478 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  artin_galois_le_lem_42 : 16 * s.lam ^ 2 * ackermannBound s ≤ 1
  log_le_fld_42 : ∀ k ≤ 2 * n + 51, Real.log (s.matrix_linear_le_lem_4 n C₀ k) ≤ s.J
  log_le_fld_20 : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.matrix_linear_le_lem_4 n C₀ k : ℝ) * s.J ^ 5 ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1)
  submodule_le_lem_94 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1)
  prop_fld_670 : 1 ≤ p

theorem convex_measure_eventually_lem_58 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, s.lam ^ c * ackermannBound s ≤ s.convexMeasureDef_126 c :=
  (convex_measure_le_lem_1010 c).and (convex_measure_eventually_lem_42 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem convex_measure_le_lem_3576 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, CombinatoricsGraphNs s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [convex_measure_eventually_lem_42 10, convex_measure_eventually_lem_62 4, convex_measure_eventually_lem_10 4, convex_measure_eventually_lem_10 (n + 1), convex_measure_eventually_lem_10 (n * (C₀ + 1)),
    convex_measure_le_lem_3816 (1 + (2 * n + 51) * M) 1, convex_measure_eventually_lem_58 2, convex_measure_le_lem_2348 n (by omega : 1 ≤ C₀)]
    with s matrix_eq_zero_lem_168 hA h4 ht ht' hl hk ⟨hD1, val_fld_5152, val_fld_3162⟩ p
  obtain ⟨-, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := hA
  set B : ℝ := (s.ArtinGaloisStruct12 n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) val_fld_3162
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have log_height_finrank_log_le_lem_8 : ∀ k, (s.matrix_linear_le_lem_4 n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.matrix_linear_le_lem_4, B]
  have core_arithmetic_eq_lem_1284 : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)) core_arithmetic_prop_lem_1342
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.convexMeasureDef_126 at hk; nlinarith
  · have hD0 : 0 ≤ s.CoreArithmeticNs2686 n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_le_hyp_4776
    rw [pow_one] at hl
    calc Real.log (s.matrix_linear_le_lem_4 n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [log_height_finrank_log_le_lem_8]; positivity)
            (by rw [log_height_finrank_log_le_lem_8]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.CoreArithmeticNs2686 n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have combinatorics_graph_ne_zero_lem_98 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left combinatorics_graph_ne_zero_lem_98 (Nat.cast_nonneg n)]
  · rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (log_height_finrank_log_le_lem_8 _).symm

namespace CombinatoricsGraphNs
variable {s : Sc} {n C₀ p : ℕ} (h : CombinatoricsGraphNs s n C₀ p)
include h
theorem convex_measure_le_lem_854 : 2 ≤ s.J := by linarith [h.combinatorics_graph_le_lem_480]
theorem tendsto_eventually_lem_46 : 0 < s.lam := by linarith [h.prop_fld_270, h.convex_measure_le_lem_2478]
theorem convex_measure_le_lem_82 : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ h.tendsto_eventually_lem_46.le
theorem log_le_lem_1144 : 0 ≤ s.IsConvexMeasureLePred ∧ s.IsConvexMeasureLePred ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.prop_fld_270
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem convex_measure_le_lem_3926 : s.lam ≤ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam ∧ (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.log_le_lem_1144
  have hl := h.tendsto_eventually_lem_46
  rw [convexMeasureDef_912, polynomial_rings_prop_lem_12, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem core_arithmetic_le_lem_3084 : absDef_16 s.IsConvexMeasureLePred ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.log_le_lem_1144
  have hq : 0 < 1 - s.IsConvexMeasureLePred / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem convex_measure_le_lem_3906 (r : ℕ) : 1 ≤ s.rho r ∧ (s.rho r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.prop_fld_270])
  have h2 : (s.rho r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem convex_measure_le_lem_1106 {ϱ : ℝ} (h_lt_hyp_82 : ϱ ≤ 2 * s.lam) : 4 * ϱ * ackermannBound s ≤ 1 := by
  have hk := sqrt_le_lem_72 s
  nlinarith [h.artin_galois_le_lem_42, mul_nonneg (sub_nonneg.2 h_lt_hyp_82) hk,
    mul_nonneg (mul_nonneg h.tendsto_eventually_lem_46.le hk) (by linarith [h.prop_fld_270, h.convex_measure_le_lem_2478] : 0 ≤ 2 * s.lam - 1)]
theorem log_card_zmod_le_lem_14 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_le_fld_20.trans h.sq_le
theorem log_card_zmod_le_lem_6 {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.matrix_linear_le_lem_4 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_le_fld_42 k hk
theorem combinatorics_graph_le_lem_12 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.convex_measure_le_lem_854; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem tendstoCardNcardDef (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.combinatorics_graph_le_lem_480])
  have core_arithmetic_le_lem_4728 : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.combinatorics_graph_le_lem_480
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem convex_measure_le_lem_4378 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.prop_fld_670) n.le_succ
theorem convex_measure_le_lem_326 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.combinatorics_graph_le_lem_480])
  nlinarith [h.submodule_le_lem_94 k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem convex_measure_le_lem_3118 (k : ℕ) : (p : ℝ) ^ n / s.matrix_linear_le_lem_4 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.convex_measure_le_lem_854; positivity
  refine h.combinatorics_graph_le_lem_12 (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.submodule_le_lem_94 k, mul_le_mul_of_nonneg_right h.convex_measure_le_lem_4378 this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end CombinatoricsGraphNs

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
