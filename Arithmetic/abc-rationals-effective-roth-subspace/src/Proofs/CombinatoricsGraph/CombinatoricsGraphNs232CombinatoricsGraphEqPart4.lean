import Proofs.CoreArithmetic.CoreArithmeticNs3278CombinatoricsGraphNs232Part2
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

theorem combinatorics_graph_eq_lem_6386 : IsPrimeExistsPred92 := by
  intro A d n W j z hz hz'
  have hB := W.val_fld_6034
  have h_le_hyp_11598 : (20 : ℝ) ≤ W.t := by
    have := hB.prop_fld_2310.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have h_le_hyp_604 := mul_le_mul_of_nonneg_right hB.prop_fld_2310.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have h_lt_hyp_1466 : (0 : ℝ) ≤ W.J := by linarith [hB.prop_fld_718]
  have h_step_hyp_21172 : 0 ≤ z := by nlinarith
  exact W.val_fld_4452.convex_measure_exists_lem_72 W.hA j hC hz' (MatrixLinearNs370.exp_abs_le_lem_14 h_lt_hyp_1466 h_step_hyp_21172 0)

theorem combinatorics_graph_le_lem_626 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem combinatorics_graph_le_of_card_lem_18 {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < IsConvexMeasureLePred t ∧ IsConvexMeasureLePred t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 (IsConvexMeasureLePred t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ ackermannBound t Λ ∧ ackermannBound t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_lt_hyp_1032, h_le_hyp_6070⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ∧ MatrixLinearNs370.lo (IsConvexMeasureLePred t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold MatrixLinearNs370.polynomial_rings_prop_lem_12 at h1
    unfold MatrixLinearNs370.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h_deriv_hyp_20 : 0 ≤ MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t) ∧ MatrixLinearNs370.absDef_16 (IsConvexMeasureLePred t) ≤ 1 := by
    unfold MatrixLinearNs370.absDef_16
    have hpos : 0 < 1 - IsConvexMeasureLePred t / 4 := by linarith
    have hr1 : 1 ≤ (1 + IsConvexMeasureLePred t / 2) / (1 - IsConvexMeasureLePred t / 4) := by
      rw [one_le_div hpos]; linarith
    have norm_le_lem_480 : (1 + IsConvexMeasureLePred t / 2) / (1 - IsConvexMeasureLePred t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + IsConvexMeasureLePred t / 2) / (1 - IsConvexMeasureLePred t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_deriv_hyp_20.1, ?_⟩
  calc ackermannBound t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_deriv_hyp_20.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem combinatorics_graph_le_lem_1918 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (matrix_eq_zero_lem_168 : 20 ≤ J) (h_step_hyp_21172 : 0 ≤ z)
    (hz : z ≤ 2 * J) (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (h_lt_hyp_808 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h_eq_hyp_32 : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h_eq_hyp_32
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ h_le_hyp_5262 (by positivity)
  have matrix_linear_eq_lem_9940 := mul_le_mul e2 hz h_step_hyp_21172 (by positivity)
  have matrix_linear_eq_lem_662 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left h_lt_hyp_808 (by positivity)
  have matrix_linear_eq_lem_8308 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have core_arithmetic_eq_lem_18972 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308) (by positivity)
  have core_arithmetic_le_lem_4728 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have core_arithmetic_le_lem_2850 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_626 ht hpb (2 * b + 3) (by omega)) h_lt_hyp_1466
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_626 ht hpb (b + 2) (by omega)) h_lt_hyp_1466
  have linear_recurrence_eq_lem_320 := combinatorics_graph_le_lem_626 ht hpb (2 * b + 14) (by omega)
  have h_le_hyp_4674 : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem card_le_of_log_prime_lem_6 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (CoreArithmeticNs3990.log_le_of_prime_lem_18 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem combinatorics_graph_le_lem_2662 {c J : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem exp_le_of_log_lem_28 {J t z : ℝ} {n p : ℕ} (matrix_eq_zero_lem_168 : 20 ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_exp_hyp_176 : Real.exp (Real.log J) = J := Real.exp_log h_lt_hyp_1466
  have h_mem_hyp_3346 : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h_le_hyp_10318 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h_le_hyp_10318 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, h_exp_hyp_176]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) diff_on_diff_exists_lem_8 (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem combinatorics_graph_le_lem_798 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_le_hyp_14844 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have linear_recurrence_eq_lem_844 := combinatorics_graph_le_lem_626 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have matrix_eq_zero_lem_168 : 1 ≤ J := by linarith
  have h_le_hyp_4674 : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have h_step_hyp_57098 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [h_le_hyp_14844]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem combinatorics_graph_eq_lem_3208 : IsCoreArithmeticEqPred1388 := by
  intro coreArithmeticDef_2040 A d n W j z hz hz'
  obtain ⟨y, schemes_curves_prop_lem_1272, err, ⟨fin, convexMeasureDef_462⟩, sl⟩ := coreArithmeticDef_2040 W j z hz hz'
  have hB := W.val_fld_6034
  simp only [CombinatoricsGraphNs232.coreArithmeticDef_2040, CombinatoricsGraphNs232.coreArithmeticDef_1596, CombinatoricsGraphNs232.coreArithmeticDef_974, CombinatoricsGraphNs232.coreArithmeticDef_2088]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_hyp_9176 : (20 : ℝ) ≤ W.t := by linarith [hB.prop_fld_2310.2.1]
  have h_lt_hyp_1466 : 0 < W.J := by linarith [hB.prop_fld_718]
  have h_step_hyp_21172 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ ackermannBound W.t W.Λ ∧ ackermannBound W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    combinatorics_graph_le_of_card_lem_18 (by linarith) (log_le_lem_1144 W.val_fld_4452.abs_le_lem_2164) W.val_fld_4452.mem W.val_fld_4452.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.prop_fld_2310.2.1]
  have hH := combinatorics_graph_le_lem_1918 h_le_hyp_9176 hB.prop_fld_910 hB.prop_fld_718 h_step_hyp_21172 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.prop_fld_2310.2.2
    hB.prop_fld_2342 hB.prop_fld_2026
  have hD := d.convex_measure_eq_zero_lem_348 fin
  have hsum : ∑ P ∈ ExplicitBounds.primeDef_146 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (ExplicitBounds.primeDef_146 W.J)]
  have hM2 := combinatorics_graph_le_lem_2662 h_lt_hyp_1466 (card_le_of_log_prime_lem_6 (ExplicitBounds.primeDef_146 W.J) err sl.convex_measure_le_lem_1566 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((ExplicitBounds.primeDef_146 W.J).filter fun P : Nat.Primes => P.1 ∈ schemes_curves_prop_lem_1272).card : ℝ) ≤ schemes_curves_prop_lem_1272.card := by
    have hsub : ((ExplicitBounds.primeDef_146 W.J).filter fun P : Nat.Primes => P.1 ∈ schemes_curves_prop_lem_1272).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        schemes_curves_prop_lem_1272 := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (ExplicitBounds.primeDef_146 W.J).filter fun P => P.1 ∈ schemes_curves_prop_lem_1272 ∨ W.J⁻¹ ^ 2 < err P, fin, convexMeasureDef_462, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have witt_subspace_eq_lem_336 : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have core_arithmetic_exists_lem_182 : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182] at h0
    exact h0
  · have hsub : ((ExplicitBounds.primeDef_146 W.J).filter fun P => P.1 ∈ schemes_curves_prop_lem_1272 ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((ExplicitBounds.primeDef_146 W.J).filter fun P : Nat.Primes => P.1 ∈ schemes_curves_prop_lem_1272) ∪ ((ExplicitBounds.primeDef_146 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((ExplicitBounds.primeDef_146 W.J).filter fun P => P.1 ∈ schemes_curves_prop_lem_1272 ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((ExplicitBounds.primeDef_146 W.J).filter fun P : Nat.Primes => P.1 ∈ schemes_curves_prop_lem_1272).card : ℝ) +
          (((ExplicitBounds.primeDef_146 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.val_fld_382]
  · intro P hP h_le_hyp_15198
    have hnot : ¬ (P.1 ∈ schemes_curves_prop_lem_1272 ∨ W.J⁻¹ ^ 2 < err P) := fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have h_mem_hyp_3946 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 h_mem_hyp_3946.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 h_mem_hyp_3946.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, h_step_hyp_57612, h_eq_hyp_6414⟩ := exp_zmod_exists_lem z ((P : ℕ) ^ n)
    have h_eq_hyp_4374 := (h_eq_hyp_6414 h_step_hyp_21172).trans (exp_le_of_log_lem_28 hB.prop_fld_718 hB.log_le_lem_222 hB.prop_fld_2310.2.1 hz h2)
    refine ⟨E, by unfold ExplicitBounds.ConvexMeasureNs634; exact ⟨h_step_hyp_57612, h_eq_hyp_4374⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E h_step_hyp_57612 h_eq_hyp_4374).trans
      (combinatorics_graph_le_lem_798 h_le_hyp_9176 hB.prop_fld_910 hB.prop_fld_2026 (sl.convex_measure_le_lem_1566 P) hnot.2)

end Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
