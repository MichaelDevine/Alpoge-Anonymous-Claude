import Proofs.CoreArithmetic.Bounded2LawsCoreArithmeticNs104Part3

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.CoreArithmeticNs104.CoreArithmeticNs1444
open PlacedTensorLiouville

variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444)
include h

theorem core_arithmetic_le_lem_2252 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.prop_fld_278
theorem core_arithmetic_le_lem_3718 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.core_arithmetic_le_lem_2252
theorem core_arithmetic_le_lem_6550 : (0 : ℝ) < K.Q := one_pos.trans_le h.core_arithmetic_le_lem_3718
theorem core_arithmetic_le_lem_5030 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.inj_le_lem_42
theorem core_arithmetic_le_lem_4584 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.core_arithmetic_le_lem_6550 i
theorem convex_measure_le_lem_26 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.core_arithmetic_le_lem_3718
theorem core_arithmetic_le_lem_48 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.core_arithmetic_le_lem_3718 hij
theorem witt_subspace_le_of_submodule_lem_4 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.core_arithmetic_le_lem_2252 (h.core_arithmetic_le_lem_4584 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.core_arithmetic_le_lem_48 hij
theorem core_arithmetic_le_lem_4868 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.witt_subspace_le_of_submodule_lem_4 hij
theorem core_arithmetic_le_lem_702 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.convex_measure_le_lem_26 i
theorem core_arithmetic_eventually_lem_60 : 1 ≤ K.J := (h.convex_measure_le_lem_26 60).trans h.combinatorics_graph_le_lem_480
theorem core_arithmetic_le_lem_4924 : 0 < K.J := one_pos.trans_le h.core_arithmetic_eventually_lem_60
theorem convex_measure_eventually_lem_86 : 1 ≤ K.lam := (h.convex_measure_le_lem_26 60).trans h.convex_measure_le_lem_2478
theorem tendsto_eventually_lem_46 : 0 < K.lam := one_pos.trans_le h.convex_measure_eventually_lem_86
theorem core_arithmetic_le_lem_16 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.core_arithmetic_le_lem_4584 j) (h.core_arithmetic_le_lem_4584 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.witt_subspace_le_of_submodule_lem_4 hij) hx
theorem core_arithmetic_eq_lem_16542 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.core_arithmetic_le_lem_4584 a).ne'
  have h₂ := (h.core_arithmetic_le_lem_4584 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem core_arithmetic_eq_lem_19790 (i : ℕ) : K.coreArithmeticDef_1504 i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem core_arithmetic_lt_lem_878 : K.coreArithmeticDef_1504 0 = K.lam := by rw [core_arithmetic_eq_lem_19790, pow_zero, div_one]
theorem convex_measure_lt_lem_126 (i : ℕ) : 0 < K.coreArithmeticDef_1504 i := div_pos h.tendsto_eventually_lem_46 (h.core_arithmetic_le_lem_4584 i)
theorem convex_measure_le_lem_3740 {i j : ℕ} (hij : i ≤ j) : K.coreArithmeticDef_1504 j ≤ K.coreArithmeticDef_1504 i :=
  div_le_div_of_nonneg_left h.tendsto_eventually_lem_46.le (h.core_arithmetic_le_lem_4584 i) (h.core_arithmetic_le_lem_48 hij)
theorem core_arithmetic_le_lem_574 {i j : ℕ} (hij : i < j) : 100 * K.coreArithmeticDef_1504 j ≤ K.coreArithmeticDef_1504 i := h.core_arithmetic_le_lem_16 h.tendsto_eventually_lem_46.le hij
theorem core_arithmetic_eq_lem_15244 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.coreArithmeticDef_1504 j = K.coreArithmeticDef_1504 i :=
  h.core_arithmetic_eq_lem_16542 _ e
theorem core_arithmetic_eq_lem_21514 (i : ℕ) : K.Q * K.coreArithmeticDef_1504 (i + 1) = K.coreArithmeticDef_1504 i := by
  simpa using h.core_arithmetic_eq_lem_15244 (a := 1) (i := i) rfl
omit h in
theorem core_arithmetic_le_lem_2972 (i j : ℕ) : K.coreArithmeticDef_1504 i * K.coreArithmeticDef_1504 j = K.coreArithmeticDef_1504 (i + j) * K.lam := by
  simp only [core_arithmetic_eq_lem_19790, pow_add]
  ring
theorem core_arithmetic_le_lem_5704 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.coreArithmeticDef_1504 i :=
  le_trans ((one_le_div (h.core_arithmetic_le_lem_4584 60)).2 h.convex_measure_le_lem_2478) (h.convex_measure_le_lem_3740 hi)
theorem core_arithmetic_lt_lem_774 : 0 < K.L := div_pos h.core_arithmetic_le_lem_4924 (h.core_arithmetic_le_lem_4584 13)
theorem core_arithmetic_eq_lem_2562 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.core_arithmetic_le_lem_4584 13).ne'
omit h in
theorem core_arithmetic_le_lem_6186 (i : ℕ) : K.L * K.coreArithmeticDef_1504 i = K.coreArithmeticDef_1504 (i + 13) * K.J := by
  simp only [core_arithmetic_eq_lem_19790, CoreArithmeticNs104.L, pow_add]
  ring
theorem core_arithmetic_le_lem_2354 : K.S.mvpoly_poly_eq_lem_4 ≤ 1 := h.tr.1.trans ((div_le_one (h.core_arithmetic_le_lem_4584 60)).2 (h.convex_measure_le_lem_26 60))
theorem core_arithmetic_le_lem_1700 : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.core_arithmetic_le_lem_4584 60)).2 (h.convex_measure_le_lem_26 60))
theorem core_arithmetic_le_lem_4090 : 0 < K.D₀ := h.core_arithmetic_le_lem_4924.trans_le h.low.2.2.1
theorem core_arithmetic_le_lem_1576 : K.S.coreArithmeticDef_1400 ≤ K.μ := (le_mul_of_one_le_left h.coreArithmeticDef_1400.1 (h.convex_measure_le_lem_26 20)).trans
    h.coreArithmeticDef_1400.2.1
theorem core_arithmetic_le_lem_5734 : 0 ≤ K.μ := h.coreArithmeticDef_1400.1.trans h.core_arithmetic_le_lem_1576
theorem core_arithmetic_le_lem_820 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.core_arithmetic_le_lem_4090.le (h.convex_measure_eventually_lem_86.trans h.low.2.2.2))
      (h.core_arithmetic_le_lem_4584 20).le).trans
    h.coreArithmeticDef_1400.2.2
theorem core_arithmetic_le_lem_3890 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.core_arithmetic_le_lem_4584 20).le).trans h.core_arithmetic_le_lem_820).trans
    (mul_le_of_le_one_left h.core_arithmetic_le_lem_5734 h.core_arithmetic_le_lem_1700)
theorem card_le_lem_364 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.convex_measure_le_lem_26 20) h.core_arithmetic_eventually_lem_60).trans
    h.core_arithmetic_le_lem_3890
theorem card_le_lem_334 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.exp_eventually_lem_18
theorem convex_measure_le_lem_3906 : 1 ≤ K.ρ := by exact_mod_cast h.convex_measure_eventually_lem_86.trans h.low.2.2.2
omit h in
theorem core_arithmetic_le_lem_6066 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.prop_fld_2326
theorem core_arithmetic_le_lem_5902 : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.tendsto_eventually_lem_46
  obtain ⟨h₁, h₂⟩ := h.ackermannBound
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem combinatorics_graph_le_lem_2554 : 0 < K.sig := lt_of_lt_of_le (by linarith [h.tendsto_eventually_lem_46]) h.core_arithmetic_le_lem_5902.1
theorem core_arithmetic_le_lem_758 : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.core_arithmetic_le_lem_5030 h.ackermannBound.2 K.S.prop_fld_2326 h.core_arithmetic_le_lem_6550.le
    _ = _ := by ring
theorem core_arithmetic_le_lem_2290 : K.coreArithmeticDef_1504 4 ≤ (⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) ∧ (⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) ≤ 2 * K.coreArithmeticDef_1504 4 ∧ 0 < ⌈K.coreArithmeticDef_1504 4⌉₊ ∧
    ⌈K.coreArithmeticDef_1504 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.convex_measure_lt_lem_126 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.convex_measure_lt_lem_126 4).le, h.core_arithmetic_le_lem_5704 (i := 4) (by norm_num)]
  · exact ((h.convex_measure_le_lem_3740 (Nat.zero_le 4)).trans_eq core_arithmetic_lt_lem_878).trans h.low.2.2.2

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.CoreArithmeticNs104.CoreArithmeticNs1444
