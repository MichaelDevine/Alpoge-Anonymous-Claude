import Proofs.CoreArithmetic.CoreArithmeticNs3364CombinatoricsGraphNs514

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CombinatoricsGraphNs514 d n)

theorem core_arithmetic_eq_lem_1796 (i : ℕ) : K.mvpolyPolyFinrankDef i = K.coreArithmeticDef_152 / (K.Q : ℝ) ^ i := rfl

theorem core_arithmetic_eq_lem_9314 : K.mvpolyPolyFinrankDef 0 = K.coreArithmeticDef_152 := by
  rw [core_arithmetic_eq_lem_1796, pow_zero, div_one]

theorem core_arithmetic_eq_lem_14398 (i j : ℕ) :
    K.mvpolyPolyFinrankDef i * K.mvpolyPolyFinrankDef j = K.mvpolyPolyFinrankDef (i + j) * K.coreArithmeticDef_152 := by
  simp only [core_arithmetic_eq_lem_1796, pow_add]
  ring

theorem core_arithmetic_eq_lem_19818 (i : ℕ) :
    K.coreArithmeticDef_2540 * K.mvpolyPolyFinrankDef i = K.mvpolyPolyFinrankDef (i + 13) * K.J := by
  simp only [core_arithmetic_eq_lem_1796, coreArithmeticDef_2540, pow_add]
  ring

end CombinatoricsGraphNs514

namespace CombinatoricsGraphNs514.CombinatoricsGraphNs1010
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n} (h : K.CombinatoricsGraphNs1010)
include h

theorem core_arithmetic_le_lem_5358 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.prop_fld_278
theorem core_arithmetic_le_lem_3718 : (1 : ℝ) ≤ K.Q := by linarith [h.core_arithmetic_le_lem_5358]
theorem core_arithmetic_le_lem_6550 : (0 : ℝ) < K.Q := by linarith [h.core_arithmetic_le_lem_5358]
theorem core_arithmetic_le_lem_3926 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.inj_le_lem_42
theorem core_arithmetic_le_lem_914 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.core_arithmetic_le_lem_6550 i
theorem core_arithmetic_le_lem_3050 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.core_arithmetic_le_lem_3718
theorem core_arithmetic_le_lem_2596 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.core_arithmetic_le_lem_3718 hij
theorem core_arithmetic_le_lem_3370 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.core_arithmetic_le_lem_5358 (h.core_arithmetic_le_lem_914 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.core_arithmetic_le_lem_2596 hij
theorem core_arithmetic_le_lem_5590 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.core_arithmetic_le_lem_3370 hij
theorem core_arithmetic_le_lem_418 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.core_arithmetic_le_lem_3050 i
theorem core_arithmetic_eventually_lem_60 : 1 ≤ K.J := (h.core_arithmetic_le_lem_3050 60).trans h.combinatorics_graph_le_lem_480
theorem core_arithmetic_le_lem_4924 : 0 < K.J := one_pos.trans_le h.core_arithmetic_eventually_lem_60
theorem core_arithmetic_le_lem_2964 : 1 ≤ K.coreArithmeticDef_152 := (h.core_arithmetic_le_lem_3050 60).trans h.prop_fld_492
theorem core_arithmetic_le_lem_2562 : 0 < K.coreArithmeticDef_152 := one_pos.trans_le h.core_arithmetic_le_lem_2964
theorem core_arithmetic_le_lem_2876 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.core_arithmetic_le_lem_914 j) (h.core_arithmetic_le_lem_914 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_3370 hij) hx |>.trans_eq' (by ring)
theorem core_arithmetic_eq_lem_23080 (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.core_arithmetic_le_lem_914 a).ne'
  have := (h.core_arithmetic_le_lem_914 i).ne'
  rw [e, pow_add]
  field_simp
theorem core_arithmetic_le_lem_6698 (i : ℕ) : 0 < K.mvpolyPolyFinrankDef i := div_pos h.core_arithmetic_le_lem_2562 (h.core_arithmetic_le_lem_914 i)
theorem core_arithmetic_le_lem_1632 {i j : ℕ} (hij : i ≤ j) : K.mvpolyPolyFinrankDef j ≤ K.mvpolyPolyFinrankDef i :=
  div_le_div_of_nonneg_left h.core_arithmetic_le_lem_2562.le (h.core_arithmetic_le_lem_914 i) (h.core_arithmetic_le_lem_2596 hij)
theorem core_arithmetic_le_lem_548 {i j : ℕ} (hij : i < j) :
    100 * K.mvpolyPolyFinrankDef j ≤ K.mvpolyPolyFinrankDef i :=
  h.core_arithmetic_le_lem_2876 h.core_arithmetic_le_lem_2562.le hij
theorem core_arithmetic_eq_lem_7064 {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.mvpolyPolyFinrankDef j = K.mvpolyPolyFinrankDef i :=
  h.core_arithmetic_eq_lem_23080 _ e
theorem core_arithmetic_eq_lem_18716 (i : ℕ) : K.Q * K.mvpolyPolyFinrankDef (i + 1) = K.mvpolyPolyFinrankDef i := by
  simpa using h.core_arithmetic_eq_lem_7064 (a := 1) (i := i) rfl
theorem core_arithmetic_le_lem_5662 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.mvpolyPolyFinrankDef i :=
  ((one_le_div (h.core_arithmetic_le_lem_914 60)).2 h.prop_fld_492).trans (h.core_arithmetic_le_lem_1632 hi)
theorem core_arithmetic_lt_lem_26 : 0 < K.coreArithmeticDef_2540 := div_pos h.core_arithmetic_le_lem_4924 (h.core_arithmetic_le_lem_914 13)
theorem core_arithmetic_le_lem_3482 : (K.Q : ℝ) ^ 13 * K.coreArithmeticDef_2540 = K.J :=
  mul_div_cancel₀ _ (h.core_arithmetic_le_lem_914 13).ne'
theorem core_arithmetic_le_lem_5166 : K.level.coreArithmeticDef_2036 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.core_arithmetic_le_lem_914 60)).2 (h.core_arithmetic_le_lem_3050 60))
theorem core_arithmetic_le_lem_1700 : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.core_arithmetic_le_lem_914 60)).2 (h.core_arithmetic_le_lem_3050 60))
theorem core_arithmetic_le_lem_4090 : 0 < K.D₀ := h.core_arithmetic_le_lem_4924.trans_le h.low.2.2.1
theorem core_arithmetic_le_lem_5734 : 0 ≤ K.μ := h.coreArithmeticDef_1400.1.trans h.coreArithmeticDef_1400.2.1
theorem core_arithmetic_le_lem_1928 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.core_arithmetic_le_lem_914 20).le).trans h.coreArithmeticDef_1400.2.2).trans
    (mul_le_of_le_one_left h.core_arithmetic_le_lem_5734 h.core_arithmetic_le_lem_1700)
theorem card_le_lem_364 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_3050 20) h.core_arithmetic_eventually_lem_60).trans h.core_arithmetic_le_lem_1928
theorem card_le_lem_716 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.IsDisjointAbsPrimeEventuallyPred.card :=
  hx.trans_lt h.exp_eventually_lem_18
theorem convex_measure_le_lem_3906 : 1 ≤ K.ρ := by exact_mod_cast h.core_arithmetic_le_lem_2964.trans h.low.2.2.2
theorem core_arithmetic_le_lem_5996 : K.coreArithmeticDef_1074 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.prop_fld_2326.trans h.artinGaloisDef_72.2.1)
theorem core_arithmetic_le_lem_5518 :
    57 / 100 * K.coreArithmeticDef_152 ≤ K.coreArithmeticDef_1074 ∧ K.coreArithmeticDef_1074 ≤ 64 / 100 * K.coreArithmeticDef_152 := by
  have := h.core_arithmetic_le_lem_2562
  obtain ⟨h₁, h₂, h₃⟩ := h.artinGaloisDef_72
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem core_arithmetic_le_lem_4260 : 0 < K.coreArithmeticDef_1074 :=
  lt_of_lt_of_le (by linarith [h.core_arithmetic_le_lem_2562]) h.core_arithmetic_le_lem_5518.1
theorem core_arithmetic_le_lem_2000 : n * K.level.κ ≤ 2 / 5 * K.Q * K.coreArithmeticDef_152 ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.coreArithmeticDef_152 ^ 2) :=
        mul_le_mul h.core_arithmetic_le_lem_3926 (h.artinGaloisDef_72.2.1.trans h.artinGaloisDef_72.2.2) K.level.prop_fld_2326 h.core_arithmetic_le_lem_6550.le
    _ = _ := by ring
theorem core_arithmetic_le_lem_824 :
    K.mvpolyPolyFinrankDef 4 ≤ (⌈K.mvpolyPolyFinrankDef 4⌉₊ : ℝ) ∧ (⌈K.mvpolyPolyFinrankDef 4⌉₊ : ℝ) ≤ 2 * K.mvpolyPolyFinrankDef 4 ∧
      0 < ⌈K.mvpolyPolyFinrankDef 4⌉₊ ∧ ⌈K.mvpolyPolyFinrankDef 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.core_arithmetic_le_lem_6698 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.core_arithmetic_le_lem_6698 4).le, h.core_arithmetic_le_lem_5662 (i := 4) (by norm_num)]
  · exact ((h.core_arithmetic_le_lem_1632 (Nat.zero_le 4)).trans_eq K.core_arithmetic_eq_lem_9314).trans h.low.2.2.2

end CombinatoricsGraphNs514.CombinatoricsGraphNs1010

end ExplicitBounds.CoreArithmeticNs3364
