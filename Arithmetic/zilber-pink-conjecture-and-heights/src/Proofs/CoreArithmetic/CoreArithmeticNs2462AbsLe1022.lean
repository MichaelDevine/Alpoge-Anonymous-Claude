module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462AbsLe1624

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2462

open scoped BigOperators

variable {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace CoreArithmeticNs3624

theorem abs_le_lem_1022 : absDef_496 al absDef_232 = (1 - max (artinGaloisDef_1432 al absDef_232) 0) / 2 := by
  unfold absDef_496 artinGaloisDef_1432
  rcases le_total (2 * al - 1 - 2 * absDef_232) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + absDef_232 := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + absDef_232 ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem abs_le_lem_2126 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : 0 ≤ T e al absDef_232 ω i := by
  cases i with
  | zero =>
    have h1 := h.core_arithmetic_eq_lem_17296
    have h2 := h.val_fld_5790
    have h3 := h.prop_fld_2124 0
    have h4 := h.tot_deg_le_lem_36
    simp only [T, absDef_496, mvpolyPolyDef_720]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem polynomial_rings_le_lem_1844 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : T e al absDef_232 ω i ≤ (1 - max (artinGaloisDef_1432 al absDef_232) 0) / 2 := by
  rw [← abs_le_lem_1022]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((abs_le_lem_2126 h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem core_arithmetic_le_lem_376 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    T e al absDef_232 ω (i + 1) = max 0 (min (T e al absDef_232 ω i) (T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := polynomial_rings_le_lem_1844 h i
  have hs := h.prop_fld_1300 i
  have key : min (T e al absDef_232 ω i) (T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - mvpolyPolyDef_720 e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold mvpolyPolyDef_720 at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem core_arithmetic_le_lem_1832 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : T e al absDef_232 ω (i + 1) ≤ T e al absDef_232 ω i := by
  rw [core_arithmetic_le_lem_376 h]
  exact max_le (abs_le_lem_2126 h i) (min_le_left _ _)

theorem core_arithmetic_le_lem_1570 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    0 ≤ ackermannBound e al absDef_232 ω i ∧ ackermannBound e al absDef_232 ω i ≤ T e al absDef_232 ω i := by
  have h0 := abs_le_lem_2126 h i
  unfold ackermannBound
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.val_fld_5790.le, min_le_left _ _⟩

theorem core_arithmetic_eq_zero_lem_994 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) {i : ℕ} (hi : T e al absDef_232 ω i = 0) : ackermannBound e al absDef_232 ω i = 0 := by
  have := core_arithmetic_le_lem_1570 h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem core_arithmetic_le_lem_4908 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    q e al absDef_232 ω n i = ackermannBound e al absDef_232 ω i + T e al absDef_232 ω (i + 1) + q e al absDef_232 ω n (i + 1) := by
  unfold q
  by_cases core_arithmetic_prop_lem_2620 : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, core_arithmetic_prop_lem_2620⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al absDef_232 ω (i + 1) = 0 := (core_arithmetic_eq_zero_lem_694 h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, core_arithmetic_eq_zero_lem_994 h hT]
    ring

theorem core_arithmetic_le_lem_6676 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : 0 ≤ q e al absDef_232 ω n i := by
  unfold q
  exact add_nonneg (core_arithmetic_le_lem_1570 h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (abs_le_lem_2126 h l) (core_arithmetic_le_lem_1570 h l).1)

theorem core_arithmetic_eq_zero_lem_556 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) {j : ℕ} (hj : T e al absDef_232 ω j = 0) : q e al absDef_232 ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al absDef_232 ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (core_arithmetic_le_lem_1832 h) hl).trans hj.le) (abs_le_lem_2126 h l)
  unfold q
  rw [core_arithmetic_eq_zero_lem_994 h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, core_arithmetic_eq_zero_lem_994 h (hz l hl.1.le), add_zero], add_zero]

theorem integral_eq_lem_234 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i = q e al absDef_232 ω n (i + 1) + T e al absDef_232 ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al absDef_232 ω i - T e al absDef_232 ω (i + 1)) / 2 := by
  unfold integrable_integral_eq_of_tendsto_lem a' c' p tau_2
  rw [core_arithmetic_le_lem_4908 h i]
  ring

theorem core_arithmetic_le_lem_6242 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : c' e al absDef_232 ω n i ≤ a' e al absDef_232 ω n (i + 1) := by
  have hT := polynomial_rings_le_lem_1844 h i
  have hT' := polynomial_rings_le_lem_1844 h (i + 1)
  have hs := h.prop_fld_1300 i
  unfold a' c' p tau_2
  rw [core_arithmetic_le_lem_4908 h i]
  linarith

theorem core_arithmetic_eq_lem_15614 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : IsConvexMeasureEqPred134 e al absDef_232 ω n i = integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := by
  have := core_arithmetic_le_lem_6242 h i
  have hle : c' e al absDef_232 ω n i ≤ integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := by
    unfold integrable_integral_eq_of_tendsto_lem
    linarith
  unfold IsConvexMeasureEqPred134
  exact max_eq_right hle

theorem core_arithmetic_le_lem_5958 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : absDef_274 e al absDef_232 ω n (i + 1) = integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := by
  have := core_arithmetic_le_lem_6242 h i
  have hle : integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i ≤ a' e al absDef_232 ω n (i + 1) := by
    unfold integrable_integral_eq_of_tendsto_lem
    linarith
  simp only [absDef_274]
  exact min_eq_right hle

theorem core_arithmetic_eq_lem_15042 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    max (integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i - mvpolyPolyDef_720 e) 0 = coreArithmeticDef_2510 e al absDef_232 ω n i := by
  have hsucc := core_arithmetic_le_lem_376 h i
  have h0 := abs_le_lem_2126 h i
  have polynomial_rings_eq_lem_774 := core_arithmetic_le_lem_6676 h (i + 1)
  rw [integral_eq_lem_234 h i]
  unfold coreArithmeticDef_2510 coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_146 mvpolyPolyDef_720
  rw [core_arithmetic_le_lem_4908 h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al absDef_232 ω (i + 1) = T e al absDef_232 ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al absDef_232 ω i ≤ T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al absDef_232 ω (i + 1) = T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al absDef_232 ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al absDef_232 ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al absDef_232 ω i),
          max_eq_left ht.le]
      rw [hT, core_arithmetic_eq_zero_lem_556 h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem core_arithmetic_le_lem_5340 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : coreArithmeticDef_942 e al absDef_232 ω n (i + 1) = coreArithmeticDef_2510 e al absDef_232 ω n i := by
  unfold coreArithmeticDef_942 coreArithmeticDef_2510 p tau_2 mvpoly_poly_eq_lem_126 coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_146 CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, core_arithmetic_le_lem_4908 h i]
  ring

theorem core_arithmetic_le_lem_2938 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : 1 / 2 ≤ integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := by
  rw [integral_eq_lem_234 h i]
  have := core_arithmetic_le_lem_6676 h (i + 1)
  have := abs_le_lem_2126 h (i + 1)
  have := core_arithmetic_le_lem_1832 h i
  have := h.prop_fld_2124 i
  have := h.prop_fld_2124 (i + 1)
  linarith

theorem core_arithmetic_le_lem_1996 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n (i + 1) ≤ integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := by
  rw [integral_eq_lem_234 h i, integral_eq_lem_234 h (i + 1), core_arithmetic_le_lem_4908 h (i + 1)]
  have := (core_arithmetic_le_lem_1570 h (i + 1)).1
  have := abs_le_lem_2126 h i
  have := abs_le_lem_2126 h (i + 1 + 1)
  have := h.sum_eq_lem_88 (show i ≤ i + 1 + 1 by omega)
  linarith

theorem core_arithmetic_le_lem_5258 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) : integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n 0 ≤ a' e al absDef_232 ω n 0 := by
  have := (core_arithmetic_le_lem_1570 h 0).1
  have := abs_le_lem_2126 h (0 + 1)
  have := polynomial_rings_le_lem_1844 h 0
  have := le_max_right (artinGaloisDef_1432 al absDef_232) 0
  have := h.sum_eq_lem_88 (Nat.zero_le (0 + 1))
  unfold integrable_integral_eq_of_tendsto_lem a' c' p tau_2
  rw [core_arithmetic_le_lem_4908 h 0]
  linarith

end CoreArithmeticNs3624

end AnalyticZeroFree.CoreArithmeticNs2462
