module
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmeticEq

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406

def coreArithmeticDef_2056 (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def coreArithmeticDef_1996 (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def coreArithmeticDef_1208 (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def IsCoreArithmeticLePred202 (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - coreArithmeticDef_1996 γ e) * coreArithmeticDef_1208 e (coreArithmeticDef_2056 γ e) i + coreArithmeticDef_1996 γ e * coreArithmeticDef_1208 e (coreArithmeticDef_2056 γ e + 1) i

theorem core_arithmetic_le_lem_3748 {γ e : ℝ} : 0 ≤ coreArithmeticDef_1996 γ e ∧ coreArithmeticDef_1996 γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem core_arithmetic_eq_lem_20734 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (coreArithmeticDef_2056 γ e : ℝ) + coreArithmeticDef_1996 γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold coreArithmeticDef_2056 coreArithmeticDef_1996
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem core_arithmetic_eq_lem_7430 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((coreArithmeticDef_2056 γ e : ℝ) + coreArithmeticDef_1996 γ e) - 2 * e := by
  have matrix_linear_eq_zero_lem_1192 : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [core_arithmetic_eq_lem_20734 hγ he, mul_add, h4]
  ring

theorem core_arithmetic_eq_zero_lem_698 {γ e : ℝ} {i : ℕ} (hi : coreArithmeticDef_2056 γ e ≤ i) : IsCoreArithmeticLePred202 γ e i = 0 := by
  unfold IsCoreArithmeticLePred202 coreArithmeticDef_1208
  have hb : (coreArithmeticDef_2056 γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((coreArithmeticDef_2056 γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((coreArithmeticDef_2056 γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem core_arithmetic_eq_lem_10312 {γ e : ℝ} {j s : ℕ} (h : coreArithmeticDef_2056 γ e = j + s + 1) :
    IsCoreArithmeticLePred202 γ e j =
      2 * e * ((1 - coreArithmeticDef_1996 γ e) * (s : ℝ) ^ 2 + coreArithmeticDef_1996 γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold IsCoreArithmeticLePred202 coreArithmeticDef_1208
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem core_arithmetic_eq_lem_10528 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : coreArithmeticDef_2056 γ e = i + s + 1) :
    IsCoreArithmeticIffPred82 γ (IsCoreArithmeticLePred202 γ e) i =
      2 * e * ((1 - coreArithmeticDef_1996 γ e) * ((s : ℝ) + 1) ^ 2 + coreArithmeticDef_1996 γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := core_arithmetic_eq_lem_7430 hγ he
    have hb : (coreArithmeticDef_2056 γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show IsCoreArithmeticLePred202 γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, core_arithmetic_eq_lem_10312 hs]
    linear_combination hg
  · show IsCoreArithmeticLePred202 γ e k = _
    rw [core_arithmetic_eq_lem_10312 (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem core_arithmetic_le_lem_5606 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : coreArithmeticDef_2056 γ e ≤ i) :
    IsCoreArithmeticIffPred82 γ (IsCoreArithmeticLePred202 γ e) i ≤ 2 * e * coreArithmeticDef_1996 γ e := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  rcases i with _ | k
  · have polynomial_rings_eq_lem_496 : coreArithmeticDef_2056 γ e = 0 := by omega
    have hg := core_arithmetic_eq_lem_7430                    hγ he
    rw [polynomial_rings_eq_lem_496] at hg
    push_cast at hg
    show IsCoreArithmeticLePred202 γ e 0 + max γ 0 ≤        _
    rw [core_arithmetic_eq_zero_lem_698 hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show IsCoreArithmeticLePred202 γ e k ≤ _
    by_cases hk : coreArithmeticDef_2056 γ e ≤ k
    · rw [core_arithmetic_eq_zero_lem_698 hk]
      exact mul_nonneg (by linarith) hy0
    · rw [core_arithmetic_eq_lem_10312 (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem core_arithmetic_eq_lem_748 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : coreArithmeticDef_2056 γ e = i + s + 1) :
    max ((IsCoreArithmeticIffPred82 γ (IsCoreArithmeticLePred202 γ e) i + IsCoreArithmeticLePred202 γ e i) / 2 - e) 0 =
      2 * e * ((1 - coreArithmeticDef_1996 γ e) * ((s : ℝ) * (s + 1)) + coreArithmeticDef_1996 γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  have h_step_hyp_28336 : 0 ≤ 1 - coreArithmeticDef_1996 γ e := by linarith
  rw [core_arithmetic_eq_lem_10528 hγ he hs, core_arithmetic_eq_lem_10312 hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le h_step_hyp_28336) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem core_arithmetic_eq_lem_5164 {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : coreArithmeticDef_2056 γ e = i + s + 1) :
    max ((IsCoreArithmeticLePred202 γ e i + IsCoreArithmeticLePred202 γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - coreArithmeticDef_1996 γ e) * (((s : ℝ) - 1) * s) + coreArithmeticDef_1996 γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  have h_step_hyp_28336 : 0 ≤ 1 - coreArithmeticDef_1996 γ e := by linarith
  rcases s with _ | t
  · rw [core_arithmetic_eq_lem_10312 (s := 0) hs, core_arithmetic_eq_zero_lem_698 (by omega : coreArithmeticDef_2056 γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [core_arithmetic_eq_lem_10312 hs,
      core_arithmetic_eq_lem_10312 (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le h_step_hyp_28336) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem core_arithmetic_eq_lem_4592 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    matrixLinearDef_20 γ e (IsCoreArithmeticLePred202 γ e) = IsCoreArithmeticLePred202 γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  show (max ((IsCoreArithmeticIffPred82 γ (IsCoreArithmeticLePred202 γ e) i + IsCoreArithmeticLePred202 γ e i) / 2 - e) 0 +
      max ((IsCoreArithmeticLePred202 γ e i + IsCoreArithmeticLePred202 γ e (i + 1)) / 2 - e) 0) / 2 = IsCoreArithmeticLePred202 γ e i
  rcases le_or_gt (coreArithmeticDef_2056 γ e) i with hib | hib
  · have hP := core_arithmetic_le_lem_5606 hγ he hib
    have h_step_hyp_43492 : e * coreArithmeticDef_1996 γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [core_arithmetic_eq_zero_lem_698 hib, core_arithmetic_eq_zero_lem_698 (by omega : coreArithmeticDef_2056 γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, coreArithmeticDef_2056 γ e = i + s + 1 := ⟨coreArithmeticDef_2056 γ e - i - 1, by omega⟩
    rw [core_arithmetic_eq_lem_748 hγ he hs, core_arithmetic_eq_lem_5164 he hs, core_arithmetic_eq_lem_10312 hs]
    ring

theorem core_arithmetic_le_lem_4206 {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ IsCoreArithmeticLePred202 γ e i := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  have h_step_hyp_28336 : 0 ≤ 1 - coreArithmeticDef_1996 γ e := by linarith
  unfold IsCoreArithmeticLePred202 coreArithmeticDef_1208
  exact add_nonneg (mul_nonneg h_step_hyp_28336 (by positivity)) (mul_nonneg hy0 (by positivity))

theorem core_arithmetic_le_lem_3828 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * IsCoreArithmeticLePred202 γ e i := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  have h_step_hyp_28336 : 0 ≤ 1 - coreArithmeticDef_1996 γ e := by linarith
  have hg := core_arithmetic_eq_lem_7430 hγ he
  rcases le_or_gt (coreArithmeticDef_2056 γ e) i with hib | hib
  · have hb : (coreArithmeticDef_2056 γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [core_arithmetic_eq_zero_lem_698 hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, coreArithmeticDef_2056 γ e = i + s + 1 := ⟨coreArithmeticDef_2056 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + coreArithmeticDef_1996 γ e) := by
      linear_combination hg
    rw [core_arithmetic_eq_lem_10312 hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 h_step_hyp_28336)]

theorem core_arithmetic_le_lem_4792 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * IsCoreArithmeticLePred202 γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := core_arithmetic_le_lem_3748 (γ := γ) (e := e)
  have hg := core_arithmetic_eq_lem_7430 hγ he
  rcases le_or_gt (coreArithmeticDef_2056 γ e) i with hib | hib
  · rw [core_arithmetic_eq_zero_lem_698 hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, coreArithmeticDef_2056 γ e = i + s + 1 := ⟨coreArithmeticDef_2056 γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + coreArithmeticDef_1996 γ e) + 2 * e := by
      linear_combination hg
    rw [core_arithmetic_eq_lem_10312 hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (coreArithmeticDef_1996 γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem abs_le_lem_1608 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : card_exists_lem_2 γ e N ≤ IsCoreArithmeticLePred202 γ e := by
  induction N with
  | zero => exact fun i => core_arithmetic_le_lem_4206 he i
  | succ n ih =>
    have hs : card_exists_lem_2 γ e (n + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc matrixLinearDef_20 γ e (card_exists_lem_2 γ e n) ≤ matrixLinearDef_20 γ e (IsCoreArithmeticLePred202 γ e) := core_arithmetic_le_lem_100 le_rfl ih
      _ = IsCoreArithmeticLePred202 γ e := core_arithmetic_eq_lem_4592 hγ he

theorem core_arithmetic_eq_zero_lem_162 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : coreArithmeticDef_2056 γ e ≤ i) : card_exists_lem_2 γ e N i = 0 :=
  le_antisymm ((abs_le_lem_1608 hγ he N i).trans (core_arithmetic_eq_zero_lem_698 hi).le) (mono_abs_le_lem_28 γ e N i)

theorem core_arithmetic_eq_zero_lem_116 {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    card_exists_lem_2 γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [core_arithmetic_eq_zero_lem_310 hγ he.le N]
  · exact core_arithmetic_eq_zero_lem_162 hγ.le he N (Nat.floor_le_of_le hi)

end AnalyticZeroFree.WittSubspaceNs8
