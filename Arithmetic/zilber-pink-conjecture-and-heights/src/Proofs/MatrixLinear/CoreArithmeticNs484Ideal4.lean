import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs484SumExists6

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open Finset MatrixLinearNs2726 MatrixLinearNs2726.A Real Matrix
variable {g : ℕ}

def idealDef_4 (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def polynomial_rings_le_lem_6 (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem matrix_linear_lt_lem_398 (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem ideal_abs_iff_lem_10 (a : ℝ) : idealDef_4 a = sin (arctan a) := by rw [sin_arctan, idealDef_4, sq, div_eq_mul_inv]
theorem abs_lt_lem_54 (a : ℝ) : polynomial_rings_le_lem_6 a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, polynomial_rings_le_lem_6, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem abs_lt_lem_166 (a : ℝ) : |idealDef_4 a| < 1 := by
  have h := sqrt_pos.2 (matrix_linear_lt_lem_398 a)
  rw [idealDef_4, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem abs_exists_lem_38 {a b : ℝ} (h : idealDef_4 a = idealDef_4 b) : a = b := by
  rw [ideal_abs_iff_lem_10, ideal_abs_iff_lem_10, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem matrix_linear_exists_of_abs_lem {c u : ℝ} (h : |u| < c) : ∃ a, c * idealDef_4 a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [ideal_abs_iff_lem_10, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem abs_le_lem_982 {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * idealDef_4 a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (abs_lt_lem_166 a).le

theorem matrix_linear_lt_lem_36 (a : ℝ) : 1 / 3 < polynomial_rings_le_lem_6 a := by rw [abs_lt_lem_54]; linarith [exp_pos (arsinh a)]
theorem matrix_linear_lt_lem_310 (a : ℝ) : 0 < (polynomial_rings_le_lem_6 a)⁻¹ ∧ (polynomial_rings_le_lem_6 a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [matrix_linear_lt_lem_36 a]), inv_lt_of_inv_lt₀ three_pos (by linarith [matrix_linear_lt_lem_36 a])⟩

def sumDef_606 (l : CoreArithmeticNs2664 g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * idealDef_4 a) fun p => if p.1.1 = p.1.2 then (polynomial_rings_le_lem_6 a)⁻¹ / 2 - 1 else 3 / 4 * idealDef_4 a
def matrixLinearDef_800 (x : CoreArithmeticNs2664 g → ℝ) : CoreArithmeticNs2664 g → ℝ := fun l => tan (π / 2 * sumDef_606 l (x l))

theorem matrix_linear_eq_lem_13088 (x : CoreArithmeticNs2664 g → ℝ) (l : CoreArithmeticNs2664 g) : mvpolyPolyDef_720 (matrixLinearDef_800 x l) = sumDef_606 l (x l) := by
  have h := fun a => (abs_le_lem_982 (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine matrix_linear_eq_of_abs_lem_20 ?_
  rcases l with p | p
  · exact h _
  · simp only [sumDef_606, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(matrix_linear_lt_lem_310 (x (.inr p))).1], by linarith [(matrix_linear_lt_lem_310 (x (.inr p))).2]⟩, h _]

theorem matrix_linear_eq_lem_10178 {x y : CoreArithmeticNs2664 g → ℝ} (h : matrixLinearDef_800 x = matrixLinearDef_800 y) : x = y := funext fun l => by
  have k := (matrix_linear_eq_lem_13088 x l).symm.trans (h ▸ matrix_linear_eq_lem_13088 y l)
  rcases l with p | p
  · exact abs_exists_lem_38 (mul_left_cancel₀ (by norm_num) k)
  · simp only [sumDef_606, Sum.elim_inr] at k
    split_ifs at k
    · have : polynomial_rings_le_lem_6 (x (.inr p)) = polynomial_rings_le_lem_6 (y (.inr p)) := inv_injective (by linarith)
      rw [abs_lt_lem_54, abs_lt_lem_54] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact abs_exists_lem_38 (mul_left_cancel₀ (by norm_num) k)

theorem matrix_linear_lt_lem_16 (p : CoreArithmeticNs1322 g) (x : CoreArithmeticNs2664 g → ℝ) : matrixDef_400 p (matrixLinearDef_800 x) = 3 / 4 * idealDef_4 (x (.inl p)) := matrix_linear_eq_lem_13088 x _
theorem matrix_linear_eq_lem_3586 {i j : Fin g} (h : i < j) (x : CoreArithmeticNs2664 g → ℝ) : nu_2 i j (matrixLinearDef_800 x) = 3 / 4 * idealDef_4 (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [nu_2, dif_pos h]; exact (matrix_linear_eq_lem_13088 x _).trans (if_neg h.ne)
theorem matrix_linear_eq_lem_4174 (i : Fin g) (x : CoreArithmeticNs2664 g → ℝ) : core_arithmetic_le_lem_14 i (matrixLinearDef_800 x) = (polynomial_rings_le_lem_6 (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [core_arithmetic_le_lem_14, dif_pos i.2]
  simp only [matrix_linear_eq_lem_13088, sumDef_606, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem matrix_linear_eq_zero_lem_144 (t : CoreArithmeticNs2664 g → ℝ) (i : Fin g) : core_arithmetic_le_lem_14 i t * mvpoly_poly_det_exists_lem_2 i t = (complexAnalyticDef_42 i t)⁻¹ := by
  rw [mvpoly_poly_det_exists_lem_2, matrix_linear_le_lem_274, mul_inv, mul_left_comm, mul_inv_cancel₀ (matrix_linear_le_lem_2070 _ t).1.ne', mul_one]

theorem matrix_linear_eq_zero_lem_518 (x : CoreArithmeticNs2664 g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → mvpoly_poly_det_exists_lem_2 i (matrixLinearDef_800 x) ≤ 3 * mvpoly_poly_det_exists_lem_2 j (matrixLinearDef_800 x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ mvpoly_poly_det_exists_lem_2 i (matrixLinearDef_800 x) := by
  have k : ∀ j : Fin g, (complexAnalyticDef_42 j (matrixLinearDef_800 x))⁻¹ ≤ 3 * mvpoly_poly_det_exists_lem_2 j (matrixLinearDef_800 x) := fun j => by
    rw [← matrix_linear_eq_zero_lem_144, matrix_linear_eq_lem_4174]; exact mul_le_mul_of_nonneg_right (matrix_linear_lt_lem_310 _).2.le ((core_arithmetic_eq_lem_25148 _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show complexAnalyticDef_42 0 (matrixLinearDef_800 x) = 1 from rfl, inv_one] at this
  linarith

theorem matrix_linear_exists_of_abs_lem_2 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : CoreArithmeticNs1322 g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (polynomial_rings_not_lem_24 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |IsSumLtPred Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, matrixDef_400 p (matrixLinearDef_800 x) = X p) ∧ ∀ i j, i ≤ j → absDef_186 i j (matrixLinearDef_800 x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := matrix_linear_exists_of_abs_lem_20 X (fun p => (hX p).trans (by norm_num)) n1 polynomial_rings_not_lem_24 d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ mvpoly_poly_det_exists_lem_2 i t ∧ mvpoly_poly_det_exists_lem_2 i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, sumDef_606 l a = mvpolyPolyDef_720 (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact matrix_linear_exists_of_abs_lem (show |matrixDef_400 p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have matrix_linear_le_lem_238 : core_arithmetic_le_lem_14 i t < 3 := lt_of_mul_lt_mul_right (a := mvpoly_poly_det_exists_lem_2 i t) (by
        rw [matrix_linear_eq_zero_lem_144]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show complexAnalyticDef_42 _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change mvpoly_poly_det_exists_lem_2 ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((core_arithmetic_eq_lem_25148 t).pos i).le
      have matrix_linear_le_lem_1950 : 0 < (core_arithmetic_le_lem_14 i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (matrix_linear_le_lem_2070 _ t).1 matrix_linear_le_lem_238
      refine ⟨sinh (log ((core_arithmetic_le_lem_14 i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [sumDef_606, Sum.elim_inr, if_true]
      rw [abs_lt_lem_54, arsinh_sinh, exp_log matrix_linear_le_lem_1950, add_sub_cancel, inv_inv, core_arithmetic_le_lem_14, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := core_arithmetic_eq_lem_20662 (threeSiteGhzOrWittVar t) (core_arithmetic_eq_lem_25148 t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (IsSumLtPred Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((core_arithmetic_eq_lem_25148 t).pos i)] at b
      have : |nu_2 i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := mvpoly_poly_det_exists_lem_2 i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (polynomial_rings_not_lem_24 i j l) (d0 i).le]) ((core_arithmetic_eq_lem_25148 t).pos i).le
      rw [nu_2, dif_pos l] at this
      simp only [sumDef_606, Sum.elim_inr, if_neg l.ne]
      exact matrix_linear_exists_of_abs_lem this
  choose x hx using k
  obtain rfl : matrixLinearDef_800 x = t := funext fun l => matrix_linear_eq_lem_7502 ((matrix_linear_eq_lem_13088 x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem abs_le_of_matrix_lem_20 {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (MatrixLinearNs996 : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have linear_recurrence_eq_lem_486 := h2 m fun e => z (congrFun e a)
  have linear_recurrence_eq_lem_500 := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left MatrixLinearNs996).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have linear_recurrence_eq_lem_320 : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (abs_sum_le_lem_106 univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_left ((linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_486.le).trans (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 MatrixLinearNs996.le)) MatrixLinearNs996.le
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (CoreArithmeticNs2252 ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem submodule_mem_lem_254 (c : ℝ) (l : ι) : (fun x => c * idealDef_4 (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.matrix_linear_mem_lem_20 ((pow_one (W L)).ge (matrix_linear_mem_of_submodule_matrix_lem_6 l)) (abelianHeightsDef_260 (hL l)))

theorem matrix_linear_mem_lem_1348 (l : ι) : (fun x => polynomial_rings_le_lem_6 (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (matrix_linear_mem_of_submodule_matrix_lem_6 l)
  add_mem (add_mem (matrix_linear_mem_lem_932 _) (up (by norm_num) c)) (A.matrix_linear_mem_lem_20 (add_mem (matrix_linear_mem_lem_932 1) (A.matrix_linear_mem_lem_20 c c)) (abelianHeightsDef_260 (hL l)))

theorem matrix_linear_mem_lem_700 (e : CoreArithmeticNs2664 g → ι) (i j : Fin g) : (fun x => absDef_186 i j (matrixLinearDef_800 (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => nu_2 i j (matrixLinearDef_800 (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [matrix_linear_eq_lem_3586 h]; exact submodule_mem_lem_254 hL _ _
    · rw [nu_2, dif_neg h]; exact matrix_linear_mem_lem_932 _
  have b : ∀ k ≤ g, (fun x => (complexAnalyticDef_42 k (matrixLinearDef_800 (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact matrix_linear_mem_lem_932 (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [matrix_linear_le_lem_274, mul_inv, matrix_linear_eq_lem_4174 ⟨k, hk⟩, inv_inv]
      exact A.matrix_linear_mem_lem_20 (ih (Nat.le_of_succ_le hk)) (matrix_linear_mem_lem_1348 hL _)
  have c : (fun x => absDef_186 i j (matrixLinearDef_800 (x ∘ e))) =
      ∑ k : Fin g, (fun x => (complexAnalyticDef_42 (k + 1) (matrixLinearDef_800 (x ∘ e)))⁻¹) * (fun x => nu_2 k i (matrixLinearDef_800 (x ∘ e))) * fun x => nu_2 k j (matrixLinearDef_800 (x ∘ e)) :=
    funext fun x => by simp [absDef_186, sumDef_444, mvpoly_poly_det_exists_lem_2]
  rw [c]
  exact sum_mem fun k _ => A.matrix_linear_mem_lem_20 (A.matrix_linear_mem_lem_20 (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem matrix_linear_eq_lem_7716 [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : IsMatrixLinearMemPred44 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (matrix_linear_lt_lem_398 a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (matrix_linear_lt_lem_398 _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (matrix_linear_lt_lem_398 a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := abelianHeightsDef_260 (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (deriv_eq_of_diff_has_deriv_lem (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.matrix_linear_mem_lem_20 (D' := 0) (neg_mem (A.matrix_linear_mem_lem_20 ((pow_one (W L)).ge (matrix_linear_mem_of_submodule_matrix_lem_6 l)) (A.matrix_linear_mem_lem_20 w (A.matrix_linear_mem_lem_20 w w)))) (matrix_linear_mem_lem_932 _)
end

end CoreArithmeticNs1418.CoreArithmeticNs484
