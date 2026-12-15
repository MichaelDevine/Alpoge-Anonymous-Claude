module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600

noncomputable def IsConvexMeasureExistsPred2 (i : Fin 2) (x y : ℝ) : EuclideanPlaneR2 := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_le_lem_1240 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |IsConvexMeasureExistsPred2 i x y j| ≤ 2 := by
  simp only [IsConvexMeasureExistsPred2]
  split_ifs <;> assumption

theorem abs_eq_lem_134 (i : Fin 2) (x x' y : ℝ) :
    |IsConvexMeasureExistsPred2 i x y 0 - IsConvexMeasureExistsPred2 i x' y 0| + |IsConvexMeasureExistsPred2 i x y 1 - IsConvexMeasureExistsPred2 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [IsConvexMeasureExistsPred2]

theorem tensor_liouville_eq_lem_822 (i : Fin 2) (x y x' y' : ℝ) :
    dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [IsConvexMeasureExistsPred2, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem abs_le_lem_2230 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') := by
  rw [tensor_liouville_eq_lem_822]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem sqrt_abs_le_lem_12 (i : Fin 2) (x y x' y' : ℝ) : dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [tensor_liouville_eq_lem_822, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem abs_le_lem_2366 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [tensor_liouville_eq_lem_822, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def MatrixLinearNs72 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_le_lem_1986 {n : ℕ} (hn : n ≤ g) : |MatrixLinearNs72 g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [MatrixLinearNs72, abs_le]
  constructor <;> linarith

theorem abs_le_lem_306 (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem tensor_liouville_eq_lem_472 (g n : ℕ) : mid g n - MatrixLinearNs72 g n = 1 / g := by
  rw [mid, MatrixLinearNs72]; ring

theorem tensor_liouville_lt_lem_34 (g n : ℕ) : mid g n - MatrixLinearNs72 g (n + 1) = -(1 / g) := by
  rw [mid, MatrixLinearNs72]; push_cast; ring

theorem tensor_liouville_ne_zero_lem_42 (hh : 0 < h) (a : ℕ) : MatrixLinearNs72 (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [MatrixLinearNs72]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem tensor_liouville_mem_lem_20 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def prodDef_4 (i : Fin 2) (x r : Fin g) : ConvexMeasureIncNs g := fun j => if j = i then x else r

@[simp] theorem tensor_liouville_eq_lem_524 (i : Fin 2) (x r : Fin g) : prodDef_4 i x r i = x := ite_eq_left rfl

@[simp] theorem tensor_liouville_lt_lem_6 (i : Fin 2) (x r : Fin g) : prodDef_4 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem sum_lt_lem_98 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : abelianHeightsDef_4 (prodDef_4 i x r) = prodDef_4 i x.divNat r.divNat := by
  funext j
  simp only [abelianHeightsDef_4, prodDef_4]
  split_ifs <;> rfl

theorem sum_lt_lem_30 (i : Fin 2) (f : ConvexMeasureIncNs g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (prodDef_4 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => prodDef_4 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem tensor_liouville_lt_lem_38 (s : ConvexMeasureIncNs g) (i : Fin 2) : coreArithmeticDef_2716 s = IsConvexMeasureExistsPred2 i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem tensor_liouville_eq_lem_652 (e : ConvexMeasureIndexNs2 g) : coreArithmeticDef_466 e = IsConvexMeasureExistsPred2 e.1 (MatrixLinearNs72 g e.2.1) (mid g e.2.2) := rfl

theorem tensor_liouville_eq_lem_88 (s : ConvexMeasureIncNs g) (i : Fin 2) (b : Bool) :
    coreArithmeticDef_466 (coreArithmeticDef_1676 s (i, b)) = IsConvexMeasureExistsPred2 i (MatrixLinearNs72 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem abs_le_lem_710 (s : ConvexMeasureIncNs g) (j : Fin 2) : |coreArithmeticDef_2716 s j| ≤ 2 := abs_le_lem_306 (s j)

theorem abs_le_lem_2288 (e : ConvexMeasureIndexNs2 g) (j : Fin 2) : |coreArithmeticDef_466 e j| ≤ 2 :=
  abs_le_lem_1240 _ (abs_le_lem_1986 (Nat.lt_succ_iff.1 e.2.1.2)) (abs_le_lem_306 _) j

theorem tensor_liouville_eq_lem_898 (α : ConvexMeasureIncNs (2 * m)) (i : Fin 2) (b : Bool) : coreArithmeticDef_968 (target α (i, b)) =
    IsConvexMeasureExistsPred2 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [coreArithmeticDef_968, target, IsConvexMeasureExistsPred2] <;> field_simp <;> ring

theorem tensor_liouville_eq_lem_82 (e : TensorLiouvilleTellNs (2 * m)) :
    coreArithmeticDef_968 (coreArithmeticDef_1678 e) = IsConvexMeasureExistsPred2 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [coreArithmeticDef_968, coreArithmeticDef_1678, IsConvexMeasureExistsPred2] <;> field_simp <;> ring

theorem tensor_liouville_ne_zero_lem_12 (e : TensorLiouvilleTellNs g) : coreArithmeticDef_466 (coreArithmeticDef_58 e) = IsConvexMeasureExistsPred2 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [tensor_liouville_eq_lem_652]
  cases b
  · simp [coreArithmeticDef_58, MatrixLinearNs72]
  · simp only [coreArithmeticDef_58, MatrixLinearNs72, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem tensor_liouville_le_lem_184 (e : TensorLiouvilleTellNs (2 * m * h)) : dist (coreArithmeticDef_466 (coreArithmeticDef_58 e)) (coreArithmeticDef_968 (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) ≤ 1 / m := by
  have core_arithmetic_eq_lem_15176 := tensor_liouville_mem_lem_20 e.2.2
  have h_step_hyp_50206 : coreArithmeticDef_968 (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) = IsConvexMeasureExistsPred2 e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    tensor_liouville_eq_lem_82 _
  rw [tensor_liouville_ne_zero_lem_12, h_step_hyp_50206]
  refine (sqrt_abs_le_lem_12 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg core_arithmetic_eq_lem_15176.1]
  exact core_arithmetic_eq_lem_15176.2

theorem abs_le_lem_958 (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) :
    |dist (coreArithmeticDef_2716 s) (coreArithmeticDef_968 (target (abelianHeightsDef_4 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := tensor_liouville_mem_lem_20 (s i)
  have core_arithmetic_eq_lem_15176 := tensor_liouville_mem_lem_20 (s i.rev)
  rw [tensor_liouville_lt_lem_38 s i, tensor_liouville_eq_lem_898]
  simp only [abelianHeightsDef_4]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := abs_le_lem_2230 i x y (a + σ) β
  have h2 := sqrt_abs_le_lem_12 i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg core_arithmetic_eq_lem_15176.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]

theorem tensor_liouville_le_lem_204 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (a * h)) (mid (2 * m * h) r)) (coreArithmeticDef_968 (target (prodDef_4 i a r.divNat) (i, b))) -
        dist (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (coreArithmeticDef_968 (target (prodDef_4 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have core_arithmetic_eq_lem_15176 := tensor_liouville_mem_lem_20 r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [tensor_liouville_eq_lem_898, tensor_liouville_ne_zero_lem_42 hh, tensor_liouville_ne_zero_lem_42 hh, tensor_liouville_eq_lem_524, tensor_liouville_lt_lem_6, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := abs_le_lem_2366 i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := abs_le_lem_2230 i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := abs_le_lem_2230 i (x - 1) y (x - 1 +    1) β
    have h₂ := abs_le_lem_2366 i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600
