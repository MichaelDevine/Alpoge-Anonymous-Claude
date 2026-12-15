module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600

noncomputable def IsConvexMeasureExistsPred2 (i : Fin 2) (x y : ℝ) : EuclideanPlaneR2 := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_le_lem_1240 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |IsConvexMeasureExistsPred2 i x y j| ≤ 2 := by
  simp only [IsConvexMeasureExistsPred2, PiLp.toLp_apply]; split_ifs <;> assumption

theorem abs_eq_lem_134 (i : Fin 2) (x x' y : ℝ) :
    |IsConvexMeasureExistsPred2 i x y 0 - IsConvexMeasureExistsPred2 i x' y 0| + |IsConvexMeasureExistsPred2 i x y 1 - IsConvexMeasureExistsPred2 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [IsConvexMeasureExistsPred2]

theorem tensor_liouville_eq_lem_822 (i : Fin 2) (x y x' y' : ℝ) :
    dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [IsConvexMeasureExistsPred2, Real.dist_eq, sq_abs, add_comm]

theorem abs_le_lem_2230 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') := by
  rw [tensor_liouville_eq_lem_822]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem sqrt_abs_le_lem_12 (i : Fin 2) (x y x' y' : ℝ) :
    dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [tensor_liouville_eq_lem_822, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem abs_le_lem_2366 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (IsConvexMeasureExistsPred2 i x y) (IsConvexMeasureExistsPred2 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [tensor_liouville_eq_lem_822, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def MatrixLinearNs72 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_le_lem_1986 {n : ℕ} (hn : n ≤ g) : |MatrixLinearNs72 g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [MatrixLinearNs72, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem abs_le_lem_306 (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem tensor_liouville_eq_lem_472 (g n : ℕ) : mid g n - MatrixLinearNs72 g n = 1 / g := by
  simp only [mid, MatrixLinearNs72]; ring

theorem tensor_liouville_lt_lem_34 (g n : ℕ) : mid g n - MatrixLinearNs72 g (n + 1) = -(1 / g) := by
  simp only [mid, MatrixLinearNs72]; push_cast; ring

theorem tensor_liouville_ne_zero_lem_42 (hh : 0 < h) (a : ℕ) : MatrixLinearNs72 (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [MatrixLinearNs72]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [MatrixLinearNs72]; push_cast; field_simp; ring

theorem tensor_liouville_mem_lem_20 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_step_hyp_11556 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h_abs_hyp_162]
  nlinarith [mul_le_mul_of_nonneg_left hr h_abs_hyp_162.le]

def prodDef_4 (i : Fin 2) (x r : Fin g) : ConvexMeasureIncNs g := fun j => if j = i then x else r

@[simp] theorem tensor_liouville_eq_lem_524 (i : Fin 2) (x r : Fin g) : prodDef_4 i x r i = x := by
  simp [prodDef_4]

@[simp] theorem tensor_liouville_lt_lem_6 (i : Fin 2) (x r : Fin g) : prodDef_4 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem sum_lt_lem_98 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    abelianHeightsDef_4 (prodDef_4 i x r) = prodDef_4 i x.divNat r.divNat := by
  funext j; simp only [abelianHeightsDef_4, prodDef_4]; split_ifs <;> rfl

theorem sum_lt_lem_30 (i : Fin 2) (f : ConvexMeasureIncNs g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (prodDef_4 i x r) := by
  have hs : ∀ s : ConvexMeasureIncNs g, prodDef_4 i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : ConvexMeasureIncNs g => (s i.rev, s i), fun p => prodDef_4 i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem tensor_liouville_lt_lem_38 (s : ConvexMeasureIncNs g) (i : Fin 2) :
    coreArithmeticDef_2716 s = IsConvexMeasureExistsPred2 i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [coreArithmeticDef_2716, IsConvexMeasureExistsPred2, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem tensor_liouville_eq_lem_652 (e : ConvexMeasureIndexNs2 g) : coreArithmeticDef_466 e = IsConvexMeasureExistsPred2 e.1 (MatrixLinearNs72 g e.2.1) (mid g e.2.2) := rfl

theorem tensor_liouville_eq_lem_88 (s : ConvexMeasureIncNs g) (i : Fin 2) (b : Bool) :
    coreArithmeticDef_466 (coreArithmeticDef_1676 s (i, b)) = IsConvexMeasureExistsPred2 i (MatrixLinearNs72 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [tensor_liouville_eq_lem_652, coreArithmeticDef_1676]

theorem abs_le_lem_710 (s : ConvexMeasureIncNs g) (j : Fin 2) : |coreArithmeticDef_2716 s j| ≤ 2 :=
  abs_le_lem_306 (s j)

theorem abs_le_lem_2288 (e : ConvexMeasureIndexNs2 g) (j : Fin 2) : |coreArithmeticDef_466 e j| ≤ 2 := by
  rw [tensor_liouville_eq_lem_652]
  exact abs_le_lem_1240 _ (abs_le_lem_1986 (Nat.lt_succ_iff.mp e.2.1.isLt)) (abs_le_lem_306 _) j

theorem tensor_liouville_eq_lem_898 (α : ConvexMeasureIncNs (2 * m)) (i : Fin 2) (b : Bool) : coreArithmeticDef_968 (target α (i, b)) =
    IsConvexMeasureExistsPred2 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [coreArithmeticDef_968, IsConvexMeasureExistsPred2, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem tensor_liouville_eq_lem_82 (e : TensorLiouvilleTellNs (2 * m)) :
    coreArithmeticDef_968 (coreArithmeticDef_1678 e) = IsConvexMeasureExistsPred2 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [coreArithmeticDef_968, IsConvexMeasureExistsPred2, coreArithmeticDef_1678]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem tensor_liouville_ne_zero_lem_12 (e : TensorLiouvilleTellNs g) :
    coreArithmeticDef_466 (coreArithmeticDef_58 e) = IsConvexMeasureExistsPred2 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [tensor_liouville_eq_lem_652]
  cases b <;> simp [coreArithmeticDef_58, MatrixLinearNs72, mul_div_assoc, hg] <;> norm_num

theorem tensor_liouville_le_lem_184 (e : TensorLiouvilleTellNs (2 * m * h)) :
    dist (coreArithmeticDef_466 (coreArithmeticDef_58 e)) (coreArithmeticDef_968 (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [tensor_liouville_ne_zero_lem_12, tensor_liouville_eq_lem_82]
  refine (sqrt_abs_le_lem_12 _ _ _ _ _).trans ?_
  have := tensor_liouville_mem_lem_20 r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [matrix_linear_exists_lem_612] using key

theorem abs_le_lem_958 (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) :
    |dist (coreArithmeticDef_2716 s) (coreArithmeticDef_968 (target (abelianHeightsDef_4 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := tensor_liouville_mem_lem_20 (s i)
  obtain ⟨abs_sum_le_lem_246, hv1⟩ := tensor_liouville_mem_lem_20 (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [tensor_liouville_lt_lem_38 s i, tensor_liouville_eq_lem_898, abs_le]
  simp only [abelianHeightsDef_4]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (abs_le_lem_2230 ..) 1),
    (sub_le_sub_right (sqrt_abs_le_lem_12 ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg abs_sum_le_lem_246]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem tensor_liouville_le_lem_204 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (coreArithmeticDef_968 (target (prodDef_4 i a r.divNat) (i, b))) -
        dist (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (coreArithmeticDef_968 (target (prodDef_4 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨abs_sum_le_lem_246, hv1⟩ := tensor_liouville_mem_lem_20 r
  have hsq := pow_le_pow_left₀ abs_sum_le_lem_246 hv1 2
  rw [tensor_liouville_ne_zero_lem_42 hh, tensor_liouville_ne_zero_lem_42 hh, tensor_liouville_eq_lem_898, tensor_liouville_eq_lem_524, tensor_liouville_lt_lem_6, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (abs_le_lem_2230 ..) (abs_le_lem_2366 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (abs_le_lem_2230 ..) (abs_le_lem_2366 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600
