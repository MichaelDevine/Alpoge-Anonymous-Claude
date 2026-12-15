module

public import Proofs.TensorLiouville.CoreArithmeticNs1600ConvexMeasureExistsPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600

theorem core_arithmetic_prop_of_sum_lem_106 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : LogPlacedTensorCost P) {g m h : ℕ} {κ : ℝ} (ι : CoreArithmeticNs2422 m → P) (Φ : EuclideanPlaneR2 → P)

def CoreArithmeticNs1004 : Prop :=
  ∀ a a' : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def MatrixLinearExpansionNs (κ : ℝ) : Prop :=
  ∀ a : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (coreArithmeticDef_968 p)| ≤ κ

noncomputable def matrixLinearDef_886 (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l)) -
      F.d (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) (ι (target (abelianHeightsDef_4 s) l)))

variable {F Φ}

theorem CoreArithmeticNs1004.core_arithmetic_le_lem_6564 (hΦ : CoreArithmeticNs1004 F Φ) (s : ConvexMeasureIncNs g) (l : CoreArithmeticNs2748) :
    F.d (Φ (coreArithmeticDef_2716 s)) (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_le_lem_710 s) (abs_le_lem_2288 _)).trans_eq ?_
  rw [tensor_liouville_lt_lem_38 s i, tensor_liouville_eq_lem_88, abs_eq_lem_134]
  cases b <;> simp [tensor_liouville_eq_lem_472, tensor_liouville_lt_lem_34]

theorem CoreArithmeticNs1004.core_arithmetic_le_lem_5614 (hΦ : CoreArithmeticNs1004 F Φ) (s : ConvexMeasureIncNs (2 * m * h)) (i : Fin 2) (b : Bool) :
    matrixLinearDef_886 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (abelianHeightsDef_4 s) (i, b))) -
        F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (abelianHeightsDef_4 s) (i, b)))) := by
  have k (b' : Bool) := (F.tensor_liouville_le_lem_212 _ (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) (i, b)))).trans
    (add_le_add ((F.log_card_ne_zero_lem _ _).trans_le (hΦ.core_arithmetic_le_lem_6564 s (i, b'))) le_rfl)
  have linear_recurrence_eq_lem_476 := k false
  have linear_recurrence_eq_lem_486 := k true
  unfold matrixLinearDef_886
  cases b <;> simp only [tensor_liouville_eq_lem_88, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 ⊢ <;>
    linarith

variable {ι}

theorem CoreArithmeticNs1004.sum_le_lem_48 (hΦ : CoreArithmeticNs1004 F Φ) (hι : MatrixLinearExpansionNs F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, matrixLinearDef_886 F ι Φ (prodDef_4 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (prodDef_4 i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : matrixLinearDef_886 F ι Φ (prodDef_4 i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [tensor_liouville_eq_lem_524, tensor_liouville_lt_lem_6, sum_lt_lem_98] using hΦ.core_arithmetic_le_lem_5614 ι (prodDef_4 i x r) i b
  have h_step_hyp_23926 (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := tensor_liouville_le_lem_204 hm i b a r
    have norm_sum_eq_lem_28 {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (abs_le_lem_1240 i (abs_le_lem_1986 hn) (abs_le_lem_306 r)) (target (prodDef_4 i a r.divNat) (i, b))
    have n0 := norm_sum_eq_lem_28 (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := norm_sum_eq_lem_28 (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, core_arithmetic_prop_of_sum_lem_106, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => h_step_hyp_23926 a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have matrix_linear_eq_lem_9940 : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem CoreArithmeticNs1004.sum_le_lem_292 (hΦ : CoreArithmeticNs1004 F Φ) (hι : MatrixLinearExpansionNs F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : ConvexMeasureIncNs (2 * m * h), ∑ l, matrixLinearDef_886 F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_lt_lem_30 i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.sum_le_lem_48 hι hm i b r).trans_eq (by simp)

theorem MatrixLinearExpansionNs.abs_le_lem_1694 (hι : MatrixLinearExpansionNs F ι Φ κ) (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) :
    |F.d (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (abs_le_lem_710 s) _) (abs_le_lem_958 s l))

theorem MatrixLinearExpansionNs.core_arithmetic_le_lem_260 (hι : MatrixLinearExpansionNs F ι Φ κ) (e : TensorLiouvilleTellNs (2 * m * h)) :
    F.d (Φ (coreArithmeticDef_466 (coreArithmeticDef_58 e))) (ι (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (abs_le_lem_2288 (coreArithmeticDef_58 e)) (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)))).1
  linarith [tensor_liouville_le_lem_184 e]

end PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600
