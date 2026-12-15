module

public import Proofs.TensorLiouville.CoreArithmeticNs1600ConvexMeasureExists
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600

theorem core_arithmetic_prop_of_sum_lem_106 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have log_height_le_lem_26 : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [log_height_le_lem_26, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : LogPlacedTensorCost P) {g m h : ℕ} {κ : ℝ} (ι : CoreArithmeticNs2422 m → P) (Φ : EuclideanPlaneR2 → P)

def CoreArithmeticNs1004 : Prop :=
  ∀ a a' : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def MatrixLinearExpansionNs (κ : ℝ) : Prop := ∀ a : EuclideanPlaneR2, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (coreArithmeticDef_968 p)| ≤ κ

noncomputable def matrixLinearDef_886 (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l)) - F.d (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) (ι (target (abelianHeightsDef_4 s) l)))

variable {F Φ}

theorem CoreArithmeticNs1004.core_arithmetic_le_lem_6564 (hΦ : CoreArithmeticNs1004 F Φ) (s : ConvexMeasureIncNs g) (l : CoreArithmeticNs2748) :
    F.d (Φ (coreArithmeticDef_2716 s)) (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_le_lem_710 s) (abs_le_lem_2288 _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [tensor_liouville_lt_lem_38 s i, tensor_liouville_eq_lem_88, abs_eq_lem_134]
  cases b
  · simp only [Bool.false_eq_true, ite_false, tensor_liouville_eq_lem_472, abs_of_nonneg hg]
  · simp only [ite_true, tensor_liouville_lt_lem_34, abs_neg, abs_of_nonneg hg]

theorem CoreArithmeticNs1004.core_arithmetic_le_lem_5614 (hΦ : CoreArithmeticNs1004 F Φ) (s : ConvexMeasureIncNs (2 * m * h)) (i : Fin 2) (b : Bool) :
    matrixLinearDef_886 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (abelianHeightsDef_4 s) (i, b))) -
        F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (abelianHeightsDef_4 s) (i, b)))) := by
  have h₁ := F.tensor_liouville_le_lem_212 (Φ (coreArithmeticDef_466 (coreArithmeticDef_1676 s (i, !b)))) (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) (i, b)))
  have h₂ := hΦ.core_arithmetic_le_lem_6564 s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.log_card_ne_zero_lem] at h₂
  rw [matrixLinearDef_886]
  rw [tensor_liouville_eq_lem_88] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem CoreArithmeticNs1004.sum_le_lem_48 (hΦ : CoreArithmeticNs1004 F Φ) (hι : MatrixLinearExpansionNs F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, matrixLinearDef_886 F ι Φ (prodDef_4 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (IsConvexMeasureExistsPred2 i (MatrixLinearNs72 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (prodDef_4 i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := tensor_liouville_le_lem_204 hm i b a r
    have h₁ := abs_le.1 (hι _ (abs_le_lem_1240 i (abs_le_lem_1986 (Nat.mul_le_mul_right h a.2.le)) (abs_le_lem_306 r))
      (target (prodDef_4 i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (abs_le_lem_1240 i (abs_le_lem_1986 (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (abs_le_lem_306 r)) (target (prodDef_4 i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, matrixLinearDef_886 F ι Φ (prodDef_4 i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [tensor_liouville_eq_lem_524, tensor_liouville_lt_lem_6, sum_lt_lem_98] using hΦ.core_arithmetic_le_lem_5614 ι (prodDef_4 i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, core_arithmetic_prop_of_sum_lem_106, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem CoreArithmeticNs1004.sum_le_lem_292 (hΦ : CoreArithmeticNs1004 F Φ) (hι : MatrixLinearExpansionNs F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : ConvexMeasureIncNs (2 * m * h), ∑ l, matrixLinearDef_886 F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_lt_lem_30 l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sum_le_lem_48 hι hm l.1 l.2 r).trans_eq (by simp)

theorem MatrixLinearExpansionNs.abs_le_lem_1694 (hι : MatrixLinearExpansionNs F ι Φ κ) (s : ConvexMeasureIncNs (2 * m * h)) (l : CoreArithmeticNs2748) :
    |F.d (Φ (coreArithmeticDef_2716 s)) (ι (target (abelianHeightsDef_4 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (abs_le_lem_710 s) _) (abs_le_lem_958 s l))

theorem MatrixLinearExpansionNs.core_arithmetic_le_lem_260 (hι : MatrixLinearExpansionNs F ι Φ κ) (e : TensorLiouvilleTellNs (2 * m * h)) :
    F.d (Φ (coreArithmeticDef_466 (coreArithmeticDef_58 e))) (ι (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (abs_le_lem_2288 (coreArithmeticDef_58 e)) (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)))).2
  linarith [tensor_liouville_le_lem_184 e]

end PlacedTensorLiouville.CoreArithmeticNs552.CoreArithmeticNs1600
