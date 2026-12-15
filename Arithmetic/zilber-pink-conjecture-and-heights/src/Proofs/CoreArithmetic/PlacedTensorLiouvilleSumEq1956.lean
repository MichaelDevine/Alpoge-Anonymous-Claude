module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart23
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904Part2
import Proofs.TensorLiouville.TensorLiouvilleNsTensorLiouville8Part2

@[expose] public section

open Finset Filter

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

theorem sum_eq_lem_1956 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have key : ∀ {n : ℕ} (B : Fin (n + 1) → Type) [∀ i, Fintype (B i)] (g : (∀ i, B i) → M),
      ∑ y, g y = ∑ a, ∑ y : ∀ i : Fin n, B i.succ, g (Fin.cons a y) := fun B _ g => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type]; rfl
  simp only [key, Fintype.sum_unique]
  rfl

variable {u : ℕ}

def sumDef_270 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) : ℤ :=
  ∑ h_ne_hyp_432, ∑ i₂₃, ∑ h_step_hyp_5196, ∑ h_step_hyp_31908, (t.table 0 (z (coreArithmeticDef_2904 0)) h_ne_hyp_432 h_step_hyp_5196 : ℤ) *
    (t.table 1 (z (coreArithmeticDef_2904 1)) h_ne_hyp_432 h_step_hyp_31908 : ℤ) *
    (t.table 2 (z (coreArithmeticDef_2904 2)) i₂₃ h_step_hyp_31908 : ℤ) * (t.table 3 (z (coreArithmeticDef_2904 3)) i₂₃ h_step_hyp_5196 : ℤ)

theorem tensor_liouville_eq_lem_684 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) :
    t.value_2 (fun v => z (coreArithmeticDef_2904 v)) = sumDef_270 t z / 2 ^ t.h := by
  simp [TensorLiouvilleNs158.value_2, sumDef_270]

theorem abs_le_lem_1844 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) :
    |(sumDef_270 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have h := ExpanderPlaquetteDuality.TensorLiouvilleNs.card_abs_le_lem_112 t.table fun v => z (coreArithmeticDef_2904 v)
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' t.hp] at h
  change |sumDef_270 t z| ≤ _ at h
  calc |(sumDef_270 t z : ℝ)| ≤ ((2 : ℝ) ^ u) ^ 2 := by exact_mod_cast h
    _ = 2 ^ (2 * u) := by ring

theorem tensor_liouville_eq_lem_506 (t : TensorLiouvilleNs158 u) : CoreArithmeticNs1646 (fun z => (sumDef_270 t z : ℚ))
    (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 coreArithmeticDef_2904
    ![fun x y => t.table 0 x (y 0) (y 2), fun x y => t.table 1 x (y 0) (y 3),
      fun x y => t.table 2 x (y 1) (y 3), fun x y => t.table 3 x (y 1) (y 2)] ?_ fun z => ?_
  · intro f x y y' h
    fin_cases f
    · simp [h 0 false (by decide), h 2 false (by decide)]
    · simp [h 0 true (by decide), h 3 false (by decide)]
    · simp [h 1 false (by decide), h 3 true (by decide)]
    · simp [h 1 true (by decide), h 2 true (by decide)]
  · simp only [sumDef_270, Fin.prod_univ_four, Int.cast_sum, Int.cast_mul]
    exact (sum_eq_lem_1956 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) fun a b c d =>
      ((t.table 0 (z (coreArithmeticDef_2904 0)) a c : ℤ) : ℚ) * ((t.table 1 (z (coreArithmeticDef_2904 1)) a d : ℤ) : ℚ) *
        ((t.table 2 (z (coreArithmeticDef_2904 2)) b d : ℤ) : ℚ) * ((t.table 3 (z (coreArithmeticDef_2904 3)) b c : ℤ) : ℚ)).symm

theorem abs_sum_le_lem_8 (z : CoreArithmeticNs2748 → Fin (2 ^ u)) :
    coreArithmeticDef_1280 _ z = tensorLiouvilleDef_154 u fun v => z (coreArithmeticDef_2904 v) := by
  unfold coreArithmeticDef_1280 tensorLiouvilleDef_154
  push_cast
  exact if_congr (by simp [Fin.forall_fin_two, coreArithmeticDef_2904, eq_comm]) rfl rfl

theorem abs_sum_le_lem_166 {T : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b := by
  refine (sum_le_sum fun z _ => h z).trans_eq ?_
  simp [pow_mul']

theorem sum_exists_lem_136 {J C₀ : ℕ} (hu : 2 ≤ u) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ u)
    (h : TensorLiouvilleNs160 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (t : Fin J → TensorLiouvilleNs158 u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (sumDef_270 (t j) z : ℚ)) ∧
        MatrixLinearNs30 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, IsConvexMeasureExistsPred82⟩ := h
  have h4 : (4 : ℝ) ≤ 2 ^ u := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hu]
  have one : ∀ n, (1 : ℝ) / 2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ c : ℝ, c ≤ 2 ^ u → 2 ^ (4 * u) * (c * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := fun c hc => by
    rw [show (2 : ℝ) ^ (8 * u) = 2 ^ (4 * u) * (2 ^ u * 2 ^ (3 * u)) by ring]; gcongr
  set D : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (sumDef_270 (t j) z : ℚ)
  set Z' := fun z : CoreArithmeticNs2748 → Fin (2 ^ u) => 2 * (Z fun v => z (coreArithmeticDef_2904 v) : ℚ)
  have key : ∀ z, |((D z : ℚ) : ℝ)| ≤ 2 * 2 ^ (3 * u) ∧
      |(((coreArithmeticDef_1280 (Fin (2 ^ u)) - D - Z') z : ℚ) : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) ∧
      |((Z' z : ℚ) : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    set x := fun v => z (coreArithmeticDef_2904 v)
    have hs : |∑ j, (t j).value_2 x| ≤ 2 ^ (3 * u) := by
      calc _ ≤ ∑ _j : Fin J, (2 : ℝ) ^ (2 * u) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum
            fun j _ => by
              rw [tensor_liouville_eq_lem_684, abs_div, abs_pow, abs_two]
              exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
                (abs_le_lem_1844 _ _)
        _ ≤ 2 ^ u * 2 ^ (2 * u) := by simp; gcongr
        _ = 2 ^ (3 * u) := by ring
    have hD : (D z : ℝ) = 2 * ∑ j, (t j).value_2 x := by
      simp [D, x, tensor_liouville_eq_lem_684, mul_sum, div_mul_eq_mul_div, mul_div_assoc']
    have h3 : (2 : ℝ) ≤ 2 ^ (3 * u) := le_self_pow₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ tensorLiouvilleDef_154 u x ∧ (tensorLiouvilleDef_154 u x : ℝ) ≤ 1 := by
      unfold tensorLiouvilleDef_154; split_ifs <;> norm_num
    obtain ⟨a₁, a₂⟩ := abs_le.1 (IsConvexMeasureExistsPred82 x)
    obtain ⟨b₁, b₂⟩ := abs_le.1 hs
    have := one ((C₀ + 5) * u)
    simp only [Pi.sub_apply, Z', abs_sum_le_lem_8, abs_le]
    push_cast [hD]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  refine ⟨![D, coreArithmeticDef_1280 _ - D - Z', Z'], t, rfl, ⟨?_, fun z => ⟨Z _, rfl⟩,
    (abs_sum_le_lem_166 fun z => (key z).2.1).trans ?_, one _, one_le_pow₀ (by norm_num),
    (abs_sum_le_lem_166 fun z => (key z).1).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 2 (by linarith)),
    (abs_sum_le_lem_166 fun z => (key z).2.2).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 4 h4)⟩⟩
  · show D + (coreArithmeticDef_1280 _ - D - Z') + Z' = coreArithmeticDef_1280 _
    abel
  · rw [show (2 : ℝ) ^ ((C₀ + 5) * u) = 2 ^ (C₀ * u) * 2 ^ (4 * u) * 2 ^ u by ring]
    have : (0 : ℝ) < 2 ^ (C₀ * u) := by positivity
    field_simp
    nlinarith

end CoreArithmeticNs552

end PlacedTensorLiouville
