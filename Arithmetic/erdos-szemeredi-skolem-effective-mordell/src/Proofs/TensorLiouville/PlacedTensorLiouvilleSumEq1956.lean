module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904

@[expose] public section

open Finset Filter

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

theorem sum_eq_lem_1956 {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def sumDef_270 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) : ℤ :=
  ∑ h_ne_hyp_432, ∑ i₂₃, ∑ h_step_hyp_5196, ∑ h_step_hyp_31908, (t.table 0 (z (coreArithmeticDef_2904 0)) h_ne_hyp_432 h_step_hyp_5196 : ℤ) * (t.table 1 (z (coreArithmeticDef_2904 1)) h_ne_hyp_432 h_step_hyp_31908 : ℤ) *
    (t.table 2 (z (coreArithmeticDef_2904 2)) i₂₃ h_step_hyp_31908 : ℤ) * (t.table 3 (z (coreArithmeticDef_2904 3)) i₂₃ h_step_hyp_5196 : ℤ)

theorem tensor_liouville_eq_lem_684 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) :
    t.value_2 (fun v => z (coreArithmeticDef_2904 v)) = sumDef_270 t z / 2 ^ t.h := by
  simp [TensorLiouvilleNs158.value_2, sumDef_270]

theorem abs_le_lem_1844 (t : TensorLiouvilleNs158 u) (z : CoreArithmeticNs2748 → Fin (2 ^ u)) : |(sumDef_270 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [sumDef_270, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem tensor_liouville_eq_lem_506 (t : TensorLiouvilleNs158 u) : CoreArithmeticNs1646 (fun z => (sumDef_270 t z : ℚ))
    (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 coreArithmeticDef_2904 (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [sumDef_270, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sum_eq_lem_1956 (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem abs_sum_le_lem_8 (z : CoreArithmeticNs2748 → Fin (2 ^ u)) : coreArithmeticDef_1280 _ z = tensorLiouvilleDef_154 u fun v => z (coreArithmeticDef_2904 v) := by
  rw [coreArithmeticDef_1280, tensorLiouvilleDef_154, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [coreArithmeticDef_2904, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem abs_sum_le_lem_166 {T : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem sum_exists_lem_136 {J C₀ : ℕ} (hu : 2 ≤ u) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ u)
    (h : TensorLiouvilleNs160 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (t : Fin J → TensorLiouvilleNs158 u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (sumDef_270 (t j) z : ℚ)) ∧
        MatrixLinearNs30 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, IsConvexMeasureExistsPred82⟩ := h
  set D : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (sumDef_270 (t j) z : ℚ) with hD
  set Z' : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (coreArithmeticDef_2904 v) with hZ'
  have h_step_hyp_43102 : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).value_2 fun v => z (coreArithmeticDef_2904 v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_liouville_eq_lem_684, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have matrix_linear_le_lem_796 : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((coreArithmeticDef_1280 (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := IsConvexMeasureExistsPred82 fun v => z (coreArithmeticDef_2904 v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, h_step_hyp_43102, hZ', abs_sum_le_lem_8]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have h_prod_le_hyp_10 : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).value_2 fun v => z (coreArithmeticDef_2904 v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [tensor_liouville_eq_lem_684, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (matrix_linear_le_lem_796 _)).trans (abs_le_lem_1844 _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [h_step_hyp_43102, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have h_prod_le_hyp_14 : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (h_prod_le_hyp_10 z)
    have h3 : |(coreArithmeticDef_1280 _ z : ℝ)| ≤ 1 := by
      unfold coreArithmeticDef_1280
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (matrix_linear_le_lem_796 _)
    have core_arithmetic_eq_lem_23628 : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h_dvd_hyp_98 : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, coreArithmeticDef_1280 _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (abs_sum_le_lem_166 hE).trans ?_,
    div_le_self zero_le_one (matrix_linear_le_lem_796 _), matrix_linear_le_lem_796 _, (abs_sum_le_lem_166 h_prod_le_hyp_10).trans (le_trans (by gcongr; norm_num) h_dvd_hyp_98),
    (abs_sum_le_lem_166 h_prod_le_hyp_14).trans h_dvd_hyp_98⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end CoreArithmeticNs552

end PlacedTensorLiouville
