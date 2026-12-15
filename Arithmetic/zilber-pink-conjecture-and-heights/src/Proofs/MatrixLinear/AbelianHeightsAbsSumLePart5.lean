module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd
public import Proofs.CoreArithmetic.CoreArithmeticNs1410SumLePred18

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Arithmetic2.AbelianHeights.CoreArithmeticNs1410

variable {g : ℕ}

private theorem abs_sum_le_of_matrix_lem_4 {c : ℝ} (hc : 0 < c) (Z : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (IsConvexMeasureExistsPred82 : ∀ i l, c * |Z i l| ≤ d i) (m k : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    c * |matrixDef_158 m ⬝ᵥ Z *ᵥ matrixDef_158 k| ≤ g * ∑ i, |(m i : ℝ)| * d i := by
  have inner : ∀ i, c * |∑ l, Z i l * (k l : ℝ)| ≤ g * d i := by
    intro i
    calc c * |∑ l, Z i l * (k l : ℝ)| ≤ c * ∑ l, |Z i l * (k l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
      _ = ∑ l, c * |Z i l| * |(k l : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [abs_mul]; ring
      _ ≤ ∑ _l : Fin g, d i := Finset.sum_le_sum fun l _ =>
          (mul_le_of_le_one_right (by positivity) (hk l)).trans (IsConvexMeasureExistsPred82 i l)
      _ = g * d i := by simp
  simp only [dotProduct, mulVec, matrixDef_158]
  calc c * |∑ i, (m i : ℝ) * ∑ l, Z i l * (k l : ℝ)|
      ≤ c * ∑ i, |(m i : ℝ) * ∑ l, Z i l * (k l : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ = ∑ i, |(m i : ℝ)| * (c * |∑ l, Z i l * (k l : ℝ)|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ i, |(m i : ℝ)| * (g * d i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (abs_nonneg _)
    _ = g * ∑ i, |(m i : ℝ)| * d i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem matrix_linear_le_of_matrix_abs_lem_4 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsMatrixAbsSumLePred c τ) {M : ℕ} (h_ne_zero_hyp_806 : 4 * g ≤ M * c ^ 2) (m k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    M ^ 2 * c ^ 2 * IsSumLePred18 m / 2 ≤ matrixDef_158 (k + (M : ℤ) • m) ⬝ᵥ τ.map Complex.im *ᵥ
      matrixDef_158 (k + (M : ℤ) • m) - matrixDef_158 k ⬝ᵥ τ.map Complex.im *ᵥ matrixDef_158 k := by
  set Y := τ.map Complex.im with hY
  have core_arithmetic_eq_lem_15176 : matrixDef_158 (k + (M : ℤ) • m) = matrixDef_158 k + (M : ℝ) • matrixDef_158 m := by
    funext j; simp [matrixDef_158]
  have matrix_linear_eq_lem_5150 : matrixDef_158 (k + (M : ℤ) • m) ⬝ᵥ Y *ᵥ matrixDef_158 (k + (M : ℤ) • m) - matrixDef_158 k ⬝ᵥ Y *ᵥ matrixDef_158 k =
      M * (matrixDef_158 m ⬝ᵥ Yᵀ *ᵥ matrixDef_158 k) + M * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 k) +
        M ^ 2 * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 m) := by
    have hX1 : matrixDef_158 k ⬝ᵥ Y *ᵥ matrixDef_158 m = matrixDef_158 m ⬝ᵥ Yᵀ *ᵥ matrixDef_158 k := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [core_arithmetic_eq_lem_15176]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hX1]
    ring
  have core_arithmetic_exists_lem_828 : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (h.1 i)
  have hb1 := abs_sum_le_of_matrix_lem_4 hc Yᵀ (fun i => (τ i i).im)
    (fun i l => by simpa [hY, abs_sub_comm] using (h.2.1 l i).trans (min_le_right _ _)) m k hk
  have hb2 := abs_sum_le_of_matrix_lem_4 hc Y (fun i => (τ i i).im)
    (fun i l => by simpa [hY] using (h.2.1 i l).trans (min_le_left _ _)) m k hk
  set T := ∑ i, (τ i i).im * matrixDef_158 m i ^ 2 with hT
  have hT' : ∑ i, |(m i : ℝ)| * (τ i i).im ≤ T := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : |(m i : ℝ)| ≤ matrixDef_158 m i ^ 2 := by
      simp only [matrixDef_158]
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        rw [← sq_abs]; nlinarith
    nlinarith [core_arithmetic_exists_lem_828 i]
  have hQ : c * T ≤ matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 m := h.2.2.1 (matrixDef_158 m)
  have hTS : c * IsSumLePred18 m ≤ T := by
    rw [hT, IsSumLePred18, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [matrixDef_158]
    nlinarith [h.1 i, sq_nonneg (m i : ℝ)]
  have val_fld_2864 : 0 ≤ T := le_trans (mul_nonneg hc.le (exp_le_lem_416 m)) hTS
  rw [matrix_linear_eq_lem_5150]
  have prop_fld_1538 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 := abs_le.1 (show |matrixDef_158 m ⬝ᵥ Yᵀ *ᵥ matrixDef_158 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb1.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have e2 := abs_le.1 (show |matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb2.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have key : M ^ 2 * c ^ 3 * IsSumLePred18 m / 2 ≤ c * (M * (matrixDef_158 m ⬝ᵥ Yᵀ *ᵥ matrixDef_158 k) +
      M * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 k) + M ^ 2 * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 m)) := by
    have f1 : c * (M * (matrixDef_158 m ⬝ᵥ Yᵀ *ᵥ matrixDef_158 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e1.1 (mul_nonneg hc.le prop_fld_1538)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f2 : c * (M * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e2.1 (mul_nonneg hc.le prop_fld_1538)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have linear_recurrence_eq_lem_228 : c * (M ^ 2 * (matrixDef_158 m ⬝ᵥ Y *ᵥ matrixDef_158 m)) ≥ M ^ 2 * c * (c * T) := by
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg hc.le (sq_nonneg (M : ℝ)))
      linarith
    have linear_recurrence_eq_lem_836 : 2 * (M * g * T) ≤ M ^ 2 * c ^ 2 * T / 2 := by
      have := mul_le_mul_of_nonneg_right h_ne_zero_hyp_806 (mul_nonneg prop_fld_1538 val_fld_2864)
      nlinarith
    have linear_recurrence_eq_lem_360 : M ^ 2 * c ^ 3 * IsSumLePred18 m ≤ M ^ 2 * c ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left hTS (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg c))
      nlinarith
    nlinarith
  rw [show M ^ 2 * c ^ 3 * IsSumLePred18 m / 2 = c * (M ^ 2 * c ^ 2 * IsSumLePred18 m / 2) by ring] at key
  exact le_of_mul_le_mul_left key hc

private theorem exp_le_lem_30 {a : ℝ} (ha : 0 < a) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S) :
    M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S))) ≤
      2 * Real.exp a / (a ^ 2 * M ^ 2) * (S * Real.exp (-(a * S))) := by
  have h1 : Real.exp (-(a * (M ^ 2 * S))) ≤
      Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (M ^ 2 - 1) * (S - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have h2 : M ^ 2 * Real.exp (-(a * M ^ 2)) ≤ 2 / (a ^ 2 * M ^ 2) := by
    have hf := Real.pow_div_factorial_le_exp (a * M ^ 2) (by positivity) 2
    norm_num at hf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hS0 : 0 ≤ S * Real.exp (-(a * S)) := by positivity
  calc M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S)))
      ≤ M ^ 2 * S * (Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp a * (M ^ 2 * Real.exp (-(a * M ^ 2))) * (S * Real.exp (-(a * S))) := by ring
    _ ≤ Real.exp a * (2 / (a ^ 2 * M ^ 2)) * (S * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hS0
    _ = _ := by ring

private theorem inj_prop_of_mvpoly_poly_lem_10 {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) :
    Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
  intro m m' hm
  funext j
  have := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this

private theorem matrix_linear_le_lem_694 {m : Fin g → ℤ} (hm : m ≠ 0) : 1 ≤ IsSumLePred18 m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have := core_arithmetic_le_lem_4810 m j
  rw [← sq_abs] at this
  nlinarith

private theorem matrix_linear_le_of_abs_lem_14 {M : ℕ} (k m : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    IsSumLePred18 (k + (M : ℤ) • m) ≤ 2 * g + 2 * M ^ 2 * IsSumLePred18 m := by
  have h : ∀ j, (((k + (M : ℤ) • m) j : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2 := by
    intro j
    have core_arithmetic_eq_lem_1694 : ((k j : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hk j, abs_nonneg (k j : ℝ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith [sq_nonneg ((k j : ℝ) - M * m j)]
  calc IsSumLePred18 (k + (M : ℤ) • m) ≤ ∑ j : Fin g, (2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, IsSumLePred18]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem matrix_linear_eq_of_matrix_lem_1162 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsMatrixAbsSumLePred c τ) (C : ℂ) (t : Option (matrixDef_580 g)) :
    Summable fun n => IsMatrixLtPred44 t n * (matrixDef_62 τ n * C) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded
    (((exp_eq_lem_122 0 ha).add (exp_eq_lem_122 1 ha)).mul_right ‖C‖) fun n => ?_
  have hg : ‖matrixDef_62 τ n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * IsSumLePred18 n)) := by
    simpa [matrix_norm_eq_lem] using coeff_norm_le_of_poly_lem hc h (M := 1) 0 n
  rw [norm_mul, norm_mul]
  calc ‖IsMatrixLtPred44 t n‖ * (‖matrixDef_62 τ n‖ * ‖C‖)
      ≤ (1 + IsSumLePred18 n) * (Real.exp (-(Real.pi * c ^ 2 * IsSumLePred18 n)) * ‖C‖) :=
        mul_le_mul (norm_le_lem_704 t n) (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
          (by positivity) (by linarith [exp_le_lem_416 n])
    _ = _ := by ring

private theorem exp_prop_of_matrix_lem {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsMatrixAbsSumLePred c τ) {M : ℕ} (hM1 : 1 ≤ M) (h_ne_zero_hyp_806 : 4 * g ≤ M * c ^ 2) (k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) (t : Option (matrixDef_580 g)) :
    ‖matrixDef_678 M τ k t - IsMatrixLtPred44 t k‖ ≤ (2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) /
      ((Real.pi * c ^ 2 / 2) ^ 2 * M ^ 2)) *
        ∑' m : Fin g → ℤ, IsSumLePred18 m ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * IsSumLePred18 m)) := by
  set a := Real.pi * c ^ 2 / 2 with h_step_hyp_7092
  have ha : 0 < a := by positivity
  set C : ℂ := cexp (-(Real.pi * I * (coreArithmeticDef_1842 k ⬝ᵥ τ *ᵥ coreArithmeticDef_1842 k))) with hC
  have hsum : Summable fun m : Fin g → ℤ =>
      IsMatrixLtPred44 t (k + (M : ℤ) • m) * (matrixDef_62 τ (k + (M : ℤ) • m) * C) :=
    (matrix_linear_eq_of_matrix_lem_1162 hc h C t).comp_injective (inj_prop_of_mvpoly_poly_lem_10 (M := M) (by omega) k)
  have h_le_hyp_13224 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [matrixDef_678, ← hC, hsum.tsum_eq_add_tsum_ite 0]
  have h0 : matrixDef_62 τ k * C = 1 := by
    rw [matrixDef_62, hC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [smul_zero, add_zero, h0, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((exp_eq_lem_122 1 ha).hasSum.mul_left _) fun m => ?_
  split_ifs with hm
  · rw [norm_zero]
    have : 0 ≤ IsSumLePred18 m ^ 1 * Real.exp (-(a * IsSumLePred18 m)) := by
      have := exp_le_lem_416 m; positivity
    positivity
  · have hS := matrix_linear_le_lem_694 hm
    have hnorm : ‖matrixDef_62 τ (k + (M : ℤ) • m) * C‖ ≤ Real.exp (-(a * (M ^ 2 * IsSumLePred18 m))) := by
      rw [norm_mul, exp_norm_eq_of_matrix_lem, hC, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have core_arithmetic_eq_of_has_deriv_lem_2 : (-(Real.pi * I * (coreArithmeticDef_1842 k ⬝ᵥ τ *ᵥ coreArithmeticDef_1842 k))).re =
          Real.pi * (matrixDef_158 k ⬝ᵥ τ.map Complex.im *ᵥ matrixDef_158 k) := by
        rw [← core_arithmetic_eq_of_matrix_lem_378]; simp [Complex.mul_re]
      rw [core_arithmetic_eq_of_has_deriv_lem_2]
      have := matrix_linear_le_of_matrix_abs_lem_4 hc h h_ne_zero_hyp_806 m k hk
      rw [h_step_hyp_7092]
      nlinarith [Real.pi_pos]
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : ‖IsMatrixLtPred44 t (k + (M : ℤ) • m)‖ ≤ (2 * g + 3) * (M ^ 2 * IsSumLePred18 m) := by
      have h1 := norm_le_lem_704 t (k + (M : ℤ) • m)
      have h2 := matrix_linear_le_of_abs_lem_14 (M := M) k m hk
      have h3 : 1 ≤ (M : ℝ) ^ 2 * IsSumLePred18 m := by nlinarith
      have h4 : (0 : ℝ) ≤ g := g.cast_nonneg
      nlinarith
    rw [norm_mul]
    calc ‖IsMatrixLtPred44 t (k + (M : ℤ) • m)‖ * ‖matrixDef_62 τ (k + (M : ℤ) • m) * C‖
        ≤ (2 * g + 3) * (M ^ 2 * IsSumLePred18 m) * Real.exp (-(a * (M ^ 2 * IsSumLePred18 m))) :=
          mul_le_mul matrix_linear_eq_of_mvpoly_poly_lem_444 hnorm (norm_nonneg _) (by positivity)
      _ = (2 * g + 3) * ((M : ℝ) ^ 2 * IsSumLePred18 m * Real.exp (-(a * (M ^ 2 * IsSumLePred18 m)))) := by ring
      _ ≤ (2 * g + 3) *
            (2 * Real.exp a / (a ^ 2 * M ^ 2) * (IsSumLePred18 m * Real.exp (-(a * IsSumLePred18 m)))) :=
          mul_le_mul_of_nonneg_left (exp_le_lem_30 ha h_le_hyp_13224 hS) (by positivity)
      _ = _ := by ring

private def sumAbsDef (F : (Fin g → ℤ) → ℂ) : Option (matrixDef_580 g) → ℂ
  | none => F 0
  | some p => if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) - F 0 else
      F (Pi.single p.1.1 1 + Pi.single p.1.2 1) - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) +
        F 0

private theorem sum_eq_lem_2422 {β : Type} [Fintype β] (w : (Fin g → ℤ) → β → ℂ) (R : β → ℂ)
    (s : Option (matrixDef_580 g)) :
    ∑ b, sumAbsDef (fun k => w k b) s * R b = sumAbsDef (fun k => ∑ b, w k b * R b) s := by
  cases s with
  | none => rfl
  | some p =>
    simp only [sumAbsDef]
    split_ifs
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem norm_abs_le_lem_42 (i l : Fin g) : |((Pi.single i 1 : Fin g → ℤ) l : ℝ)| ≤ 1 := by
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem norm_le_of_abs_lem_46 (F G : (Fin g → ℤ) → ℂ) {ε : ℝ}
    (hFG : ∀ k : Fin g → ℤ, (∀ l, |(k l : ℝ)| ≤ 1) → ‖F k - G k‖ ≤ ε)
    (s : Option (matrixDef_580 g)) : ‖sumAbsDef F s - sumAbsDef G s‖ ≤ 4 * ε := by
  have h0 := hFG 0 (fun l => by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  cases s with
  | none => simp only [sumAbsDef]; linarith
  | some p =>
    have h1 := hFG _ (norm_abs_le_lem_42 p.1.1)
    simp only [sumAbsDef]
    split_ifs with hp
    · calc ‖F (Pi.single p.1.1 1) - F 0 - (G (Pi.single p.1.1 1) - G 0)‖
          = ‖(F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) - (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add h1 h0)
        _ ≤ 4 * ε := by linarith
    · have h2 := hFG _ (norm_abs_le_lem_42 p.1.2)
      have h3 := hFG (Pi.single p.1.1 1 + Pi.single p.1.2 1) fun l => by
        by_cases hl : l = p.1.1
        · subst hl; simp [hp]
        · by_cases hl' : l = p.1.2
          · subst hl'; simp [hl]
          · simp [hl, hl']
      set x : Fin g → ℤ := Pi.single p.1.1 1 + Pi.single p.1.2 1
      calc ‖F x - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) + F 0 -
            (G x - G (Pi.single p.1.1 1) - G (Pi.single p.1.2 1) + G 0)‖
          = ‖(F x - G x) - (F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) -
              (F (Pi.single p.1.2 1) - G (Pi.single p.1.2 1)) + (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε + ε + ε := by
            refine (norm_add_le _ _).trans (add_le_add ?_ h0)
            refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
            exact (norm_sub_le _ _).trans (add_le_add h3 h1)
        _ = 4 * ε := by ring

private theorem matrix_linear_eq_lem_6682 (s t : Option (matrixDef_580 g)) :
    sumAbsDef (fun k => IsMatrixLtPred44 t k) s = if s = t then 1 else 0 := by
  cases s with
  | none =>
    cases t with
    | none => simp [sumAbsDef, IsMatrixLtPred44]
    | some q => simp [sumAbsDef, IsMatrixLtPred44]
  | some p =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases t with
    | none =>
      simp only [sumAbsDef, IsMatrixLtPred44, Option.elim]
      split_ifs <;> simp_all
    | some q =>
      obtain ⟨⟨i', j'⟩, hij'⟩ := q
      simp only [sumAbsDef, IsMatrixLtPred44, Option.elim, Option.some.injEq, Subtype.mk.injEq,
        Prod.mk.injEq]
      by_cases h : i = j
      · subst h
        by_cases h1 : i' = i <;> by_cases h2 : j' = i <;>
          simp [h1, h2] <;> order
      · simp only [h, ite_false]
        have hlt : i < j := lt_of_le_of_ne hij h
        by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : i' = j <;>
          by_cases h4 : j' = i <;> simp [h1, h2, h3, h4, h, Ne.symm h] <;>
          order

private theorem matrix_det_ne_zero_lem_96 {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (R : β → ι → ℂ) (A : ι → β → ℂ)
    (h : (Matrix.of fun s t => ∑ b, A s b * R b t).det ≠ 0) :
    ∃ f : ι → β, (Matrix.of fun s t => R (f s) t).det ≠ 0 := by
  by_contra! hcon
  apply h
  have hrows : (Matrix.of fun s t => ∑ b, A s b * R b t) = fun s => ∑ b, A s b • R b := by
    funext s t
    simp [Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating (fun s => ∑ b, A s b • R b) = 0
  have h1 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
    (fun s b => A s b • R b)
  simp only [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_smul_univ
    (fun s => A s (r s)) (fun s => R (r s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  have h3 : Matrix.detRowAlternating (fun s => R (r s)) = 0 := hcon r
  rw [h2, h3, smul_zero]

theorem matrix_linear_prop_lem_790 :
    CoreArithmeticNs3868.IsMatrixLinearEqPred1088 := by
  intro g c hc M hM τ _ h_step_hyp_26672
  classical
  set a := Real.pi * c ^ 2 / 2 with h_step_hyp_7092
  have ha : 0 < a := by positivity
  set K := ∑' m : Fin g → ℤ, IsSumLePred18 m ^ 1 * Real.exp (-(a * IsSumLePred18 m)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun m => by have := exp_le_lem_416 m; positivity
  have h_step_hyp_32 : K = CoreArithmeticNs3868.expSumDef_6 g c := by
    simp only [hK, CoreArithmeticNs3868.expSumDef_6, pow_one, IsSumLePred18, h_step_hyp_7092]
  set D := (2 * g + 3) * (2 * Real.exp a / a ^ 2) * K with hD
  have hD0 : 0 ≤ D := by positivity
  set N := Fintype.card (Option (matrixDef_580 g)) with hN
  set M₁ := CoreArithmeticNs3868.expCardDef g c with h_step_hyp_1514
  have h_step_hyp_24042 : M₁ = ⌊4 * g / c ^ 2 + 4 * (N + 1) * D + 1⌋₊ + 1 := by
    rw [h_step_hyp_1514, CoreArithmeticNs3868.expCardDef, hD, h_step_hyp_32, h_step_hyp_7092, hN]
  have hM₁ : 4 * g / c ^ 2 + 4 * (N + 1) * D + 1 < (M₁ : ℝ) := by
    rw [h_step_hyp_24042]
    exact_mod_cast Nat.lt_floor_add_one _
  have hMr : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have matrix_linear_mem_lem_2216 : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h_eq_hyp_3928 : 0 ≤ 4 * ((N : ℝ) + 1) * D := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have prop_fld_1538 : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have h_ne_zero_hyp_806 : 4 * (g : ℝ) ≤ M * c ^ 2 := by
    have : 4 * (g : ℝ) / c ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set ε := D / M with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_step_hyp_8092 : 4 * ε * (N + 1) < 1 := by
    rw [hε, show 4 * (D / M) * (N + 1) = 4 * (N + 1) * D / M by ring, div_lt_one (by linarith)]
    linarith
  set A : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ :=
    Matrix.of fun s t => ∑ b, sumAbsDef (fun k => matrixDef_432 M τ k b) s * matrixDef_44 prop_fld_1538 τ b t
    with hA
  have hentry : ∀ s t, ‖A s t - (if s = t then 1 else 0)‖ ≤ 4 * ε := by
    intro s t
    rw [hA, Matrix.of_apply, sum_eq_lem_2422, ← matrix_linear_eq_lem_6682]
    refine norm_le_of_abs_lem_46 _ _ (fun k hk => ?_) s
    rw [sum_eq_of_matrix_lem_194 hc h_step_hyp_26672 prop_fld_1538]
    refine (exp_prop_of_matrix_lem hc h_step_hyp_26672 (by exact_mod_cast prop_fld_1538) h_ne_zero_hyp_806 k hk t).trans ?_
    have h_le_hyp_6800 : (M : ℝ) ≤ M ^ 2 := by nlinarith
    calc _ = D / (M : ℝ) ^ 2 := by
          simp only [hD, hK, h_step_hyp_7092]
          field_simp
      _ ≤ ε := div_le_div_of_nonneg_left hD0 (by positivity) h_le_hyp_6800
  have diff_det_eq_of_matrix_lem_6 : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun s => ?_
    have hoff : ∀ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ 4 * ε := by
      intro t ht
      have := hentry s t
      have coeff_ne_zero_of_val_lem : s ≠ t := (Finset.ne_of_mem_erase ht).symm
      simpa only [coeff_ne_zero_of_val_lem, ite_false, sub_zero] using this
    have hdiag : 1 - 4 * ε ≤ ‖A s s‖ := by
      have := hentry s s
      simp only [ite_true] at this
      have h2 := norm_sub_norm_le (1 : ℂ) (A s s)
      rw [norm_sub_rev] at this
      simp only [norm_one] at h2
      linarith
    calc ∑ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ ∑ _t ∈ Finset.univ.erase s, 4 * ε :=
          Finset.sum_le_sum hoff
      _ = (N - 1 : ℝ) * (4 * ε) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), nsmul_eq_mul,
            Finset.card_univ, ← hN]
          have : 1 ≤ N := Fintype.card_pos
          push_cast [this]
          ring
      _ < 1 - 4 * ε := by nlinarith
      _ ≤ ‖A s s‖ := hdiag
  obtain ⟨f, hf⟩ := matrix_det_ne_zero_lem_96 (fun b t => matrixDef_44 prop_fld_1538 τ b t)
    (fun s b => sumAbsDef (fun k => matrixDef_432 M τ k b) s) diff_det_eq_of_matrix_lem_6
  exact ⟨fun s => (IsCoreArithmeticLePred378 prop_fld_1538, f s), hf⟩

end Arithmetic2.AbelianHeights
