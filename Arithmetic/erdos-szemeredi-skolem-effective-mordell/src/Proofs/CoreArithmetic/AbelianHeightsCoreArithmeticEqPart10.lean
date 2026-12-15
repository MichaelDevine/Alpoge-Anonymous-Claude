module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs2416
public import Proofs.MatrixLinear.PolynomialRingsNs260SumEqMatrix
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Arithmetic2.PolynomialRingsNs260

private theorem core_arithmetic_eq_of_matrix_lem_700 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = matrixMatrixDef_88 U (τ.map Complex.im) := by
  ext i j
  simp [matrixMatrixDef_88, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_eq_of_matrix_lem_50 {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (matrixMatrixDef_88 U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [matrixMatrixDef_88, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem matrix_eq_lem_1856 {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem core_arithmetic_prop_of_matrix_abs_lem {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {linearRecurrenceDef_38 : ℝ} (h_step_hyp_17692 : 0 < linearRecurrenceDef_38)
    (matrix_eq_zero_lem_168 : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, MatrixLinearNs1880 Y →
      (∀ x : Fin (g + 1) → ℝ, linearRecurrenceDef_38 * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → linearRecurrenceDef_38 * Y i i ≤ Y j j) ∧ ∀ i j, linearRecurrenceDef_38 * |Y i j| ≤ Y i i) :
    CoreArithmeticNs2814 (g + 1) M (linearRecurrenceDef_38 / 2) := by
  intro τ hτ
  have hbdd := CoreArithmeticNs2416.det_eq_of_matrix_lem_128 (M := M) hτ
  have coeff_ne_zero_of_val_lem : (Set.range fun Γ : CoreArithmeticNs2416 (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, CoreArithmeticNs2416.core_arithmetic_eq_lem_114 (g + 1) M, rfl⟩
  have hpos : 0 < (((CoreArithmeticNs2416.core_arithmetic_eq_lem_114 (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup coeff_ne_zero_of_val_lem (half_lt_self hs)
  have h_step_hyp_15398 : Siegel (Γ₀.act τ) := Γ₀.matrix_linear_prop_of_matrix_lem_144 hτ
  obtain ⟨U, hU, h_le_hyp_2596⟩ := matrix_det_prop_lem h_step_hyp_15398.2
  obtain ⟨Γ₁', h_eq_hyp_4070⟩ := core_arithmetic_eq_of_matrix_det_lem_6 hM h4 hU
  have hτ₁ : Siegel ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).matrix_linear_prop_of_matrix_lem_144 hτ
  have h_eq_hyp_166 : ((Γ₁'.comp Γ₀).act τ).map Complex.im = matrixMatrixDef_88 U ((Γ₀.act τ).map Complex.im) := by
    rw [CoreArithmeticNs2416.matrix_linear_eq_lem_5340, h_eq_hyp_4070 _ h_step_hyp_15398, core_arithmetic_eq_of_matrix_lem_700]
  obtain ⟨h_step_hyp_50474, h_eq_hyp_4158⟩ := matrix_eq_lem_2558 (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have h_eq_hyp_5866 : ((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [CoreArithmeticNs2416.matrix_linear_eq_lem_5340, h_eq_hyp_4158 _ hτ₁]
  have hτ₂ : Siegel ((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) := (h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).matrix_linear_prop_of_matrix_lem_144 hτ
  have h_eq_hyp_428 : ((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = matrixMatrixDef_88 U ((Γ₀.act τ).map Complex.im) := by
    rw [h_eq_hyp_5866, matrix_eq_lem_1856, h_eq_hyp_166]
  have h_step_hyp_17202 : sSup (Set.range fun Γ : CoreArithmeticNs2416 (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [h_eq_hyp_428, det_eq_of_matrix_lem_50 hU]
    exact h₀
  have core_arithmetic_eq_of_has_deriv_lem_2 : |(((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [h_eq_hyp_5866]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := matrix_eq_zero_lem_168 _ (h_eq_hyp_428 ▸ h_le_hyp_2596)
  by_cases h_le_hyp_1738 : 1 / 2 ≤ (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).toMatrixLinearNs1210, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self h_step_hyp_17692.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at h_le_hyp_1738
    obtain ⟨h_step_hyp_48056, h_step_hyp_48914⟩ := det_norm_eq_lem_10 (g := g) hM h4
    have h3 := (h_step_hyp_48914 _ hτ₂).2
    have hle : ((h_step_hyp_48056.act ((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : CoreArithmeticNs2416 (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨h_step_hyp_48056.comp (h_step_hyp_50474.comp (Γ₁'.comp Γ₀)), rfl⟩
    have core_arithmetic_eq_of_has_deriv_lem : 0 < (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h_eq_hyp_5738 := abs_le.mp core_arithmetic_eq_of_has_deriv_lem_2
    have hlt : ‖((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((h_step_hyp_48056.act ((h_step_hyp_50474.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem abs_eq_lem_700 (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : CoreArithmeticNs2814 g M (1 / combinatoricsGraphDef_442 g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨MatrixLinearNs1210.core_arithmetic_eq_lem_114 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (combinatoricsGraphDef_442 (g + 1) : ℝ) = 2 * IsMatrixLinearLtPred12 (g + 1) := by
      have h : combinatoricsGraphDef_442 (g + 1) = 2 * IsMatrixLinearLtPred12 (g + 1) := by
        simp only [combinatoricsGraphDef_442, IsMatrixLinearLtPred12]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / combinatoricsGraphDef_442 (g + 1) = 1 / IsMatrixLinearLtPred12 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact core_arithmetic_prop_of_matrix_abs_lem hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (matrix_abs_sum_le_lem_2 _)))
      fun _ matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168.abs_sum_le_of_matrix_lem_22

theorem core_arithmetic_eq_lem_23646 : IsMatrixLinearExistsPred10 := fun g =>
  ⟨1 / combinatoricsGraphDef_442 g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold combinatoricsGraphDef_442; positivity)),
    fun _ hM h4 => abs_eq_lem_700 g hM h4⟩

end Arithmetic2.AbelianHeights
