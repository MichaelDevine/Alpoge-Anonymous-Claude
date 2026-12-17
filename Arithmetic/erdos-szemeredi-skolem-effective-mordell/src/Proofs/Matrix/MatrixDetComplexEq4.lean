module
public import Proofs.Matrix.MatrixDetComplexDefs
public import Proofs.Matrix.MatrixDetRingHomEq10
public import Proofs.Matrix.MatrixComplexNorm11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex aux_sym_5167.AuxStruct51

private theorem complex_eq_of_matrix_lem_75 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = matrixDef_81 U (τ.map Complex.im) := by
  ext i j
  simp [matrixDef_81, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_eq_of_matrix_lem_11 {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (matrixDef_81 U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [matrixDef_81, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem matrix_complex_eq_lem_33 {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem of_matrix_sum_lem {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {aux_sym_2291 : ℝ} (h_step_15598 : 0 < aux_sym_2291)
    (aux_sym_5952 : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, AuxNs4699 Y →
      (∀ x : Fin (g + 1) → ℝ, aux_sym_2291 * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → aux_sym_2291 * Y i i ≤ Y j j) ∧ ∀ i j, aux_sym_2291 * |Y i j| ≤ Y i i) :
    AuxNs4809 (g + 1) M (aux_sym_2291 / 2) := by
  intro τ hτ
  have hbdd := AuxNs4120.det_complex_of_matrix_lem_9 (M := M) hτ
  have aux_sym_8036 : (Set.range fun Γ : AuxNs4120 (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, AuxNs4120.aux_sym_169 (g + 1) M, rfl⟩
  have hpos : 0 < (((AuxNs4120.aux_sym_169 (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup aux_sym_8036 (half_lt_self hs)
  have h_step_13602 : AuxNs1421 (Γ₀.act τ) := Γ₀.of_matrix_complex_lem_58 hτ
  obtain ⟨U, hU, h_step_9611⟩ := matrix_det_exists_lem_2 h_step_13602.2
  obtain ⟨Γ₁', h_step_22972⟩ := complex_eq_of_matrix_det_lem_2 hM h4 hU
  have hτ₁ : AuxNs1421 ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).of_matrix_complex_lem_58 hτ
  have h_step_1081 : ((Γ₁'.comp Γ₀).act τ).map Complex.im = matrixDef_81 U ((Γ₀.act τ).map Complex.im) := by
    rw [AuxNs4120.aux_eq_lem_6352, h_step_22972 _ h_step_13602, complex_eq_of_matrix_lem_75]
  obtain ⟨h_step_44665, h_step_23537⟩ := matrix_complex_eq_lem_44 (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have h_step_33715 : ((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [AuxNs4120.aux_eq_lem_6352, h_step_23537 _ hτ₁]
  have hτ₂ : AuxNs1421 ((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) := (h_step_44665.comp (Γ₁'.comp Γ₀)).of_matrix_complex_lem_58 hτ
  have h_step_2773 : ((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = matrixDef_81 U ((Γ₀.act τ).map Complex.im) := by
    rw [h_step_33715, matrix_complex_eq_lem_33, h_step_1081]
  have h_step_15181 : sSup (Set.range fun Γ : AuxNs4120 (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [h_step_2773, det_eq_of_matrix_lem_11 hU]
    exact h₀
  have aux_sym_8919 : |(((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [h_step_33715]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := aux_sym_5952 _ (h_step_2773 ▸ h_step_9611)
  by_cases h_step_6520 : 1 / 2 ≤ (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(h_step_44665.comp (Γ₁'.comp Γ₀)).toAuxStruct158, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self h_step_15598.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at h_step_6520
    obtain ⟨h_step_42516, h_step_43282⟩ := det_complex_eq_lem_8 (g := g) hM h4
    have h3 := (h_step_43282 _ hτ₂).2
    have hle : ((h_step_42516.act ((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : AuxNs4120 (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨h_step_42516.comp (h_step_44665.comp (Γ₁'.comp Γ₀)), rfl⟩
    have aux_sym_6739 : 0 < (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h_step_32956 := abs_le.mp aux_sym_8919
    have hlt : ‖((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((h_step_42516.act ((h_step_44665.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem aux_lem_14950 (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : AuxNs4809 g M (1 / auxDef_8725 g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨AuxStruct158.aux_sym_169 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (auxDef_8725 (g + 1) : ℝ) = 2 * auxDef_2541 (g + 1) := by
      have h : auxDef_8725 (g + 1) = 2 * auxDef_2541 (g + 1) := by
        simp only [auxDef_8725, auxDef_2541]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / auxDef_8725 (g + 1) = 1 / auxDef_2541 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact of_matrix_sum_lem hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (aux_lt_lem_495 _)))
      fun _ aux_sym_5952 => aux_sym_5952.sum_le_of_matrix_lem_33

theorem aux_lem_30564 : auxDef_358 := fun g =>
  ⟨1 / auxDef_8725 g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold auxDef_8725; positivity)),
    fun _ hM h4 => aux_lem_14950 g hM h4⟩

end aux_sym_5167.aux_sym_6953
