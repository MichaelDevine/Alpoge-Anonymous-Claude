import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixComplexFinset
import Proofs.Matrix.MatrixZmodComplex2
import Proofs.Measure.MeasureMatrixComplexMem

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem matrix_complex_lem_45 (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem complex_le_lem_12 (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) : ∃ Ω' M, aux_sym_4990 Ω' ∧ aux_sym_5412 M ∧ aux_sym_8261 r Ω' = M (aux_sym_8261 r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := aux_eq_lem_8153 d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem complex_norm_ne_zero_lem_15 (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), aux_sym_4990 Ω' ∧ aux_sym_5412 M ∧ c ≠ 0 ∧
    aux_sym_8261 r Ω' = c • M (aux_sym_8261 r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), aux_sym_4990 Ω'' → aux_sym_5412 M' → c' ≠ 0 →
      aux_sym_8261 r Ω'' = c' • M' (aux_sym_8261 r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), aux_sym_4990 Ω' ∧ aux_sym_5412 M ∧ c ≠ 0 ∧
    aux_sym_8261 r Ω' = c • M (aux_sym_8261 r Ω) ∧ t = ‖aux_sym_8261 r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, aux_sym_5412.aux_sym_62, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have aux_sym_2926 : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' h_step_5013 e' => ?_⟩
  have h : sInf N ≤ ‖aux_sym_8261 r Ω''‖ := csInf_le aux_sym_2926 ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero h_step_5013 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), aux_sym_6687 Ω' ∧ aux_sym_5412 M ∧ c ≠ 0 ∧ aux_sym_8261 r Ω = c • M (aux_sym_8261 r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := complex_norm_ne_zero_lem_15 d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := aux_sym_8706 g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := eq_of_matrix_lem_679 d z s₁ u
    obtain ⟨h_step_14797, M₃, s₃, m₃, e₃, i₃, r₃⟩ := complex_le_lem_12 d z s₂
    obtain ⟨h_step_16522, c₄, M₄, s₄, m₄, n₄, h_step_33465, e₄⟩ := aux_lem_25809 d z s₃ i
    have := h h_step_16522 c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) h_step_33465 (by rw [e₄, e₃, e₂]; rfl)
    rw [← matrix_complex_lem_45, ← i₃, Matrix.map_apply]
    have p : 0 < (h_step_14797 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖h_step_14797 i i‖ ^ 2 = (h_step_14797 i i).re ^ 2 + (h_step_14797 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖h_step_14797 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := eq_of_matrix_lem_679 d z s₁ u
  obtain ⟨h_step_14797, M₃, s₃, m₃, e₃, i₃, r₃⟩ := complex_le_lem_12 d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).aux_decl_130 z
  refine ⟨h_step_14797, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, matrix_complex_lem_45]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (aux_sym_8261 r Ω)))) = aux_sym_8261 r Ω := congrArg (fun F : End ℂ _ => F (aux_sym_8261 r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end aux_sym_4240.K.aux_sym_2504

end
