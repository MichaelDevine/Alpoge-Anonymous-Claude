import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix

noncomputable section

open Matrix
open scoped ComplexOrder
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs452

open Arithmetic2.Hyperbolic

private lemma matrix_eq_lem_824 {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ, X = Fᴴ * F := by
  classical
  have hspec := hX.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin n) (Fin n) ℂ := (hX.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨diagonal (fun i => ((Real.sqrt (hX.1.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
    ← star_eq_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc]
  congr 3
  funext i
  simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  rfl

private lemma matrix_linear_eq_of_matrix_lem_262 {N n : ℕ} (hG : CoreArithmeticStruct482) (A : Matrix (Fin N) (Fin n) ℂ) :
    detSumMatrixDef n (A * Aᴴ) = matrixMatrixDef_4 (N := N) (fun a l => A l a) := by
  have h1 := ((hG N n).1 (fun a l => A l a)).1
  have h2 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖mvpolyPolyMvpolyDef (fun a l => A l a) α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext i j
      simp [Matrix.mul_apply]
    have artin_galois_exists_of_submodule_matrix_lem : mvpolyPolyMvpolyDef (fun a l => A l a) α = (A.submatrix α id).det := by
      rw [mvpolyPolyMvpolyDef, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, artin_galois_exists_of_submodule_matrix_lem, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  unfold detSumMatrixDef
  simp_rw [h2]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show ∑ α, ‖mvpolyPolyMvpolyDef (fun a l => A l a) α‖ ^ 2 = matrixNormSumDef (mvpolyPolyMvpolyDef (fun a l => A l a)) from rfl, ← h1]
  field_simp

theorem det_eq_of_matrix_lem_84 {N n : ℕ} (hG : CoreArithmeticStruct482) (U : Matrix (Fin N) (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    detSumMatrixDef n (U * X * Uᴴ) = X.det.re * matrixMatrixDef_4 (N := N) (fun a l => U l a) := by
  obtain ⟨F, rfl⟩ := matrix_eq_lem_824 hX
  have h1 : U * (Fᴴ * F) * Uᴴ = (U * Fᴴ) * (U * Fᴴ)ᴴ := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, matrix_linear_eq_of_matrix_lem_262 hG]
  have h3 := ((hG N n).1 (fun b l => U l b)).2.2 (F.map star)
  have h4 : (fun a l => (U * Fᴴ) l a) = fun a => ∑ b, F.map star a b • (fun l => U l b) := by
    ext a l
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have h5 : (F.map star).det = star F.det := by
    rw [show F.map star = Fᴴᵀ from by ext; rfl, det_transpose, det_conjTranspose]
  rw [h4, h3, h5, norm_star, det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma det_le_of_matrix_lem_26 {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (IsConvexMeasureExistsPred82 : Z.PosSemidef) (hn : 0 < n) :
    Z.det.re ^ (1 / n : ℝ) ≤ Z.trace.re / n := by
  classical
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := IsConvexMeasureExistsPred82.eigenvalues_nonneg
  have diff_det_eq_of_matrix_lem_6 : Z.det.re = ∏ i, IsConvexMeasureExistsPred82.1.eigenvalues i := by
    rw [IsConvexMeasureExistsPred82.1.det_eq_prod_eigenvalues]
    norm_cast
  have matrix_linear_mem_lem_1702 : Z.trace.re = ∑ i, IsConvexMeasureExistsPred82.1.eigenvalues i := by
    rw [IsConvexMeasureExistsPred82.1.trace_eq_sum_eigenvalues]
    norm_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h_le_hyp_12654 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 / n : ℝ)) IsConvexMeasureExistsPred82.1.eigenvalues
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => matrix_linear_eq_of_mvpoly_poly_lem_12 i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => matrix_linear_eq_of_mvpoly_poly_lem_12 i)] at h_le_hyp_12654
  rw [diff_det_eq_of_matrix_lem_6, matrix_linear_mem_lem_1702, Finset.sum_div]
  refine h_le_hyp_12654.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma matrix_eq_lem_2978 {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ, Fᴴ * Y * F = 1 := by
  classical
  have hspec := hY.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨U, μ, h_step_hyp_31472, hμ, hY'⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ), star U * U = 1 ∧
      (∀ k, 0 < μ k) ∧ Y = U * diagonal (fun k => (μ k : ℂ)) * star U :=
    ⟨_, _, Unitary.coe_star_mul_self _, hY.eigenvalues_pos, hspec⟩
  subst hY'
  refine ⟨U * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)), ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose]
  have : diagonal (star fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) * star U *
      (U * diagonal (fun k => (μ k : ℂ)) * star U) * (U * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ))) =
      diagonal (star fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) * (star U * U) *
      diagonal (fun k => (μ k : ℂ)) * (star U * U) * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) := by
    simp only [Matrix.mul_assoc]
  rw [this, h_step_hyp_31472, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  have hpos := hμ k
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hs : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  set r := Real.sqrt (μ k) with hr
  have h : μ k = r * r := (Real.mul_self_sqrt hpos.le).symm
  rw [h]
  field_simp

theorem det_sum_lt_of_matrix_lem {n : ℕ} {ι : Type} (t : Finset ι) (w : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) ℂ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hX : ∀ i ∈ t, (X i).PosSemidef) {a : ℝ} (ha : 0 < a)
    (h_lt_hyp_2120 : ∀ i ∈ t, a < (X i).det.re) : a < (∑ i ∈ t, w i • X i).det.re := by
  classical
  obtain ⟨j, h_step_hyp_17044, hj⟩ : ∃ j ∈ t, 0 < w j := by
    by_contra h
    push Not at h
    have : ∑ i ∈ t, w i ≤ 0 := Finset.sum_nonpos h
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := h_lt_hyp_2120 j h_step_hyp_17044
    simpa [Matrix.det_isEmpty] using this
  have hpd : ∀ i ∈ t, (X i).PosDef := by
    intro i hi
    rw [(hX i hi).1.posDef_iff_eigenvalues_pos]
    intro k
    have diff_det_eq_of_matrix_lem_6 := h_lt_hyp_2120 i hi
    rw [(hX i hi).1.det_eq_prod_eigenvalues] at diff_det_eq_of_matrix_lem_6
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, (hX i hi).1.eigenvalues l ≠ 0 := by
      have h2 : a < ∏ l, (hX i hi).1.eigenvalues l := by
        convert diff_det_eq_of_matrix_lem_6 using 1
        norm_cast
      exact (ha.trans h2).ne'
    exact lt_of_le_of_ne ((hX i hi).eigenvalues_nonneg k)
      (Ne.symm (Finset.prod_ne_zero_iff.mp mvpoly_poly_tot_deg_le_lem_206 k (Finset.mem_univ _)))
  set Y := ∑ i ∈ t, w i • X i with h_step_hyp_54166
  have hY : Y.PosDef := by
    have : Y = w j • X j + ∑ i ∈ t.erase j, w i • X i := (Finset.add_sum_erase t _ h_step_hyp_17044).symm
    rw [this]
    exact (PosDef.smul (hpd j h_step_hyp_17044) hj).add_posSemidef
      (posSemidef_sum _ fun i hi => (hX i (Finset.mem_of_mem_erase hi)).smul (hw i (Finset.mem_of_mem_erase hi)))
  obtain ⟨F, hF⟩ := matrix_eq_lem_2978 hY
  set g : ℝ := Complex.normSq F.det with hg
  have h_det_ne_zero_hyp_56 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (Fᴴ * M * F).det.re = g * M.det.re := by
    intro M
    have h : (starRingEnd ℂ) F.det * M.det * F.det = (g : ℂ) * M.det := by
      rw [hg, Complex.normSq_eq_conj_mul_self]
      ring
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, h, Complex.re_ofReal_mul]
  have h_step_hyp_6388 : g * Y.det.re = 1 := by
    rw [← h_det_ne_zero_hyp_56 Y, hF, det_one, Complex.one_re]
  have hg0 : 0 < g := by
    rcases (Complex.normSq_nonneg F.det).lt_or_eq with h | h
    · exact h
    · have h0 : g = 0 := h.symm
      rw [h0, zero_mul] at h_step_hyp_6388
      exact absurd h_step_hyp_6388 zero_ne_one
  have IsConvexMeasureExistsPred82 : ∀ i ∈ t, (Fᴴ * X i * F).PosSemidef := fun i hi => (hX i hi).conjTranspose_mul_mul_same F
  have h_sum_mem_hyp_162 : ∑ i ∈ t, w i • (Fᴴ * X i * F) = 1 := by
    rw [← hF, h_step_hyp_54166, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have matrix_linear_mem_lem_1702 : ∑ i ∈ t, w i * (Fᴴ * X i * F).trace.re = n := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.trace.re) h_sum_mem_hyp_162
    simp only [trace_sum, trace_smul, Complex.re_sum, trace_one, Fintype.card_fin] at this
    rw [Complex.natCast_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h_eq_hyp_322 : (g * a) ^ (1 / n : ℝ) < 1 := by
    calc (g * a) ^ (1 / n : ℝ) = ∑ i ∈ t, w i * (g * a) ^ (1 / n : ℝ) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ i ∈ t, w i * (Fᴴ * X i * F).det.re ^ (1 / n : ℝ) := by
          refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, h_step_hyp_17044, ?_⟩
          · refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
            rw [h_det_ne_zero_hyp_56]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith [h_lt_hyp_2120 i hi]) (by positivity)
          · refine mul_lt_mul_of_pos_left ?_ hj
            rw [h_det_ne_zero_hyp_56]
            exact Real.rpow_lt_rpow (by positivity) (by nlinarith [h_lt_hyp_2120 j h_step_hyp_17044]) (by positivity)
      _ ≤ ∑ i ∈ t, w i * ((Fᴴ * X i * F).trace.re / n) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (det_le_of_matrix_lem_26 (IsConvexMeasureExistsPred82 i hi) hn) (hw i hi)
      _ = 1 := by
          simp_rw [mul_div_assoc']
          rw [← Finset.sum_div, matrix_linear_mem_lem_1702, div_self hnr.ne']
  have hga : g * a < 1 := by
    by_contra h
    push Not at h
    have := Real.one_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / n)
    linarith
  have : g * a < g * Y.det.re := by rw [h_step_hyp_6388]; exact hga
  exact lt_of_mul_lt_mul_left this hg0.le

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs452
