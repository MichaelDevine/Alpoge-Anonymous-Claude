import Proofs.Matrix.MatrixComplexDeriv
import Proofs.Matrix.MatrixDetComplexEq34
import Proofs.Matrix.MatrixComplexExists
import Proofs.Matrix.MatrixTraceComplex

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem AuxNs393.AuxNs4634.norm_eq_of_matrix_complex_lem {W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}
    (hT : T.AuxNs4634 Ω W κ) (h : aux_sym_4990 Ω) (hM : M ≠ 0) (h₂ : Even M) (b : aux_sym_6119 (Fin g) M) :
    ∃ a : aux_sym_6119 (Fin g) M, ‖aux_sym_4578 Ω (aux_sym_283 a)‖ = ‖κ‖ * ‖aux_sym_4578 W (aux_sym_283 b)‖ := by
  have h1 : AuxNs56 2 (aux_sym_283 b - aux_decl_185 2 T.aux_sym_8482) (aux_sym_283 b) := AuxNs56.symm ⟨T.aux_sym_8482, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := aux_iff_lem_286.1 ((h1.aux_lem_32055 h₂ hM).trans (by simpa using aux_lem_21876 0 b))
  obtain ⟨l', hl'⟩ := T.fld_43 l
  have h2 : AuxNs56 M (T.map.symm (aux_sym_283 b - aux_decl_185 2 T.aux_sym_8482)) 0 :=
    aux_iff_lem_286.2 ⟨l', by rw [hl, aux_decl_185, aux_decl_185, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.aux_lem_27891 hM
  obtain ⟨η, hη, -, e⟩ := ha.complex_norm_eq_lem_9 aux_lem_27458
  have e' := congrArg norm (e Ω h none)
  rw [aux_eq_lem_12187 h.1, aux_eq_lem_12187 h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, aux_sym_79, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_eq_lem_93, one_mul]

private theorem aux_lem_19270 (h : aux_sym_4990 Ω) (i : Fin g) : ((matrixComplexDef_99 i Ω).map im).map ofReal =
    matrixComplexDef_161 i Ω * ((Ω.map im).map ofReal * (matrixComplexDef_161 i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (matrixComplexDef_161 i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    eq_of_matrix_complex_lem_48 i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (matrixComplexDef_161 i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := aux_ne_zero_lem_1000 h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [matrixComplexDef_99, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem det_norm_eq_lem (h : aux_sym_4990 Ω) (i : Fin g) :
    ((matrixComplexDef_99 i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (aux_lem_19270 h i)
  rw [det_mul, det_mul, det_conjTranspose, det_eq_of_matrix_complex_lem_18, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem det_complex_eq_of_matrix_lem_7 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem AuxNs57.aux_lem_57 {W : Matrix (Fin g) (Fin g) ℂ} (s : AuxNs57 Ω W) (h : aux_sym_4990 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : aux_sym_6119 (Fin g) M) : ∃ a : aux_sym_6119 (Fin g) M,
      ‖aux_sym_4578 W (aux_sym_283 b)‖ ^ 4 * (W.map im).det = ‖aux_sym_4578 Ω (aux_sym_283 a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
    obtain ⟨a, ha⟩ := (hT Ω h).norm_eq_of_matrix_complex_lem h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
    obtain ⟨a, ha⟩ := (hT Ω h).norm_eq_of_matrix_complex_lem h hM h₂ b
    exact ⟨a, by rw [ha, det_complex_eq_of_matrix_lem_7 hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (complex_lem_171 h i).norm_eq_of_matrix_complex_lem h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, det_norm_eq_lem h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem AuxNs143.det_le_lem_3 (h : AuxNs143 Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.aux_sym_5808.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.aux_sym_325 (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : matrixComplexDef_105 Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem det_norm_le_lem_3 (hM : aux_sym_5756 g ≤ M) (h₂ : Even M) (h : AuxNs1421 Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖matrixComplexDef_138 M Ω c‖) ^ 4 * (Ω.map im).det := by
  have aux_sym_7333 : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := aux_lem_15611 (Ω := Ω) h
  have key : aux_sym_4990 Ω → ∃ a : aux_sym_6119 (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖aux_sym_4578 Ω (aux_sym_283 a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.norm_le_lem_257 hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.det_le_lem_3 (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.aux_sym_5808 k)
      obtain ⟨a, ha⟩ := s.aux_lem_57 k aux_sym_7333 h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have h_step_7752 : ‖complexDef_561 a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 a) (mul_ne_zero two_ne_zero (pow_ne_zero _ aux_sym_7333))
  have hle : ‖aux_sym_4578 Ω (aux_sym_283 a)‖ ≤ ⨆ c, ‖matrixComplexDef_138 M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [aux_eq_lem_6215 h.1, norm_mul, h_step_7752, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end AuxNs4304
