import Proofs.MatrixLinear.RMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 up core_arithmetic_eq_lem_9436)
open PureShimura.CoreArithmeticNs3740.T (clear matrix_eq_lem_2880 combinatorics_graph_exists_lem_160)
variable {g : ℕ} {σ σ' : ArtinGaloisNs1088 g}

open scoped MatrixOrder in
theorem matrix_sum_eq_zero_lem {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := matrix_linear_le_lem_1822 h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem abs_eq_lem_82 {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = coreArithmeticDef_2886 F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem det_abs_exists_lem_2 (h : σ ∈ absDef_314 g) (h' : σ' ∈ absDef_314 g) {N : ℕ} {φ : AbelianHeightsNs14 g ℚ} (i : MatrixLinearNs1120 N σ σ' φ) : ∃ (Λ : ArtinGaloisNs1088 g) (F : AbelianHeightsNs14 g ℤ) (q : ℕ),
    matrixDef_792 σ' * polynomial_rings_eq_of_matrix_lem_166 φ = Λ * matrixDef_792 σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, mvpolyPolyIdealDef_138 σ' (F * S) = q ^ g * Λ.det * mvpolyPolyIdealDef_138 σ S) ∧ ∀ s,
      |(matrixMatrixDef_80 F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ') *ᵥ (matrixMatrixDef_80 F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ) *ᵥ s| := by
  obtain ⟨schemesCurvesDef_408, ⟨q, q0, witt_subspace_eq_lem_336, hq⟩, convexMeasureDef_652, c⟩ := i
  obtain ⟨F, hF : combinatoricsGraphDef_32 F = _⟩ := clear hq
  have r1 : matrixMatrixDef_14 (toR φ) = polynomial_rings_eq_of_matrix_lem_166 φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := matrix_iff_lem_44 (τ := σ) (Y := matrixDef_792 σ' * polynomial_rings_eq_of_matrix_lem_166 φ) (by
    have := congrArg (fun M => matrixDef_792 σ' * matrixMatrixDef_14 M * matrixDef_106 σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (matrixDef_792 σ'), (norm_le_of_matrix_abs_lem_2 h').2.2.1, Matrix.mul_assoc _ (matrixMatrixDef_14 (artinGaloisDef_132 σ)), (norm_le_of_matrix_abs_lem_2 h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, witt_subspace_eq_lem_336, left_ne_zero_of_mul (b := (matrixDef_792 σ * (polynomial_rings_eq_of_matrix_lem_166 φ⁻¹ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (polynomial_rings_eq_of_matrix_lem_166 φ), ← T.matrix_eq_lem_2202, mul_nonsing_inv _ schemesCurvesDef_408.isUnit,
      ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_1702, combinatorics_graph_exists_lem_160, map_one, Matrix.one_mul, matrixDef_792, fromCols_mul_fromRows]
    simp
  · generalize (matrixDef_792 σ' * polynomial_rings_eq_of_matrix_lem_166 φ).toCols₁ = Λ at e
    rw [mvpolyPolyIdealDef_138, mvpolyPolyIdealDef_138, abs_eq_lem_82, ← combinatorics_graph_exists_lem_160, hF, matrix_eq_lem_2880,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := (matrix_linear_eq_lem_7998 g).1 σ h
  obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 σ' h'
  have k : ∀ σ ∈ absDef_314 g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ) *ᵥ s| = s ⬝ᵥ MatrixLinearNs2372.matrixMatrixDef_250 σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((matrix_linear_eq_lem_7998 g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * MatrixLinearNs2372.matrixMatrixDef_250 σ' * toR φ = MatrixLinearNs2372.matrixMatrixDef_250 σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [MatrixLinearNs2372.matrixMatrixDef_250, MatrixLinearNs2372.matrixMatrixDef_250, ← eq_neg_of_add_eq_zero_left core_arithmetic_le_lem_4728, ← eq_neg_of_add_eq_zero_left mvpolyPolyDef_950, conjTranspose_eq_transpose_of_trivial,
      MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_766, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_766, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_766, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_abs_lt_lem_42, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((artinGaloisDef_132 σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := matrix_sum_eq_zero_lem core_arithmetic_le_lem_2850 (core_arithmetic_eq_lem_9840.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ core_arithmetic_le_lem_2850.det_pos.ne'.isUnit, trace_neg, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_mem_lem_1104, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← core_arithmetic_eq_lem_9436, hF, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_zero_lem_526, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ MatrixLinearNs2372.matrixMatrixDef_250 σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ MatrixLinearNs2372.matrixMatrixDef_250 σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast convexMeasureDef_652) s0)

theorem matrix_linear_eq_lem_6678 : MatrixLinearNs1676.IsMatrixLinearEqPred1038 := fun core_arithmetic_eq_lem_10620 IsNormLePred22 prod_eq_of_matrix_sum_lem is g => by
  obtain ⟨M₀, m0, prod_eq_of_matrix_sum_lem⟩ := prod_eq_of_matrix_sum_lem g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, prod_eq_of_matrix_sum_lem⟩ := prod_eq_of_matrix_sum_lem M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, IsNormLePred22⟩ := IsNormLePred22 n g q
  obtain ⟨h_step_hyp_20200, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨K, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_step_hyp_20200 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_step_hyp_20200, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, linear_recurrence_eq_lem_228⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_step_hyp_55064 γ φ y n1 s1 linear_recurrence_eq_lem_486 hB h h' a f f' s i ideal_zmod_eventually_lem h_step_hyp_140 mvpolyPolyDef_504 => ?_⟩
  have hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') := ⟨(matrix_linear_eq_lem_6378 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((IsNormLePred22 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := U s
  obtain ⟨P, hP⟩ := (core_arithmetic_eq_lem_10620 D B n1 s1 linear_recurrence_eq_lem_486 3 B y s.1).1
  obtain ⟨Λ, F, q₀, core_arithmetic_le_lem_4728, q0, witt_subspace_eq_lem_336, h_eq_hyp_4494, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := det_abs_exists_lem_2 (sumDef_8 h hy) (sumDef_8 h' hy') i
  have H := prod_eq_of_matrix_sum_lem _ (sumDef_8 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(core_arithmetic_eq_lem_20322 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 ((core_arithmetic_eq_lem_20322 A' m').2.2 A m)).trans (matrix_eq_lem_2440 _ _))) _ u1).eq,
      by exact_mod_cast (core_arithmetic_eq_lem_20322 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (sumDef_8 h hy) _ (sumDef_8 h' hy') φ B _ Λ (by positivity) i core_arithmetic_le_lem_4728 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_eq_hyp_5686, ht'⟩ := mvpolyPolyDef_504 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have core_arithmetic_le_lem_5916 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have core_arithmetic_le_lem_306 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact computable_le_lem_16 core_arithmetic_le_lem_5742 l
  obtain ⟨I, hI⟩ := matrix_linear_exists_lem_500 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, core_arithmetic_ne_zero_lem_632 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (det_ne_zero_lem_52 hB hy.1).1
    rw [Matrix.mul_assoc, ← matrix_card_exists_lem (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, matrix_det_prod_eq_lem_58] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [core_arithmetic_ne_zero_lem_632, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (primeDef_2 (sumDef_8 h hy) δ hδ (I j)).1.trans (core_arithmetic_le_lem_5916 _)
  have w := fun j => (hP (I' j)).trans ((core_arithmetic_le_lem_5916 _).trans (core_arithmetic_le_lem_306 _ matrix_linear_eq_lem_9940))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (core_arithmetic_le_lem_306 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (submodule_abs_exists_lem_46 γ.1 (P.1ᵀ (I' j)))).trans (matrix_linear_eq_lem_13530 a y _)).trans_le (w j)⟩)
  have polynomial_rings_le_lem_1128 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (core_arithmetic_le_lem_3670 _).trans ((matrix_linear_le_lem_98 core_arithmetic_le_lem_5742 (pow_le_pow_left₀ constantZero (by linarith) 3) (v j) (abs_nonneg _)).trans (core_arithmetic_le_lem_306 _ e2)) using 3 <;>
      simp only [matrixMatrixDef_80, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have polynomial_rings_le_lem_1056 : core_arithmetic_ne_zero_lem_632 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') * D.detDef_26 (IsAbsPropPred2 D γ) y = core_arithmetic_ne_zero_lem_632 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := complex_analytic_eq_lem_318 hB a hy.1
    rw [core_arithmetic_ne_zero_lem_632, core_arithmetic_ne_zero_lem_632, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, abs_eq_lem_82,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrix_linear_mem_lem_2370 D.L ℂ),
      Matrix.mul_assoc _ _ (coreArithmeticDef_2886 γ.1), show (coreArithmeticDef_2886 γ.1)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * coreArithmeticDef_2886 γ.1 = _ from det_ne_zero_lem_166 (polynomial_rings_eq_lem_90 a)]
  have detDef_26 := core_arithmetic_ne_zero_lem_566 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_le_lem_2850] at a1 a2 a3 polynomial_rings_le_lem_1128
  rw [← polynomial_rings_le_lem_1056] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := core_arithmetic_le_lem_5742.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (abs_le_lem_2158 core_arithmetic_le_lem_5742 k).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 l)
  have m₁ : ∀ {z}, CombinatoricsGraphNs186 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → CombinatoricsGraphNs186 (((B + 2) ^ L) ^ 1) z := fun z => W.MatrixLinearNs852.mono z
    ((up core_arithmetic_le_lem_5742 (by positivity) (by push_cast; rfl) c₁).trans ((computable_le_lem_16 core_arithmetic_le_lem_5742 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => deriv_coeff_nat_deg_le_lem_6 t (d b (by omega)) (W.MatrixLinearNs852.mono (hs i) ((up core_arithmetic_le_lem_5742 (by positivity) ((add_le_add ((up core_arithmetic_le_lem_5742 (by positivity)
    (by push_cast; exact core_arithmetic_le_lem_5916 _) c₂).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 (Nat.le_succ _))) (x1 _)).trans (core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 _)) c₃).trans ((computable_le_lem_16 core_arithmetic_le_lem_5742 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ detDef_26) (mul_ne_zero ideal_zmod_eventually_lem (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * core_arithmetic_ne_zero_lem_632 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * mvpolyPolyIdealDef_138 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_eq_hyp_5686, left_ne_zero_of_mul hI', hI, h_eq_hyp_4494, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert mvpoly_poly_ideal_exists_lem_42 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (deriv_coeff_nat_deg_le_lem_6 t (d b (by omega)) (deriv_coeff_nat_deg_le_lem_6 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 witt_subspace_eq_lem_336).trans ((x1 0).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, absMeasurableDef, Int.cast_natCast]
    ring
  · convert mvpoly_poly_ideal_exists_lem_42 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (m₁ a1) (m₁ polynomial_rings_le_lem_1128)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, absMeasurableDef, Pi.smul_apply, smul_eq_mul]
    ring

end PureShimura.CoreArithmeticNs3740.R
