import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix

theorem matrix_eq_lem_1202 {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with h_eq_hyp_986
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have h_eq_hyp_594 : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [h_eq_hyp_986, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, h_eq_hyp_986, diagonal_transpose, ← h_eq_hyp_986]
  rw [← h_eq_hyp_594]
  simp only [Matrix.mul_assoc]
  rfl

theorem det_eq_zero_of_matrix_lem_4 {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have h_step_hyp_31472 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [h_step_hyp_31472, Matrix.mul_one, ← Matrix.mul_assoc, h_step_hyp_31472, Matrix.one_mul]
  have h_step_hyp_6494 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h_step_hyp_31472]
    abel
  have h_step_hyp_50324 : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← h_step_hyp_6494]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have h_le_hyp_3908 : ∀ i, 1 ≤ L i := fun i => by
    have h1 := h_step_hyp_50324.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have diff_det_eq_of_matrix_lem_6 : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [diff_det_eq_of_matrix_lem_6]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => h_le_hyp_3908 i)
        | (gcongr with i _; exact h_le_hyp_3908 i)
  · intro hle
    rw [diff_det_eq_of_matrix_lem_6] at hle
    have core_arithmetic_eq_lem_7230 : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => h_le_hyp_3908 k)
            | (gcongr with k _; exact h_le_hyp_3908 k)
      have h3 := h_le_hyp_3908 i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [core_arithmetic_eq_lem_7230 i]
    have h0 : star U * W * U = 0 := by rw [h_step_hyp_6494, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_eq_zero_of_matrix_lem_14 {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (IsConvexMeasureExistsPred82 : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := matrix_eq_lem_1202 T hT.posSemidef
  have h_lt_hyp_1728 : 0 < T.det := hT.det_pos
  have h_det_ne_zero_hyp_62 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have h_mem_hyp_2596 : IsUnit F.det := isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_62
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := IsConvexMeasureExistsPred82.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ h_mem_hyp_2596, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h_le_hyp_10418 : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have diff_det_eq_of_matrix_lem_6 : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [h_le_hyp_10418, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := det_eq_zero_of_matrix_lem_4 _ hW
  constructor
  · rw [diff_det_eq_of_matrix_lem_6]
    nlinarith
  · intro hle
    rw [diff_det_eq_of_matrix_lem_6] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]

theorem inj_eq_of_matrix_lem_4 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (hB : B.rank = j) : Function.Injective B.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = j := hB
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h3
  have h5 := LinearMap.ker_eq_bot.1 h4
  exact h5

theorem matrix_linear_eq_lem_13538 : IsMatrixLinearEventuallyPred6 := by
  classical
  intro n j Q S B hQ hP hB
  have h_inj_hyp_308 := inj_eq_of_matrix_lem_4 B hB
  have h_step_hyp_45786 : Qᵀ = Q := by
    have h1 := hQ.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_step_hyp_29500 : (Q * S)ᵀ = Q * S := by
    have h1 := hP.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_step_hyp_42156 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have h_val_hyp_196 : IsUnit (Q * S).det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hPi : (Q * S)⁻¹.PosDef := hP.inv
  have h_eq_hyp_5128 : ((Q * S)⁻¹)ᵀ = (Q * S)⁻¹ := by rw [transpose_nonsing_inv, h_step_hyp_29500]
  have hX : (Bᵀ * (Q * S) * B).PosDef := by
    have h1 := hP.conjTranspose_mul_mul_same h_inj_hyp_308
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hM : (Bᵀ * Q * B).PosDef := by
    have h1 := hQ.conjTranspose_mul_mul_same h_inj_hyp_308
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have h_step_hyp_11428 : (Bᵀ * (Q * S) * B)ᵀ = Bᵀ * (Q * S) * B := by
    have h1 := hX.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_step_hyp_15548 : (Bᵀ * Q * B)ᵀ = Bᵀ * Q * B := by
    have h1 := hM.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h_det_hyp_82 : IsUnit (Bᵀ * (Q * S) * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit
  have h_det_hyp_42 : IsUnit (Bᵀ * Q * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
  have h_step_hyp_38152 : (Bᵀ * (Q * S) * B)⁻¹.PosDef := hX.inv
  have h_eq_hyp_3752 : ((Bᵀ * (Q * S) * B)⁻¹)ᵀ = (Bᵀ * (Q * S) * B)⁻¹ := by rw [transpose_nonsing_inv, h_step_hyp_11428]
  have h_inj_hyp_104 : Function.Injective (Bᵀ * Q * B).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hM.isUnit
  have h_lt_hyp_898 : Q * S⁻¹ = Q * (Q * S)⁻¹ * Q := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_step_hyp_42156, Matrix.mul_one]
  set P := Q * S with h_step_hyp_50862
  set X := Bᵀ * P * B with h_step_hyp_53260
  set M := Bᵀ * Q * B with h_step_hyp_22732
  set D := Q * B - P * B * X⁻¹ * M with hD
  have h_step_hyp_24056 : Dᵀ = Bᵀ * Q - M * (X⁻¹ * (Bᵀ * P)) := by
    rw [hD]
    simp only [transpose_sub, transpose_mul, h_step_hyp_15548, h_eq_hyp_3752, h_step_hyp_29500, h_step_hyp_45786, transpose_transpose, Matrix.mul_assoc]
  have core_arithmetic_eq_lem_712 : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (P * (B * K)) = X * K := by
    intro K; rw [h_step_hyp_53260]; simp only [Matrix.mul_assoc]
  have h_step_hyp_19976 : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (Q * (B * K)) = M * K := by
    intro K; rw [h_step_hyp_22732]; simp only [Matrix.mul_assoc]
  have prop_fld_1538 : Bᵀ * (Q * B) = M := by rw [h_step_hyp_22732, Matrix.mul_assoc]
  have hY : Bᵀ * (Q * S⁻¹) * B = M * X⁻¹ * M + Dᵀ * P⁻¹ * D := by
    rw [h_lt_hyp_898, h_step_hyp_24056, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ h_val_hyp_196, Matrix.mul_nonsing_inv_cancel_left _ _ h_val_hyp_196]
    rw [core_arithmetic_eq_lem_712, h_step_hyp_19976, prop_fld_1538, Matrix.nonsing_inv_mul_cancel_left _ _ h_det_hyp_82]
    abel
  have h_eq_hyp_5764 : (M * X⁻¹ * M).PosDef := by
    have h1 := h_step_hyp_38152.conjTranspose_mul_mul_same h_inj_hyp_104
    rwa [conjTranspose_eq_transpose_of_trivial, h_step_hyp_15548] at h1
  have h_step_hyp_47750 : (Dᵀ * P⁻¹ * D).PosSemidef := by
    have h1 := hPi.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := det_eq_zero_of_matrix_lem_14 _ _ h_eq_hyp_5764 h_step_hyp_47750
  have h_step_hyp_30444 : X⁻¹.det * X.det = 1 := by rw [← det_mul, Matrix.nonsing_inv_mul _ h_det_hyp_82, det_one]
  have h_step_hyp_57910 : (M * X⁻¹ * M).det * X.det = M.det ^ 2 := by
    rw [det_mul, det_mul]
    calc M.det * X⁻¹.det * M.det * X.det = M.det ^ 2 * (X⁻¹.det * X.det) := by ring
      _ = M.det ^ 2 := by rw [h_step_hyp_30444, mul_one]
  have h_norm_lt_hyp_42 : 0 < X.det := hX.det_pos
  unfold tac_step_4
  rw [hY]
  constructor
  · calc M.det ^ 2 = X.det * (M * X⁻¹ * M).det := by rw [← h_step_hyp_57910]; ring
      _ ≤ X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 h_norm_lt_hyp_42.le
  · intro hle
    have h1 : (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ (M * X⁻¹ * M).det := by
      have h2 : X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ X.det * (M * X⁻¹ * M).det := by
        rw [mul_comm X.det (M * X⁻¹ * M).det, h_step_hyp_57910]
        exact hle
      exact le_of_mul_le_mul_left h2 h_norm_lt_hyp_42
    have h_diff_hyp := has_deriv_eq_lem_62 h1
    have core_arithmetic_eq_lem_15176 : ∀ v, D *ᵥ v = 0 := by
      intro v
      by_contra coeff_ne_zero_of_val_lem
      have hpos := hPi.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
      have h3 : star (D *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (D *ᵥ v)) = v ⬝ᵥ ((Dᵀ * P⁻¹ * D) *ᵥ v) := by
        rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Dᵀ, vecMul_transpose]
      rw [h3, h_diff_hyp, zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have hD0 : D = 0 := by
      ext i k
      have h4 := congrFun (core_arithmetic_eq_lem_15176 (Pi.single k 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using h4
    have h_step_hyp_50554 : Q * B = P * B * X⁻¹ * M := by
      rw [hD, sub_eq_zero] at hD0
      exact hD0
    have hB' : B = S * B * (X⁻¹ * M) := by
      have h5 : Q⁻¹ * (Q * B) = Q⁻¹ * (P * B * X⁻¹ * M) := by rw [h_step_hyp_50554]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ h_step_hyp_42156, h_step_hyp_50862] at h5
      calc B = Q⁻¹ * (Q * S * B * X⁻¹ * M) := h5
        _ = S * B * (X⁻¹ * M) := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ h_step_hyp_42156]
    have hKu : IsUnit (X⁻¹ * M).det := by
      rw [det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ h_det_hyp_82).mul h_det_hyp_42
    refine ⟨(X⁻¹ * M)⁻¹, ?_⟩
    calc S * B = S * B * ((X⁻¹ * M) * (X⁻¹ * M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hKu, Matrix.mul_one]
      _ = (S * B * (X⁻¹ * M)) * (X⁻¹ * M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * (X⁻¹ * M)⁻¹ := by rw [← hB']

end PureShimura.CoreArithmeticNs3740
