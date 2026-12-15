import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
import Proofs.MatrixLinear.MatrixLinearNs1062PolyExists24

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)

theorem matrix_eq_lem_1944 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) (z : IsPolynomialRingsEqPred490 n ℝ) : A.map ofReal *ᵥ mvpoly_poly_eq_lem_10 z = mvpoly_poly_eq_lem_10 (A *ᵥ z) := by
  ext i
  simp [mvpoly_poly_eq_lem_10, Matrix.mulVec, dotProduct]

theorem matrix_eq_zero_lem_68 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [PolynomialRingsNs280.artinGaloisDef_152, ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]

theorem matrix_linear_eq_zero_lem_684 (D : PolynomialRingsNs280) : ad D.L ℝ (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 := by
  simp [ad]

theorem matrix_linear_eq_zero_lem_1322 (D : PolynomialRingsNs280) (t : CoreArithmeticNs1920 D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (h_step_hyp_46168 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : IsPolynomialRingsEqPred490 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : IsPolynomialRingsEqPred490 D.n ℝ) (core_arithmetic_eq_lem_15176 : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [h_step_hyp_46168] at this
  rw [PolynomialRingsNs280.pp, LinearMap.mem_range] at core_arithmetic_eq_lem_15176
  obtain ⟨w, hw⟩ := core_arithmetic_eq_lem_15176
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have polynomial_rings_lt_lem_106 : D.artinGaloisDef_152 D.y₀ *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 u := by rw [matrix_eq_zero_lem_68, matrix_eq_lem_1944]
  have matrix_linear_eq_lem_2406 : D.artinGaloisDef_152 D.y₀ *ᵥ mvpoly_poly_eq_lem_10 u = -mvpoly_poly_eq_lem_10 v := by
    rw [matrix_eq_zero_lem_68, matrix_eq_lem_1944, hAv]
    ext i
    simp [mvpoly_poly_eq_lem_10]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : IsPolynomialRingsEqPred490 D.n ℂ := (2 : ℂ)⁻¹ • (I • mvpoly_poly_eq_lem_10 u + mvpoly_poly_eq_lem_10 v) with hξ
  have h_step_hyp_92 : D.artinGaloisDef_152 D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • mvpoly_poly_eq_lem_10 v) + mvpoly_poly_eq_lem_10 u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406]
    simp
  have h_step_hyp_57540 : D.artinGaloisDef_152 D.y₀ *ᵥ (D.artinGaloisDef_152 D.y₀ *ᵥ ξ) = -ξ := by
    rw [h_step_hyp_92, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have matrix_linear_eq_lem_7668 : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [PolynomialRingsNs280.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      h_step_hyp_57540, h_step_hyp_92]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * mvpoly_poly_eq_lem_10 v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, matrix_eq_lem_1944, matrix_eq_lem_1944, htu, htv]
  have hz := h0 ξ matrix_linear_eq_lem_7668 hT
  ext i
  have hi := congrFun hz i
  simp [hξ, mvpoly_poly_eq_lem_10] at hi
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hi
  simpa using core_arithmetic_eq_of_has_deriv_lem_2

theorem matrix_linear_eq_of_matrix_lem_778 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : CoreArithmeticNs1920 n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem matrix_linear_prop_of_submodule_lem_36 (D : PolynomialRingsNs280) (t P : CoreArithmeticNs1920 D.n ℝ) (hI : MatrixLinearNs92 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) (χ : (Fin 0 → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ)
    (hch : CoreArithmeticNs812 c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * matrix_linear_mem_lem_2370 D.L ℝ * B = 0) (hA : ∃ A : CoreArithmeticNs1920 j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : IsPolynomialRingsEqPred490 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.IsMatrixLinearLePred72 ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v core_arithmetic_eq_lem_15176 htv =>
    matrix_linear_eq_zero_lem_1322 D t hI.1.1.2 hI.2.2.1 h0 v core_arithmetic_eq_lem_15176 htv
  obtain ⟨A, hA⟩ := hA
  have h_step_hyp_44912 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, matrix_linear_eq_of_matrix_lem_778, hB]
      simp
    · intro v core_arithmetic_eq_lem_15176 htv
      rw [hfix v core_arithmetic_eq_lem_15176 htv, matrix_linear_eq_zero_lem_684, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [h_step_hyp_44912] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem matrix_linear_prop_of_submodule_lem_66 (D : PolynomialRingsNs280) (t P : CoreArithmeticNs1920 D.n ℝ) (hI : MatrixLinearNs92 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) (χ : (Fin d → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ)
    (hch : CoreArithmeticNs812 c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * matrix_linear_mem_lem_2370 D.L ℝ * B = 0) (hA : ∃ A : CoreArithmeticNs1920 j ℝ, P * B = B * A) (h_le_hyp_15198 : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (matrix_linear_prop_of_submodule_lem_36 D t P hI hW hP c β χ hch j B hB hA) h_le_hyp_15198
  · exact hd


theorem matrix_linear_eq_of_matrix_lem_432 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : CoreArithmeticNs1920 n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem matrix_linear_eq_lem_8596 (D : PolynomialRingsNs280) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem matrix_linear_eq_lem_10826 (D : PolynomialRingsNs280) (x y : IsPolynomialRingsEqPred490 D.n ℝ) :
    x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, matrix_linear_eq_lem_8596]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, matrix_linear_mem_lem_2370, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matrix_linear_eq_lem_12248 (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℝ) (hg : N.MatrixLinearNs34 D g) : gᵀ * matrix_linear_mem_lem_2370 D.L ℝ * g = matrix_linear_mem_lem_2370 D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have matrix_det_le_of_cont_lem : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have sumDef_264 : ∀ x y, x ⬝ᵥ ((gᵀ * matrix_linear_mem_lem_2370 D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ y) := by
    intro x y
    rw [← matrix_linear_eq_of_matrix_lem_432, matrix_linear_eq_lem_10826, matrix_linear_eq_lem_10826, matrix_det_le_of_cont_lem, matrix_det_le_of_cont_lem]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := sumDef_264 (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem matrix_linear_eq_lem_4816 (D : PolynomialRingsNs280) (g : CoreArithmeticNs1920 D.n ℝ) (hg : N.MatrixLinearNs34 D g) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    gᵀ * D.exp_norm_exists_lem_6 (g *ᵥ y) * g = D.exp_norm_exists_lem_6 y := by
  have hk := matrix_linear_eq_lem_12248 D g hg
  have matrix_det_le_of_cont_lem : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [matrix_det_le_of_cont_lem]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [matrix_det_le_of_cont_lem]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem matrix_linear_exists_of_matrix_lem_46 (hG : IsMatrixLinearEventuallyPred6) (D : PolynomialRingsNs280) (x : IsPolynomialRingsEqPred490 D.n ℝ) (hx : x ∈ D.X) (hx' : N.mvpolyPolyDef_720 D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) B ^ 2 ≤ tac_step_4 (D.exp_norm_exists_lem_6 x) B * tac_step_4 (D.exp_norm_exists_lem_6 (N.mvpolyPolyDef_720 D D.y₀ *ᵥ x)) B ∧
    (tac_step_4 (D.exp_norm_exists_lem_6 x) B * tac_step_4 (D.exp_norm_exists_lem_6 (N.mvpolyPolyDef_720 D D.y₀ *ᵥ x)) B ≤ tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) B ^ 2 →
      ∃ A : CoreArithmeticNs1920 j ℝ, (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ matrix_linear_nonempty_lem_12 D.L := D.mem
  have hxp : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx
  have h_step_hyp_49590 : N.mvpolyPolyDef_720 D D.y₀ *ᵥ x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx'
  have val_fld_6544 : (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x) * (L.matrixDef_210 D.L x * L.matrixDef_210 D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixDef_210 D.L x) (L.matrixDef_210 D.L x), L.matrix_linear_eq_lem_4560 hxp.1, one_mul, L.matrix_linear_eq_lem_4560 hy.1]
  have hinv : (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x)⁻¹ = L.matrixDef_210 D.L x * L.matrixDef_210 D.L D.y₀ := Matrix.inv_eq_right_inv val_fld_6544
  have h1 : D.exp_norm_exists_lem_6 D.y₀ * (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x) = D.exp_norm_exists_lem_6 x := by
    have q := MatrixLinearNs826.MatrixLinearNs1062.primeDef (L := D.L) (x := x) (y := D.y₀) hxp
    show L.matrixMatrixDef_250 D.L D.y₀ * (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x) = L.matrixMatrixDef_250 D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixDef_210 D.L D.y₀) (L.matrixDef_210 D.L D.y₀), L.matrix_linear_eq_lem_4560 hy.1, one_mul, L.matrix_linear_eq_lem_4560 hxp.1, mul_one]
  have htx : L.matrixDef_210 D.L (L.matrixDef_210 D.L D.y₀ *ᵥ x) = L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x * L.matrixDef_210 D.L D.y₀ :=
    L.MatrixLinearNs2814.matrixDef_210 (L.matrix_linear_eq_lem_8440 hy.1) (L.matrix_linear_eq_lem_4560 hy.1)
  have h2 : D.exp_norm_exists_lem_6 D.y₀ * (L.matrixDef_210 D.L x * L.matrixDef_210 D.L D.y₀) = D.exp_norm_exists_lem_6 (N.mvpolyPolyDef_720 D D.y₀ *ᵥ x) := by
    have q := MatrixLinearNs826.MatrixLinearNs1062.primeDef (L := D.L) (x := N.mvpolyPolyDef_720 D D.y₀ *ᵥ x) (y := D.y₀) h_step_hyp_49590
    show L.matrixMatrixDef_250 D.L D.y₀ * (L.matrixDef_210 D.L x * L.matrixDef_210 D.L D.y₀) = L.matrixMatrixDef_250 D.L (L.matrixDef_210 D.L D.y₀ *ᵥ x)
    have q' : L.matrixMatrixDef_250 D.L (L.matrixDef_210 D.L D.y₀ *ᵥ x) * (L.matrixDef_210 D.L (L.matrixDef_210 D.L D.y₀ *ᵥ x) * L.matrixDef_210 D.L D.y₀) =
      L.matrixMatrixDef_250 D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.matrixDef_210 D.L D.y₀) (L.matrixDef_210 D.L D.y₀), L.matrix_linear_eq_lem_4560 hy.1, one_mul,
      ← mul_assoc (L.matrixDef_210 D.L x) (L.matrixDef_210 D.L x), L.matrix_linear_eq_lem_4560 hxp.1, one_mul, L.matrix_linear_eq_lem_4560 hy.1, mul_one]
  have hQ : (D.exp_norm_exists_lem_6 D.y₀).PosDef := hy.2
  have h_lt_hyp_898 : (D.exp_norm_exists_lem_6 D.y₀ * (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.exp_norm_exists_lem_6 D.y₀) (L.matrixDef_210 D.L D.y₀ * L.matrixDef_210 D.L x) B hQ h_lt_hyp_898 hB
  rw [hinv, h1, h2] at g
  exact g

end PureShimura.CoreArithmeticNs3740
