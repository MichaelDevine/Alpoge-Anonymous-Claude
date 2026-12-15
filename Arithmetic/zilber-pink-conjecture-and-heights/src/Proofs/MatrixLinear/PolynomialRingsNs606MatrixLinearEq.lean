import Mathlib
import Proofs.MatrixLinear.PolynomialRingsNs606CombinatoricsGraphNs978

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs1684 (matrixMatrixDef_106)

section
variable {R : Type} [CommRing R]

theorem matrix_linear_eq_lem_3040 {m : ℕ} (L : MatrixMatrixSumStruct m) {S : Type} [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem sum_eq_lem_210 {m : ℕ} (L : MatrixMatrixSumStruct m) (v : IsPolynomialRingsEqPred490 m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem matrix_linear_eq_lem_11348 {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : IsPolynomialRingsEqPred490 D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, matrix_linear_eq_lem_3040] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : IsPolynomialRingsEqPred490 D.n ℚ) j)) = (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : IsPolynomialRingsEqPred490 D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [sum_eq_lem_210 D.L z, Matrix.mul_sum]
  rw [sum_eq_lem_210 D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [sum_eq_lem_210 D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem sum_eq_zero_lem_198 {m : ℕ} (L : MatrixMatrixSumStruct m) (x : IsPolynomialRingsEqPred490 m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem matrix_linear_eq_zero_lem_1526 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.pm y *ᵥ mvpoly_poly_eq_lem_10 y = 0 := by
  have a : D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 y = 0 := sum_eq_zero_lem_198 D.L (mvpoly_poly_eq_lem_10 y)
  unfold PolynomialRingsNs280.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem matrix_eq_zero_lem_136 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.co y y = 0 := by
  unfold PolynomialRingsNs280.co; rw [matrix_linear_eq_zero_lem_1526, Matrix.mulVec_zero, smul_zero]

theorem matrix_linear_eq_of_matrix_lem_1008 {m n : ℕ} {A₁ : CoreArithmeticNs1920 m ℂ} {A : CoreArithmeticNs1920 n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev matrixMatrixDef_126 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁}

theorem matrix_eq_lem_2848 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 ι y) = matrixMatrixDef_126 ι *ᵥ mvpoly_poly_eq_lem_10 y := by
  ext i
  simp [mvpoly_poly_eq_lem_10, coreArithmeticDef_224, matrixMatrixDef_126, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem matrix_linear_eq_lem_4316 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D₁.artinGaloisDef_152 (coreArithmeticDef_224 ι y) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * D.artinGaloisDef_152 y := by
  unfold PolynomialRingsNs280.artinGaloisDef_152; rw [matrix_eq_lem_2848]; exact (matrix_linear_eq_lem_11348 h (Rat.castHom ℂ) (mvpoly_poly_eq_lem_10 y)).symm

theorem matrix_linear_eq_lem_10378 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D₁.pm (coreArithmeticDef_224 ι y) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * D.pm y := by
  have a := matrix_linear_eq_lem_4316 h y
  have a2 := matrix_linear_eq_of_matrix_lem_1008 a
  unfold PolynomialRingsNs280.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem matrix_linear_eq_lem_11448 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι y) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * D.mvpoly_poly_coeff_ne_zero_lem y := by
  have a := matrix_linear_eq_lem_4316 h y
  have a2 := matrix_linear_eq_of_matrix_lem_1008 a
  unfold PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem matrix_linear_eq_lem_13926 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : D₁.e2 (matrixMatrixDef_126 ι *ᵥ Z) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * D.e2 Z := by
  have a := (matrix_linear_eq_lem_11348 h (Rat.castHom ℂ) Z).symm
  have a2 := matrix_linear_eq_of_matrix_lem_1008 a
  unfold PolynomialRingsNs280.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev matrixLinearDef_538 (D : PolynomialRingsNs280) (y₁ y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem matrix_linear_eq_lem_2430 (y₁ y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_538 D₁ (coreArithmeticDef_224 ι y₁) (coreArithmeticDef_224 ι y) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * matrixLinearDef_538 D y₁ y := by
  have p := matrix_linear_eq_lem_10378 h y
  have p₁ := matrix_linear_eq_lem_10378 h y₁
  have q : (1 - D₁.pm (coreArithmeticDef_224 ι y)) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (coreArithmeticDef_224 ι y₁)) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [matrixLinearDef_538]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (coreArithmeticDef_224 ι y)) (matrixMatrixDef_126 ι), q]
  simp only [Matrix.mul_assoc]

theorem matrix_linear_eq_of_det_inj_lem (inj : Function.Injective (matrixMatrixDef_126 ι).mulVec) (y₁ y : IsPolynomialRingsEqPred490 D.n ℝ)
    (hM : IsUnit (matrixLinearDef_538 D₁ (coreArithmeticDef_224 ι y₁) (coreArithmeticDef_224 ι y)).det) :
    D₁.co (coreArithmeticDef_224 ι y₁) (coreArithmeticDef_224 ι y) = matrixMatrixDef_126 ι *ᵥ D.co y₁ y := by
  have h_le_hyp_6800 := matrix_linear_eq_lem_2430 h y₁ y
  set M₁ := matrixLinearDef_538 D₁ (coreArithmeticDef_224 ι y₁) (coreArithmeticDef_224 ι y)
  set M := matrixLinearDef_538 D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h_le_hyp_6800, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have h_det_hyp_42 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (matrixMatrixDef_126 ι *ᵥ w) = matrixMatrixDef_126 ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, h_le_hyp_6800,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_det_hyp_42, Matrix.mul_one]
  have hw : D₁.pm (coreArithmeticDef_224 ι y) *ᵥ mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 ι y₁) = matrixMatrixDef_126 ι *ᵥ (D.pm y *ᵥ mvpoly_poly_eq_lem_10 y₁) := by
    rw [matrix_eq_lem_2848, Matrix.mulVec_mulVec, matrix_linear_eq_lem_10378 h y, ← Matrix.mulVec_mulVec]
  unfold PolynomialRingsNs280.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem matrix_linear_eq_lem_11260 (β₁ : CoreArithmeticNs1920 D₁.n ℂ) (g : CoreArithmeticNs1920 D.n ℂ) (hβ : β₁ * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * g) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ)
    (Z : IsPolynomialRingsEqPred490 D.n ℂ) :
    (D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι y₀) * β₁ * D₁.e2 (matrixMatrixDef_126 ι *ᵥ Z) * D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι y₀) + (1 - D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι y₀))) * matrixMatrixDef_126 ι =
      matrixMatrixDef_126 ι * (D.mvpoly_poly_coeff_ne_zero_lem y₀ * g * D.e2 Z * D.mvpoly_poly_coeff_ne_zero_lem y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem y₀)) := by
  have p := matrix_linear_eq_lem_11448 h y₀
  have e := matrix_linear_eq_lem_13926 h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.mvpoly_poly_coeff_ne_zero_lem _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem inj_prop_lem_122 {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁} (inj : Function.Injective (matrixMatrixDef_126 ι).mulVec) :
    Function.Injective (coreArithmeticDef_224 ι : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D₁.n ℝ) := by
  intro u v e
  have e' : matrixMatrixDef_126 ι *ᵥ mvpoly_poly_eq_lem_10 u = matrixMatrixDef_126 ι *ᵥ mvpoly_poly_eq_lem_10 v := by rw [← matrix_eq_lem_2848, ← matrix_eq_lem_2848, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (matrixMatrixDef_126 ι).mulVec)
  (hX : ∀ y ∈ D.X, coreArithmeticDef_224 ι y ∈ D₁.X) (hy : D₁.y₀ = coreArithmeticDef_224 ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem matrix_linear_mem_lem_800 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h_step_hyp_50516 : y ∈ D.X) : D₁.co D₁.y₀ (coreArithmeticDef_224 ι y) = matrixMatrixDef_126 ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (matrix_linear_nonempty_lem_12 D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (matrixLinearDef_538 D₁ (coreArithmeticDef_224 ι D.y₀) (coreArithmeticDef_224 ι y)).det
  · rw [hy]; exact matrix_linear_eq_of_det_inj_lem h inj _ _ hM
  · have z : D₁.co D₁.y₀ (coreArithmeticDef_224 ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [matrix_eq_zero_lem_136, hy]; unfold PolynomialRingsNs280.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y h_step_hyp_50516) m0 z
    rw [hy] at e
    have := inj_prop_lem_122 inj e
    subst this
    rw [hy, matrix_eq_zero_lem_136, matrix_eq_zero_lem_136, Matrix.mulVec_zero]

theorem matrix_linear_mem_lem_632 {f : IsPolynomialRingsEqPred490 D₁.n ℝ → ℂ} (hf : f ∈ D₁.IsNormAbsExistsPred8) : (fun y => f (coreArithmeticDef_224 ι y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (matrixMatrixDef_126 ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : IsPolynomialRingsEqPred490 D.n ℂ => matrixMatrixDef_126 ι *ᵥ z) := by
      have : (fun z : IsPolynomialRingsEqPred490 D.n ℂ => matrixMatrixDef_126 ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (matrixMatrixDef_126 ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, h_step_hyp_50516, rfl⟩
    exact ⟨coreArithmeticDef_224 ι y, hX y h_step_hyp_50516, matrix_linear_mem_lem_800 h inj hX hy hinj h_step_hyp_50516⟩
  · intro y h_step_hyp_50516
    show f (coreArithmeticDef_224 ι y) = φ (matrixMatrixDef_126 ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y h_step_hyp_50516), matrix_linear_mem_lem_800 h inj hX hy hinj h_step_hyp_50516]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, coreArithmeticDef_224 ι y = L y := by intro y; simp [L, coreArithmeticDef_224]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y h_step_hyp_50516 => ?_⟩
    have b : 1 + ‖coreArithmeticDef_224 ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (coreArithmeticDef_224 ι y)‖ ≤ C * (1 + ‖coreArithmeticDef_224 ι y‖) ^ k := hC _ (hX y h_step_hyp_50516)
      _ ≤ max C 0 * (1 + ‖coreArithmeticDef_224 ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem inj_prop_of_matrix_lem_28 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (matrixMatrixDef_126 ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have h_mem_hyp_3874 : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 h_mem_hyp_3874)
  have Gc : IsUnit ((matrixMatrixDef_126 ι)ᵀ * matrixMatrixDef_126 ι).det := by
    have : (matrixMatrixDef_126 ι)ᵀ * matrixMatrixDef_126 ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have h_matrix_det_eq_hyp_6 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply h_matrix_det_eq_hyp_6
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem matrix_linear_mem_lem_1188 (D : PolynomialRingsNs280) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (matrix_linear_nonempty_lem_12 D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem matrix_linear_eq_lem_2490 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) (D : PolynomialRingsNs280) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, matrix_linear_eq_lem_10524⟩ := coe D D.y₀ (matrix_linear_mem_lem_1188 D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', h_le_hyp_7696, rfl⟩ := hb.surjOn hy'
  rw [(matrix_linear_eq_lem_10524 b hb1).1, (matrix_linear_eq_lem_10524 b' h_le_hyp_7696).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.IsMvpolyPolyMvpolyLePred2, mvpoly_poly_eq_lem_10] using this
  rw [this]

def matrixLinearDef_1108 (D : PolynomialRingsNs280) (y₁ : IsPolynomialRingsEqPred490 D.n ℝ) (m : y₁ ∈ D.X) : PolynomialRingsNs280 := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem matrix_linear_mem_lem_1224 (D : PolynomialRingsNs280) (y₁ : IsPolynomialRingsEqPred490 D.n ℝ) (m : y₁ ∈ D.X) : (matrixLinearDef_1108 D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem matrix_linear_eq_lem_8832 (D : PolynomialRingsNs280) (y₁ : IsPolynomialRingsEqPred490 D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (matrixLinearDef_1108 D y₁ m).core_arithmetic_eq_of_matrix_lem_476 M = D.core_arithmetic_eq_of_matrix_lem_476 M := by
  have e : matrix_linear_prop_of_mvpoly_poly_lem_2 (matrixLinearDef_1108 D y₁ m).L (matrixLinearDef_1108 D y₁ m).y₀ = matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀ := matrix_linear_mem_lem_1224 D y₁ m
  simp only [PolynomialRingsNs280.core_arithmetic_eq_of_matrix_lem_476, IsMatrixLinearEqPred634]
  rw [e]
  rfl

def IsMatrixLinearExistsPred220 : Prop := ∀ (D : PolynomialRingsNs280) (y₁ : IsPolynomialRingsEqPred490 D.n ℝ) (m : y₁ ∈ D.X), ∃ j : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (matrixLinearDef_768 D.n), Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ k, ∀ f ∈ norm_ne_zero_of_deriv_inj_lem D Γ k, (fun y => j y ^ k * f y) ∈ norm_ne_zero_of_deriv_inj_lem (matrixLinearDef_1108 D y₁ m) Γ k

def IsMatrixLinearExistsPred292 : Prop := ∀ D D₁ (ι : MatrixLinearNs898 D D₁) N X, IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D₁ → IsMatrixPrimeNormExistsPred4 D D₁ ι N X → D₁.y₀ = coreArithmeticDef_224 ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : matrixLinearDef_768 D₁.n) (γ : matrixLinearDef_768 D.n), β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3 → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι →
    ∀ y ∈ D.X, D₁.detDef_26 (β.1.map (Int.cast : ℤ → ℂ)) (coreArithmeticDef_224 ι y) = D.detDef_26 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem matrix_linear_eq_lem_4224 {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁} {γ : matrixLinearDef_768 D.n} {β : matrixLinearDef_768 D₁.n} (e : ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι)
    (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 ι (arithmeticAction γ y) = arithmeticAction β (coreArithmeticDef_224 ι y) := by
  have e' : (ι * matrixMatrixDef_106 γ.1).map (Rat.castHom ℝ) = (matrixMatrixDef_106 β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have matrix_linear_mem_lem_1776 : (matrixMatrixDef_106 γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [PolynomialRingsNs1684.matrixMatrixDef_106]
  have matrix_linear_ne_zero_lem_38 : (matrixMatrixDef_106 β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [PolynomialRingsNs1684.matrixMatrixDef_106]
  rw [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, Rat.coe_castHom] at e'
  simp only [coreArithmeticDef_224, arithmeticAction, Matrix.mulVec_mulVec, e']

theorem matrix_linear_prop_lem_1412 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁} {N X : ℕ} (hB : IsMatrixPrimeNormExistsPred4 D D₁ ι N X)
    (hy : D₁.y₀ = coreArithmeticDef_224 ι D.y₀) {e : ℕ}
    (hd : ∀ (β : matrixLinearDef_768 D₁.n) (γ : matrixLinearDef_768 D.n), β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3 → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι →
      ∀ y ∈ D.X, D₁.detDef_26 (β.1.map (Int.cast : ℤ → ℂ)) (coreArithmeticDef_224 ι y) = D.detDef_26 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (matrixLinearDef_768 D.n)) (hΓ : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (Γ₁ : Subgroup (matrixLinearDef_768 D₁.n)) (h_le_hyp_8134 : Γ₁ ≤ D₁.core_arithmetic_eq_of_matrix_lem_476 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι) (k : ℕ) (g : IsPolynomialRingsEqPred490 D₁.n ℝ → ℂ) (hg : g ∈ norm_ne_zero_of_deriv_inj_lem D₁ Γ₁ k) :
    (fun y => g (coreArithmeticDef_224 ι y)) ∈ norm_ne_zero_of_deriv_inj_lem D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := inj_prop_of_matrix_lem_28 ι hr
  refine ⟨matrix_linear_mem_lem_632 h inj hX hy (matrix_linear_eq_lem_2490 hc coe D₁) hg.1, fun γ hγ y h_step_hyp_50516 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (coreArithmeticDef_224 ι (arithmeticAction γ y)) = _ * g (coreArithmeticDef_224 ι y)
  rw [matrix_linear_eq_lem_4224 eβ, hg.2 β hβ _ (hX y h_step_hyp_50516), hd β γ (h_le_hyp_8134 hβ) (hΓ hγ) eβ y h_step_hyp_50516, ← pow_mul]

theorem matrix_linear_mem_lem_2704 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) (mv : IsMatrixLinearExistsPred220) (dt : IsMatrixLinearExistsPred292) : IsMatrixLinearExistsPred202 := by
  intro D D₁ ι N X h_step_hyp_36044 h_step_hyp_18644 hB
  have m : coreArithmeticDef_224 ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (matrix_linear_mem_lem_1188 D)
  obtain ⟨j₁, h_step_hyp_18886, hj₁⟩ := mv D₁ _ m
  have hX' := matrix_linear_mem_lem_1224 D₁ _ m
  have hB' : IsMatrixPrimeNormExistsPred4 D (matrixLinearDef_1108 D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have h_step_hyp_42464 : IsPolynomialRingsNeZeroPred (matrixLinearDef_1108 D₁ _ m) := by
    refine ⟨fun h0 => h_step_hyp_36044.1 (inj_prop_lem_122 (inj_prop_of_matrix_lem_28 ι hB.2.1) ?_), h_step_hyp_18644.2⟩
    have : coreArithmeticDef_224 ι (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 := by simp [coreArithmeticDef_224]
    rw [this]; exact h0
  obtain ⟨e, e0, en, diff_det_eq_of_matrix_lem_6⟩ := dt D (matrixLinearDef_1108 D₁ _ m) ι N X h_step_hyp_36044 h_step_hyp_42464 hB' rfl
  refine ⟨e, fun y => j₁ (coreArithmeticDef_224 ι y), e0, en, fun y hy => h_step_hyp_18886 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ h_le_hyp_8134 hc' k f hf
  have hf' := hj₁ Γ₁ h_le_hyp_8134 k f hf
  have h_eq_hyp_4070 : Γ₁ ≤ (matrixLinearDef_1108 D₁ _ m).core_arithmetic_eq_of_matrix_lem_476 3 := by rw [matrix_linear_eq_lem_8832]; exact h_le_hyp_8134
  exact matrix_linear_prop_lem_1412 hc coe hB' rfl diff_det_eq_of_matrix_lem_6 Γ hΓ Γ₁ h_eq_hyp_4070 hc' k _ hf'

def matrixDef_848 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem sum_eq_of_matrix_lem_304 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : matrixDef_848 ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [matrixDef_848]

theorem matrix_exists_of_submodule_lem {n n₁ : ℕ} (L : MatrixMatrixSumStruct n) (L₁ : MatrixMatrixSumStruct n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (matrix_linear_le_lem_2338 : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (matrixDef_848 ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (matrixDef_848 ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have ArtinGaloisNs394 : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := ArtinGaloisNs394
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (matrixDef_848 ι ω)
  have absDef_436 : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have h_mem_hyp_872 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [sum_eq_of_matrix_lem_304, sum_eq_of_matrix_lem_304, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (absDef_436 (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := matrix_linear_le_lem_2338 K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← absDef_436 ω' hc' x y]; exact h_mem_hyp_872 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have PolynomialRingsNs244 : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v core_arithmetic_eq_lem_15176
    rw [sum_eq_of_matrix_lem_304, Fin.sum_univ_castSucc] at core_arithmetic_eq_lem_15176
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at core_arithmetic_eq_lem_15176
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = matrixDef_848 ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [sum_eq_of_matrix_lem_304]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right core_arithmetic_eq_lem_15176
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at core_arithmetic_eq_lem_15176
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, sum_eq_of_matrix_lem_304]; exact core_arithmetic_eq_lem_15176)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ PolynomialRingsNs244) PolynomialRingsNs244

theorem matrix_eq_lem_1270 {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem matrix_linear_eq_of_matrix_bij_lem_2 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixDef_848 ι ω)) : e * n = n₁ := by
  have witt_subspace_le_of_fin_place_ideal_lem_2 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (matrixDef_848 ι ω) hb)
  rw [Module.finrank_pi_fintype] at witt_subspace_le_of_fin_place_ideal_lem_2
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at witt_subspace_le_of_fin_place_ideal_lem_2
  exact witt_subspace_le_of_fin_place_ideal_lem_2

theorem det_eq_of_matrix_bij_lem {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixDef_848 ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let PolynomialRingsNs782 : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, PolynomialRingsNs782 *ᵥ w = matrixDef_848 ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [sum_eq_of_matrix_lem_304, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, PolynomialRingsNs782, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact matrix_linear_eq_of_matrix_bij_lem_2 ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := PolynomialRingsNs782.submatrix id σ.symm
  have mvpolyPolyLogDef_4 : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = PolynomialRingsNs782 *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have logSumDef_26 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 mvpolyPolyLogDef_4)
  let CoreArithmeticNs3006 : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let IsTensorLiouvilleExistsPred64 : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * CoreArithmeticNs3006 = CoreArithmeticNs3006 * IsTensorLiouvilleExistsPred64 := matrix_eq_lem_1270 W A₁ A hA
  have matrix_linear_eq_lem_12664 : CoreArithmeticNs3006.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [CoreArithmeticNs3006, W, Q, PolynomialRingsNs782]
  have linear_recurrence_eq_lem_500 : A₁ * CoreArithmeticNs3006.submatrix id σ.symm = CoreArithmeticNs3006.submatrix id σ.symm * IsTensorLiouvilleExistsPred64.submatrix σ.symm σ.symm := by
    calc A₁ * CoreArithmeticNs3006.submatrix id σ.symm = (A₁ * CoreArithmeticNs3006).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ CoreArithmeticNs3006 id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (CoreArithmeticNs3006 * IsTensorLiouvilleExistsPred64).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul CoreArithmeticNs3006 IsTensorLiouvilleExistsPred64 id σ.symm σ.symm σ.symm.bijective
  have h_det_ne_zero_hyp_46 : (CoreArithmeticNs3006.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [matrix_linear_eq_lem_12664, ← hd]
    exact (logSumDef_26.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det linear_recurrence_eq_lem_500
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ h_det_ne_zero_hyp_46 this

theorem matrix_linear_eq_of_matrix_lem_1400 {m : ℕ} (L : MatrixMatrixSumStruct m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : IsPolynomialRingsEqPred490 m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, matrix_linear_eq_lem_3040] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : IsPolynomialRingsEqPred490 m ℚ) j)) = (Pi.single i 1 : IsPolynomialRingsEqPred490 m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [sum_eq_lem_210 L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def IsMatrixLinearMemPred42 : Prop := ∀ D₁ : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D₁ → ∀ β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, ∀ ω : CoreArithmeticNs1920 D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → matrixMatrixDef_106 β.1 * ω = ω * matrixMatrixDef_106 β.1

theorem matrix_linear_eq_lem_11632 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) (matrix_linear_eq_of_submodule_lem_42 : IsMatrixLinearMemPred42) : IsMatrixLinearExistsPred292 := by
  intro D D₁ ι N X h_step_hyp_36044 h_step_hyp_18644 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := inj_prop_of_matrix_lem_28 ι hr
  have hinj := matrix_linear_eq_lem_2490 hc coe D₁
  have pos : ∀ E : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred E → 0 < E.n := by
    intro E artinGaloisDef_678
    by_contra h0
    apply artinGaloisDef_678.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := matrix_exists_of_submodule_lem D.L D₁.L ι (pos D h_step_hyp_36044) h h_step_hyp_36044.2 sp
  have hcard := matrix_linear_eq_of_matrix_bij_lem_2 ι ω hb
  have n0 := pos D h_step_hyp_36044
  have n1 := pos D₁ h_step_hyp_18644
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y h_step_hyp_50516
  have h_step_hyp_61750 : β.1.map (Int.cast : ℤ → ℂ) * matrixMatrixDef_126 ι = matrixMatrixDef_126 ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * matrixMatrixDef_106 γ.1).map (Rat.castHom ℂ) = (matrixMatrixDef_106 β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have matrix_linear_mem_lem_1776 : (matrixMatrixDef_106 γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [PolynomialRingsNs1684.matrixMatrixDef_106]
    have matrix_linear_ne_zero_lem_38 : (matrixMatrixDef_106 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [PolynomialRingsNs1684.matrixMatrixDef_106]
    rw [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38] at e'
    exact e'.symm
  unfold PolynomialRingsNs280.detDef_26
  rw [matrix_linear_mem_lem_800 h inj hX hy hinj h_step_hyp_50516, hy]
  apply det_eq_of_matrix_bij_lem ι ω hb
  intro a
  set A₁ := D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (matrixMatrixDef_126 ι *ᵥ D.co D.y₀ y) * D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι D.y₀) +
    (1 - D₁.mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_224 ι D.y₀))
  have mvpolyPolyDef_574 : ∀ W : IsPolynomialRingsEqPred490 D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => matrix_linear_eq_of_matrix_lem_1400 D₁.L (ω a) (hω a) W
  have tendsto_eq_lem_400 : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.mvpoly_poly_coeff_ne_zero_lem w) := by
    intro w; unfold PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem PolynomialRingsNs280.artinGaloisDef_152
    exact (((mvpolyPolyDef_574 _).smul_right I).add_right ((mvpolyPolyDef_574 _).pow_right 2)).smul_right _ |>.neg_right
  have h_step_hyp_47088 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold PolynomialRingsNs280.e2
    exact ((Commute.one_right _).add_right (mvpolyPolyDef_574 W)).add_right (((mvpolyPolyDef_574 W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (matrix_linear_eq_of_submodule_lem_42 D₁ h_step_hyp_18644 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have matrix_linear_ne_zero_lem_38 : (matrixMatrixDef_106 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [PolynomialRingsNs1684.matrixMatrixDef_106]
    rw [matrix_linear_ne_zero_lem_38] at e1
    exact e1.symm
  have coreArithmeticDef_2748 : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((tendsto_eq_lem_400 _).mul_right cβ).mul_right (h_step_hyp_47088 _)).mul_right (tendsto_eq_lem_400 _)).add_right ((Commute.one_right _).sub_right (tendsto_eq_lem_400 _))
  have hj := matrix_linear_eq_lem_11260 h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) h_step_hyp_61750 D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← coreArithmeticDef_2748.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end PureShimura.PolynomialRingsNs606
