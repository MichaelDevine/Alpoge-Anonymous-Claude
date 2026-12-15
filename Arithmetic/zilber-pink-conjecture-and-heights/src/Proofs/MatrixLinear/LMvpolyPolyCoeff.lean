import Proofs.MatrixLinear.PureShimuraPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem mvpoly_poly_coeff_eq_lem_76 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem sum_eq_of_matrix_lem_116 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def matrixDef_478 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem matrix_linear_eq_lem_13338 (x : Fin n → R) : ad L R x = matrixDef_478 L R x := rfl

theorem matrix_linear_eq_lem_4996 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  sum_eq_of_matrix_lem_116 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem matrix_eq_lem_1910 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem matrix_linear_eq_lem_12614 (x y : Fin n → R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, matrix_linear_mem_lem_2370 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [matrix_linear_mem_lem_2370, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem matrix_eq_zero_lem_248 : (matrix_linear_mem_lem_2370 L R)ᵀ = matrix_linear_mem_lem_2370 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem matrix_eq_zero_lem_202 (x : Fin n → R) : (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R + matrix_linear_mem_lem_2370 L R * ad L R x = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614,
    matrix_linear_eq_lem_4996, matrix_linear_eq_lem_4996, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev artinGaloisDef_1108 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem matrix_eq_lem_940 (γ δ : GL (Fin n) ℤ) : artinGaloisDef_1108 R (γ * δ) = artinGaloisDef_1108 R γ * artinGaloisDef_1108 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_1670 : artinGaloisDef_1108 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_linear_eq_lem_8980 (γ : GL (Fin n) ℤ) : artinGaloisDef_1108 R γ * artinGaloisDef_1108 R γ⁻¹ = 1 ∧ artinGaloisDef_1108 R γ⁻¹ * artinGaloisDef_1108 R γ = 1 :=
  ⟨by rw [← matrix_eq_lem_940, mul_inv_cancel, matrix_eq_lem_1670], by rw [← matrix_eq_lem_940, inv_mul_cancel, matrix_eq_lem_1670]⟩

theorem matrix_linear_eq_lem_11240 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) (x : Fin n → R) :
    artinGaloisDef_1108 R γ * ad L R x = ad L R (artinGaloisDef_1108 R γ *ᵥ x) * artinGaloisDef_1108 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, artinGaloisDef_1108 R γ * matrixDef_478 L R (Pi.single i 1) = matrixDef_478 L R (artinGaloisDef_1108 R γ *ᵥ Pi.single i 1) * artinGaloisDef_1108 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * artinGaloisDef_1108 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem matrix_linear_eq_lem_7176 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) (x : Fin n → R) :
    ad L R (artinGaloisDef_1108 R γ *ᵥ x) = artinGaloisDef_1108 R γ * ad L R x * artinGaloisDef_1108 R γ⁻¹ := by rw [matrix_linear_eq_lem_11240 h, mul_assoc, (matrix_linear_eq_lem_8980 γ).1, mul_one]

theorem det_ne_zero_lem_166 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) : (artinGaloisDef_1108 R γ)ᵀ * matrix_linear_mem_lem_2370 L R * artinGaloisDef_1108 R γ = matrix_linear_mem_lem_2370 L R := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_7176 h u, mul_assoc,
    matrix_linear_eq_lem_7176 h v, ← mul_assoc (artinGaloisDef_1108 R γ⁻¹), ← mul_assoc (artinGaloisDef_1108 R γ⁻¹), (matrix_linear_eq_lem_8980 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (matrix_linear_eq_lem_8980 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem det_ne_zero_lem_14 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 L S).det = ((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem matrix_linear_eq_zero_lem_210 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 h) (funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem matrix_inj_exists_lem (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (matrixDef_478 L R)).2 fun _ => matrix_linear_eq_zero_lem_210 h
theorem matrix_linear_exists_of_matrix_lem_38 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (det_ne_zero_lem_14 (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ matrixDef_478 L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = (ad L R x * δ).trace := ⟨(matrix_linear_mem_lem_2370 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, d, matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem matrix_linear_eq_lem_7480 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (matrixDef_478 L R).map_add x y
theorem matrix_linear_eq_lem_7996 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (matrixDef_478 L R).map_sub x y
theorem matrix_linear_eq_lem_11984 (x : Fin n → R) : ad L R (-x) = -ad L R x := (matrixDef_478 L R).map_neg x
theorem matrix_linear_eq_zero_lem_1314 (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (matrixDef_478 L R).map_smul c x
theorem sum_eq_zero_lem_176 : ad L R 0 = 0 := (matrixDef_478 L R).map_zero
theorem sum_mem_lem_2116 {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (matrixDef_478 L R) x s
theorem matrix_linear_eq_lem_128 (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem matrix_linear_eq_lem_2948 (x y : Fin n → R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = y ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x := by rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, trace_mul_comm]
theorem matrix_linear_eq_lem_290 (x : Fin n → R) : (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R = -(matrix_linear_mem_lem_2370 L R * ad L R x) := eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 x)
theorem matrix_eq_lem_1636 (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ v = -(u ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, matrix_linear_eq_lem_290, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def MatrixLinearNs2814 (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (h : MatrixLinearNs2814 L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem MatrixLinearNs2814.mul (h : MatrixLinearNs2814 L g) (h' : MatrixLinearNs2814 L g') : MatrixLinearNs2814 L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem MatrixLinearNs2814.matrix_linear_eq_lem_11628 (h : MatrixLinearNs2814 L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem MatrixLinearNs2814.core_arithmetic_eq_lem_90 (h : MatrixLinearNs2814 L g) (e : g * g' = 1) : MatrixLinearNs2814 L g' := fun x => by
  have := h.matrix_linear_eq_lem_11628 e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem MatrixLinearNs2814.matrix_linear_mem_lem_2370 (h : MatrixLinearNs2814 L g) (e : g * g' = 1) : gᵀ * matrix_linear_mem_lem_2370 L R * g = matrix_linear_mem_lem_2370 L R := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, h.matrix_linear_eq_lem_11628 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem matrix_linear_eq_zero_lem_986 (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := matrix_eq_lem_1910 (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem matrix_linear_eq_lem_1810 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, matrix_linear_eq_lem_11984, matrix_linear_eq_lem_4996] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem matrix_linear_eq_lem_11942 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * matrix_linear_eq_lem_1810 h x
variable (L) in
def matrixDef_210 (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem matrix_eq_lem_2460 : matrixDef_210 L y *ᵥ y = y := by
  rw [matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem MatrixLinearNs2814.matrixDef_210 {g g' : Matrix (Fin n) (Fin n) R} (a : MatrixLinearNs2814 L g) (e : g * g' = 1) : matrixDef_210 L (g *ᵥ y) = g * matrixDef_210 L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [PureShimura.L.matrixDef_210, a.matrix_linear_eq_lem_11628 e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem matrix_linear_eq_lem_4560 : matrixDef_210 L y * matrixDef_210 L y = 1 := by
  simp only [matrixDef_210, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem matrix_linear_eq_lem_8808 : matrixDef_210 L y * ad L R y = -ad L R y := by
  simp only [matrixDef_210, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem matrix_linear_eq_lem_13400 : ad L R y * matrixDef_210 L y = -ad L R y := by
  simp only [matrixDef_210, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem matrix_linear_eq_lem_8440 : MatrixLinearNs2814 L (matrixDef_210 L y) := fun x => by
  have : ad L R (matrixDef_210 L y *ᵥ x) = matrixDef_210 L y * ad L R x * matrixDef_210 L y := by
    simp only [matrixDef_210, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_4996]
    linear_combination (norm := noncomm_ring) -4 * matrix_linear_eq_lem_11942 h x
  rw [this, mul_assoc, matrix_linear_eq_lem_4560 h, mul_one]
end
theorem matrix_eq_lem_400 (x : Fin n → ℝ) : ad L ℂ (mvpoly_poly_eq_lem_10 x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]
theorem matrix_linear_eq_of_matrix_lem_1158 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : mvpoly_poly_eq_lem_10 (A *ᵥ x) = A.map ofReal *ᵥ mvpoly_poly_eq_lem_10 x := by
  ext i; simp [mvpoly_poly_eq_lem_10, mulVec, dotProduct]
theorem matrix_linear_mem_lem_940 : matrix_linear_mem_lem_2370 L ℂ = (matrix_linear_mem_lem_2370 L ℝ).map ofReal := by ext i j; simp [matrix_linear_mem_lem_2370]
theorem matrix_linear_eq_lem_2648 {y : Fin n → ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : ad L ℂ (mvpoly_poly_eq_lem_10 y) ^ 3 = -ad L ℂ (mvpoly_poly_eq_lem_10 y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [matrix_eq_lem_400]; exact this
theorem MatrixLinearNs2814.matrix_linear_nonempty_lem_12 {g g' : Matrix (Fin n) (Fin n) ℝ} (a : MatrixLinearNs2814 L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : g *ᵥ y ∈ matrix_linear_nonempty_lem_12 L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.matrix_linear_eq_lem_11628 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura.matrix_linear_mem_lem_2370 L ℝ * PureShimura.L.matrixDef_210 L y) * g').PosDef at this
    change (-(PureShimura.matrix_linear_mem_lem_2370 L ℝ * PureShimura.L.matrixDef_210 L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.matrixDef_210 e]
    linear_combination (norm := noncomm_ring) (a.core_arithmetic_eq_lem_90 e).matrix_linear_mem_lem_2370 e' * g * PureShimura.L.matrixDef_210 L y * g' - g'ᵀ * PureShimura.matrix_linear_mem_lem_2370 L ℝ * e' * PureShimura.L.matrixDef_210 L y * g'

end PureShimura.L
