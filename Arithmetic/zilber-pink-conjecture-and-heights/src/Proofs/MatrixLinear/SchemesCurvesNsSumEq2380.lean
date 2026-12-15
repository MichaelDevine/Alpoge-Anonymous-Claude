import Mathlib
import Proofs.ArtinGalois.SchemesCurvesNsCoreArithmeticNs1070

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.SchemesCurvesNs
open Matrix

section h_step_hyp_28124
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem sum_eq_lem_2380 (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem sum_eq_lem_972 (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem matrix_linear_eq_lem_13508 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [sum_eq_lem_972, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_320 (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [sum_eq_lem_972, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matrix_linear_eq_lem_620 (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [sum_eq_lem_972, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [sum_eq_lem_2380, Finset.smul_sum, smul_smul]
  rw [sum_eq_lem_972]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_972, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem sum_eq_zero_lem_200 (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_972, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def MatrixLinearStruct264 (_L : MatrixMatrixSumStruct n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance MatrixLinearStruct264.val_fld_2958 : AddCommGroup (MatrixLinearStruct264 L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance MatrixLinearStruct264.val_fld_12 : Module K (MatrixLinearStruct264 L K) := inferInstanceAs (Module K (Fin n → K))
instance MatrixLinearStruct264.val_fld_4156 : FiniteDimensional K (MatrixLinearStruct264 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def matrixLinearDef_572 : (Fin n → K) ≃ₗ[K] MatrixLinearStruct264 L K := LinearEquiv.refl K _

theorem matrix_eq_lem_1020 (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [matrix_linear_eq_lem_13508, Matrix.add_mulVec]

theorem matrix_linear_eq_lem_8866 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [matrix_linear_eq_lem_620, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance MatrixLinearStruct264.val_fld_1372 : LieRing (MatrixLinearStruct264 L K) where
  bracket x y := (matrixLinearDef_572 L K) (ad L K ((matrixLinearDef_572 L K).symm x) *ᵥ (matrixLinearDef_572 L K).symm y)
  add_lie x y z := matrix_eq_lem_1020 L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := sum_eq_zero_lem_200 L K x
  leibniz_lie x y z := matrix_linear_eq_lem_8866 L K x y z

instance MatrixLinearStruct264.val_fld_2334 : LieAlgebra K (MatrixLinearStruct264 L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem matrix_linear_eq_lem_14020 (x y : MatrixLinearStruct264 L K) :
    ⁅x, y⁆ = matrixLinearDef_572 L K (ad L K ((matrixLinearDef_572 L K).symm x) *ᵥ (matrixLinearDef_572 L K).symm y) := rfl

end h_step_hyp_28124

section h_step_hyp_42692
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem matrix_eq_lem_1574 (x y : MatrixLinearStruct264 L K) :
    killingForm K (MatrixLinearStruct264 L K) x y =
      Matrix.trace (ad L K ((matrixLinearDef_572 L K).symm x) * ad L K ((matrixLinearDef_572 L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (MatrixLinearStruct264 L K) x ∘ₗ LieAlgebra.ad K (MatrixLinearStruct264 L K) y =
      (matrixLinearDef_572 L K).conj (Matrix.toLin' (ad L K ((matrixLinearDef_572 L K).symm x) * ad L K ((matrixLinearDef_572 L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((matrixLinearDef_572 L K).symm v) (ad L K ((matrixLinearDef_572 L K).symm x)) (ad L K ((matrixLinearDef_572 L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem matrix_eq_lem_234 (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (matrix_linear_mem_lem_2370 L K *ᵥ y) := by
  have matrix_linear_mem_lem_1702 : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [sum_eq_lem_972, sum_eq_lem_972, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, matrix_linear_mem_lem_1702, smul_eq_mul, dotProduct, Matrix.mulVec,
    matrix_linear_mem_lem_2370, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matrix_linear_eq_lem_5570 (x y : MatrixLinearStruct264 L K) :
    killingForm K (MatrixLinearStruct264 L K) x y = ((matrixLinearDef_572 L K).symm x) ⬝ᵥ (matrix_linear_mem_lem_2370 L K *ᵥ (matrixLinearDef_572 L K).symm y) := by
  rw [matrix_eq_lem_1574]; exact matrix_eq_lem_234 L K _ _

theorem matrix_det_ne_zero_lem_92 (R : Type) [CommRing R] : matrix_linear_mem_lem_2370 L R = (Int.castRingHom R).mapMatrix (matrix_linear_mem_lem_2370 L ℤ) := by
  ext i j; simp [matrix_linear_mem_lem_2370]

theorem det_ne_zero_lem_12 {J : Fin n → ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L ℤ).det ≠ 0 := by
  intro h0
  have hp := matrix_eq_zero_lem_168.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, matrix_det_ne_zero_lem_92, ← RingHom.map_det, h0] at hp
  simp at hp

theorem det_ne_zero_lem_156 {J : Fin n → ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
  rw [matrix_det_ne_zero_lem_92, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (det_ne_zero_lem_12 L matrix_eq_zero_lem_168)

theorem matrix_linear_eq_lem_13644 {J : Fin n → ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) : LieAlgebra.IsKilling K (MatrixLinearStruct264 L K) := by
  have diff_det_eq_of_matrix_lem_6 := det_ne_zero_lem_156 L K matrix_eq_zero_lem_168
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : matrix_linear_mem_lem_2370 L K *ᵥ ((matrixLinearDef_572 L K).symm x) = 0 := by
    funext i
    have := hx (matrixLinearDef_572 L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [matrix_linear_eq_lem_5570, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end h_step_hyp_42692


section h_step_hyp_14272
open Polynomial

theorem matrix_linear_eq_of_matrix_lem_22 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem matrix_linear_eq_of_matrix_lem_202 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem matrix_linear_eq_of_matrix_lem_450 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, matrix_linear_eq_of_matrix_lem_202 P A hA, mul_smul_comm]

theorem matrix_linear_eq_zero_of_matrix_lem_66 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := matrix_linear_eq_of_matrix_lem_450 P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := matrix_linear_eq_of_matrix_lem_450 P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra coeff_ne_zero_of_val_lem
    have := hP.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have core_arithmetic_eq_lem_15176 : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [matrix_linear_eq_of_matrix_lem_22, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [matrix_linear_eq_of_matrix_lem_22,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, core_arithmetic_eq_lem_15176, Matrix.mulVec_zero, dotProduct_zero]

theorem matrix_linear_eq_of_matrix_lem_1370 {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem matrix_linear_prop_of_matrix_lem_86 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra h_eq_hyp_3954
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have h_step_hyp_26376 : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [matrix_linear_eq_of_matrix_lem_1370]
      apply matrix_linear_eq_zero_of_matrix_lem_66 P _ hP hA
      rw [← matrix_linear_eq_of_matrix_lem_1370, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_step_hyp_26376, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero polynomial_rings_eq_lem_1442 hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442) hr0, Polynomial.natDegree_mul polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442,
    Polynomial.natDegree_mul polynomial_rings_eq_lem_1442 hr0] at hle
  apply h_eq_hyp_3954
  have polynomial_rings_eq_lem_774 : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774]
  rfl

theorem matrix_prop_lem_26 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← matrix_linear_eq_of_matrix_lem_1370, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem matrix_linear_eq_zero_of_matrix_lem_16 {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (core_arithmetic_eq_lem_15176 : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact core_arithmetic_eq_lem_15176
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end h_step_hyp_14272


section h_step_hyp_8748
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

def matrixLinearDef_458 {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem matrix_linear_eq_zero_lem_1198 {ι : Type} : matrixLinearDef_458 K (0 : ι → ℚ) = 0 := by funext i; simp [matrixLinearDef_458]

theorem matrix_eq_lem_440 (x : Fin n → ℚ) : ad L K (matrixLinearDef_458 K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [sum_eq_lem_972, matrixLinearDef_458, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem matrix_linear_eq_lem_9916 (x y : Fin n → ℚ) :
    ad L K (matrixLinearDef_458 K x) *ᵥ matrixLinearDef_458 K y = matrixLinearDef_458 K (ad L ℚ x *ᵥ y) := by
  rw [matrix_eq_lem_440]; funext i
  simp [matrixLinearDef_458, Matrix.mulVec, dotProduct, map_sum, map_mul]

def matrixDef_42 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := matrix_linear_eq_lem_13508 L R
  map_smul' := matrix_linear_eq_lem_320 L R

theorem sum_mem_lem_102 {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (matrixDef_42 L K) f s

theorem matrix_linear_eq_lem_8236 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := sum_eq_zero_lem_200 L K (x + y)
  rw [matrix_linear_eq_lem_13508, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, sum_eq_zero_lem_200, sum_eq_zero_lem_200] at h
  linear_combination h

theorem lin_indep_sum_exists_lem_6 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • matrixLinearDef_458 K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, matrixLinearDef_458, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem matrix_linear_eq_zero_of_lin_indep_sum_lem {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • matrixLinearDef_458 K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, matrixLinearDef_458] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem lin_indep_eq_lem_10 {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => matrixLinearDef_458 K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_exists_lem_6 K μ
  have h1 : ∑ k, l k • matrixLinearDef_458 K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixLinearDef_458, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := matrix_linear_eq_zero_of_lin_indep_sum_lem K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [matrixLinearDef_458, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem submodule_mem_lem_12 (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ matrixLinearDef_458 K b = 0) :
    x ∈ Submodule.span K (matrixLinearDef_458 K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_exists_lem_6 K x
  have core_arithmetic_eq_lem_15176 : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • matrixLinearDef_458 K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, sum_mem_lem_102, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matrix_linear_eq_lem_320, Matrix.smul_mulVec, matrix_linear_eq_lem_9916]
    exact matrix_linear_eq_zero_of_lin_indep_sum_lem K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, core_arithmetic_eq_lem_15176 k, rfl⟩)

def submoduleDef_182 (x : Fin n → ℚ) : MatrixLinearStruct264 L K := matrixLinearDef_572 L K (matrixLinearDef_458 K x)

def submoduleDef_92 : Submodule K (MatrixLinearStruct264 L K) := Submodule.span K (submoduleDef_182 L K '' (𝔱 : Set (Fin n → ℚ)))

theorem matrix_linear_eq_zero_lem_298 (x y : Fin n → ℚ) : ⁅submoduleDef_182 L K x, submoduleDef_182 L K y⁆ = submoduleDef_182 L K (ad L ℚ x *ᵥ y) :=
  matrix_linear_eq_lem_9916 L K x y

theorem matrix_linear_eq_zero_lem_460 : submoduleDef_182 L K (0 : Fin n → ℚ) = 0 := by
  show matrixLinearDef_572 L K (matrixLinearDef_458 K 0) = 0
  rw [matrix_linear_eq_zero_lem_1198, map_zero]


theorem matrix_linear_eq_zero_lem_1310 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : MatrixLinearStruct264 L K) (hx : x ∈ submoduleDef_92 L K 𝔱) (hy : y ∈ submoduleDef_92 L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [matrix_linear_eq_zero_lem_298, hab a ha b hb, matrix_linear_eq_zero_lem_460]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def matrixLinearDef_790 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (MatrixLinearStruct264 L K) :=
  { submoduleDef_92 L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [matrix_linear_eq_zero_lem_1310 L K 𝔱 hab x y hx hy]; exact (submoduleDef_92 L K 𝔱).zero_mem }

theorem matrix_linear_eq_zero_lem_1232 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (matrixLinearDef_790 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact matrix_linear_eq_zero_lem_1310 L K 𝔱 hab x y x.2 y.2⟩

theorem matrix_linear_eq_lem_6090 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : submoduleDef_182 L K b ∈ matrixLinearDef_790 L K 𝔱 hab) (j : ℕ) (v : MatrixLinearStruct264 L K) :
    ((LieModule.toEnd K (matrixLinearDef_790 L K 𝔱 hab) (MatrixLinearStruct264 L K) ⟨submoduleDef_182 L K b, hb⟩) ^ j) v =
      matrixLinearDef_572 L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (matrixLinearDef_572 L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show matrixLinearDef_572 L K (ad L K (matrixLinearDef_458 K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (matrixLinearDef_572 L K).symm v)) = _
    rw [matrix_eq_lem_440, Matrix.mulVec_mulVec, ← pow_succ']

theorem matrix_linear_prop_of_matrix_lem_238 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (matrixLinearDef_790 L K 𝔱 hab).IsCartanSubalgebra := by
  have := matrix_linear_eq_zero_lem_1232 L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (MatrixLinearStruct264 L K) (matrixLinearDef_790 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have h_step_hyp_60468 : ∀ b ∈ 𝔱, ad L K ((matrixLinearDef_572 L K).symm x) *ᵥ matrixLinearDef_458 K b = 0 := by
    intro b hb
    have h_mem_hyp_2858 : submoduleDef_182 L K b ∈ matrixLinearDef_790 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨submoduleDef_182 L K b, h_mem_hyp_2858⟩
    rw [matrix_linear_eq_lem_6090 L K 𝔱 hab b h_mem_hyp_2858] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (matrixLinearDef_572 L K)).mp hk
    have h1 := matrix_linear_eq_zero_of_matrix_lem_16 K _ (hss b hb) k _ hk'
    rw [← matrix_eq_lem_440] at h1
    rw [matrix_linear_eq_lem_8236, h1, neg_zero]
  have hx' := submodule_mem_lem_12 L K 𝔱 hc _ h_step_hyp_60468
  have h2 := Submodule.apply_mem_span_image_of_mem_span (matrixLinearDef_572 L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end h_step_hyp_8748


section h_step_hyp_47416
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_linear_eq_lem_8230 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [sum_eq_lem_972]
  simp [Pi.single_apply]

theorem matrix_linear_eq_lem_6490 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R = -(matrix_linear_mem_lem_2370 L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← matrix_linear_eq_lem_8230 L R i, ← matrix_linear_eq_lem_620, sum_eq_lem_972]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, matrix_linear_mem_lem_2370 L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [matrix_linear_mem_lem_2370, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem matrix_linear_eq_of_matrix_lem_56 (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * matrix_linear_mem_lem_2370 L ℝ = -(matrix_linear_mem_lem_2370 L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have norm_le_lem_26 : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, norm_le_lem_26.eq]

theorem matrix_prop_of_submodule_lem (J : Fin n → ℝ) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply matrix_prop_lem_26 _ _ K
  apply matrix_linear_prop_of_matrix_lem_86 _ _ matrix_eq_zero_lem_168.2
  have hz : ad L ℝ (matrixLinearDef_458 ℝ b) *ᵥ J = 0 := by
    clear matrix_eq_zero_lem_168
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = matrixLinearDef_458 ℝ a := by funext i; simp [matrixLinearDef_458]
      rw [e, matrix_linear_eq_lem_9916, hab b hb a ha, matrix_linear_eq_zero_lem_1198]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (matrixLinearDef_458 ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (matrixLinearDef_458 ℝ b) := by
    have := matrix_linear_eq_lem_620 L ℝ (matrixLinearDef_458 ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [sum_eq_lem_972]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := matrix_linear_eq_of_matrix_lem_56 L J _ (matrix_linear_eq_lem_6490 L ℝ _) hcomm
  rwa [matrix_eq_lem_440] at this

end h_step_hyp_47416


section finrank_submodule_card_eq_lem_2
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {matrixDef_200 : Type} [LieRing matrixDef_200] [LieAlgebra K matrixDef_200] [LieAlgebra.IsKilling K matrixDef_200]
  [FiniteDimensional K matrixDef_200] (H : LieSubalgebra K matrixDef_200) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H matrixDef_200]

theorem finrank_submodule_prop_of_sum_lem :
    finrank K matrixDef_200 = ∑ χ : Weight K H matrixDef_200, finrank K ((genWeightSpace matrixDef_200 χ : LieSubmodule K H matrixDef_200) : Submodule K matrixDef_200) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H matrixDef_200 => ((genWeightSpace matrixDef_200 χ : LieSubmodule K H matrixDef_200) : Submodule K matrixDef_200)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H matrixDef_200), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace matrixDef_200 χ : LieSubmodule K H matrixDef_200) : Submodule K matrixDef_200))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrank_submodule_card_eq_lem_2 [Nontrivial H] :
    finrank K matrixDef_200 = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H matrixDef_200 => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace matrixDef_200 (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K matrixDef_200 H
  haveI : Nontrivial (genWeightSpace matrixDef_200 (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrank_submodule_prop_of_sum_lem H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H matrixDef_200))]
  congr 1
  · show finrank K ((genWeightSpace matrixDef_200 (0 : H → K) : LieSubmodule K H matrixDef_200) : Submodule K matrixDef_200) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H matrixDef_200)}) = Finset.univ.filter (fun χ : Weight K H matrixDef_200 => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end finrank_submodule_card_eq_lem_2


section h_step_hyp_14748
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {matrixDef_200 : Type} [LieRing matrixDef_200] [LieAlgebra K matrixDef_200] [LieAlgebra.IsKilling K matrixDef_200]
  [FiniteDimensional K matrixDef_200] (H : LieSubalgebra K matrixDef_200) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H matrixDef_200]

def IsMatrixLinearNePred2 : Finset (Weight K H matrixDef_200) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H matrixDef_200) χ < Fintype.equivFin (Weight K H matrixDef_200) (-χ))

theorem matrix_linear_ne_lem_90 (χ : Weight K H matrixDef_200) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H matrixDef_200 => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem matrix_linear_mem_lem_138 (χ : Weight K H matrixDef_200) (h : χ ∈ IsMatrixLinearNePred2 H) : χ.IsNonZero := by
  simp only [IsMatrixLinearNePred2, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem matrix_linear_mem_lem_1652 (χ : Weight K H matrixDef_200) (h : χ.IsNonZero) : χ ∈ IsMatrixLinearNePred2 H ∨ -χ ∈ IsMatrixLinearNePred2 H := by
  have coeff_ne_zero_of_val_lem := matrix_linear_ne_lem_90 H χ h
  rcases lt_or_gt_of_ne (fun e => coeff_ne_zero_of_val_lem ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [IsMatrixLinearNePred2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [IsMatrixLinearNePred2, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem card_eq_lem_164 (χ : Weight K H matrixDef_200) (h1 : χ ∈ IsMatrixLinearNePred2 H) (h2 : -χ ∈ IsMatrixLinearNePred2 H) : False := by
  simp only [IsMatrixLinearNePred2, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem card_eq_lem_124 :
    (Finset.univ.filter (fun χ : Weight K H matrixDef_200 => χ.IsNonZero)).card = 2 * (IsMatrixLinearNePred2 H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H matrixDef_200 => χ.IsNonZero) =
      IsMatrixLinearNePred2 H ∪ (IsMatrixLinearNePred2 H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases matrix_linear_mem_lem_1652 H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact matrix_linear_mem_lem_138 H χ h'
      · exact (matrix_linear_mem_lem_138 H ψ hψ).neg
  have hd : Disjoint (IsMatrixLinearNePred2 H) ((IsMatrixLinearNePred2 H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact card_eq_lem_164 H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem finrank_submodule_card_eq_lem [Nontrivial H] (hn : finrank K matrixDef_200 = 3 * finrank K H.toSubmodule) :
    (IsMatrixLinearNePred2 H).card = finrank K H.toSubmodule := by
  have := finrank_submodule_card_eq_lem_2 H
  rw [card_eq_lem_124] at this
  omega

theorem submodule_le_lem_232 :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : IsMatrixLinearNePred2 H => Weight.toLinear K H matrixDef_200 (σ : Weight K H matrixDef_200))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := matrixDef_200) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases matrix_linear_mem_lem_1652 H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H matrixDef_200 χ = -(Weight.toLinear K H matrixDef_200 (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem lin_indep_eq_of_finrank_submodule_lem [Nontrivial H] (hn : finrank K matrixDef_200 = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : IsMatrixLinearNePred2 H => Weight.toLinear K H matrixDef_200 (σ : Weight K H matrixDef_200)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (submodule_le_lem_232 H)
  rw [Fintype.card_coe, finrank_submodule_card_eq_lem H hn, Subspace.dual_finrank_eq]
  rfl

theorem matrix_linear_ne_of_finrank_submodule_lem [Nontrivial H] (hn : finrank K matrixDef_200 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H matrixDef_200)
    (hσ : σ ∈ IsMatrixLinearNePred2 H) (hτ : τ ∈ IsMatrixLinearNePred2 H) (coeff_ne_zero_of_val_lem : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H matrixDef_200) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (IsMatrixLinearNePred2 H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, finrank_submodule_card_eq_lem H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (IsMatrixLinearNePred2 H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (lin_indep_eq_of_finrank_submodule_lem H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H matrixDef_200 (κ : Weight K H matrixDef_200) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : IsMatrixLinearNePred2 H) ≠ ⟨τ, hτ⟩ := fun e => coeff_ne_zero_of_val_lem (congrArg Subtype.val e)
  have key : ∀ (ρ : IsMatrixLinearNePred2 H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H matrixDef_200) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases h_step_hyp_59096 : ρ = ⟨τ, hτ⟩
    · subst h_step_hyp_59096
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [h_step_hyp_59096, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases matrix_linear_mem_lem_1652 H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply card_eq_lem_164 H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply coeff_ne_zero_of_val_lem
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem matrix_linear_eq_zero_of_finrank_submodule_lem [Nontrivial H] (hn : finrank K matrixDef_200 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H matrixDef_200)
    (hσ : σ ∈ IsMatrixLinearNePred2 H) (hτ : τ ∈ IsMatrixLinearNePred2 H) (coeff_ne_zero_of_val_lem : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have h_le_hyp_11494 : (σ : H → K) ≠ 0 := matrix_linear_mem_lem_138 H σ hσ
  have h_step_hyp_5378 : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr h_le_hyp_11494
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ h_le_hyp_11494
    have h2 : genWeightSpace matrixDef_200 ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact matrix_linear_ne_of_finrank_submodule_lem H hn σ τ hσ hτ coeff_ne_zero_of_val_lem 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot matrixDef_200 (σ : H → K) τ h_le_hyp_11494).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ h_step_hyp_5378
    have h2 : genWeightSpace matrixDef_200 ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact matrix_linear_ne_of_finrank_submodule_lem H hn σ τ hσ hτ coeff_ne_zero_of_val_lem (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot matrixDef_200 (-(σ : H → K)) τ h_step_hyp_5378).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end h_step_hyp_14748


section h_step_hyp_8648
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem lin_indep_prop_lem_76 {K matrixDef_200 : Type} [Field K] [CharZero K] [LieRing matrixDef_200] [LieAlgebra K matrixDef_200] {r : ℕ}
    (e : Fin r × Fin 3 → matrixDef_200)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have norm_le_lem_26 : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, norm_le_lem_26, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, norm_le_lem_26, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact norm_le_lem_26 τ

variable {K : Type} [Field K] [CharZero K] {matrixDef_200 : Type} [LieRing matrixDef_200] [LieAlgebra K matrixDef_200] [LieAlgebra.IsKilling K matrixDef_200]
  [FiniteDimensional K matrixDef_200] (H : LieSubalgebra K matrixDef_200) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H matrixDef_200]

theorem finrank_submodule_exists_lem [Nontrivial H] (hn : finrank K matrixDef_200 = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K matrixDef_200) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : matrixDef_200), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : matrixDef_200), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := finrank_submodule_card_eq_lem H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ IsMatrixLinearNePred2 H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H matrixDef_200 := fun σ => (eqv σ : Weight K H matrixDef_200)
  have h_step_hyp_2708 : ∀ σ, α σ ∈ IsMatrixLinearNePred2 H := fun σ => (eqv σ).2
  have h_inj_hyp_254 : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 core_arithmetic_le_lem_5742 polynomial_rings_eq_lem_5442 h_le_hyp_2982 h_step_hyp_62626 using fun σ => exists_isSl2Triple_of_weight_isNonZero (matrix_linear_mem_lem_138 H _ (h_step_hyp_2708 σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨h_le_hyp_2982 σ, (polynomial_rings_eq_lem_5442 σ).e_ne_zero⟩
  have hx2 : ∀ σ, core_arithmetic_le_lem_5742 σ ∈ rootSpace H (-(α σ)) ∧ core_arithmetic_le_lem_5742 σ ≠ 0 := fun σ => ⟨h_step_hyp_62626 σ, (polynomial_rings_eq_lem_5442 σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → matrixDef_200 := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : matrixDef_200)
  have discrLogAbsDef_4 : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have h_step_hyp_18170 : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (matrix_linear_mem_lem_138 H _ (h_step_hyp_2708 σ))
    · exact matrix_linear_eq_zero_of_finrank_submodule_lem H hn _ _ (h_step_hyp_2708 σ) (h_step_hyp_2708 τ) (fun e => h (h_inj_hyp_254 e))
  have hact : ∀ σ (x : matrixDef_200) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : matrixDef_200), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → matrixDef_200 := fun i => ![x0 i.1, hh i.1, core_arithmetic_le_lem_5742 i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, h_step_hyp_18170]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (discrLogAbsDef_4 σ) _ (discrLogAbsDef_4 τ)]
      simp
    · show ⁅hh σ, core_arithmetic_le_lem_5742 τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, h_step_hyp_18170]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := lin_indep_prop_lem_76 e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K matrixDef_200 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact discrLogAbsDef_4 σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, core_arithmetic_le_lem_5742 σ⁆ = (2 : K) • hh σ
    rw [(polynomial_rings_eq_lem_5442 σ).lie_e_f, (polynomial_rings_eq_lem_5442 σ).h_eq_coroot (matrix_linear_mem_lem_138 H _ (h_step_hyp_2708 σ)) (h_le_hyp_2982 σ) (h_step_hyp_62626 σ)]
    simp only [hh, smul_smul]
    norm_num

end h_step_hyp_8648


section h_step_hyp_38956
open LieModule LieAlgebra Module

theorem sum_mem_lem_1300 : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem sum_mem_lem_1076 {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    matrixLinearDef_458 K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • matrixLinearDef_458 K (v j) := by
  funext i
  simp [matrixLinearDef_458, map_sum, map_mul, Finset.sum_apply]

theorem finrank_submodule_eq_lem_20 (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (matrixLinearDef_790 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => submoduleDef_182 L K (b j : Fin n → ℚ)) := by
    have h1 := lin_indep_eq_lem_10 K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (matrixLinearDef_572 L K).toLinearMap (LinearEquiv.ker _)
  have h_mem_hyp_2074 : Submodule.span K (Set.range fun j => submoduleDef_182 L K (b j : Fin n → ℚ)) = submoduleDef_92 L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [submoduleDef_92, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : submoduleDef_182 L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • submoduleDef_182 L K (b j : Fin n → ℚ) := by
        show matrixLinearDef_572 L K (matrixLinearDef_458 K x) = _
        conv_lhs => rw [← hs]
        rw [sum_mem_lem_1076, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (submoduleDef_92 L K 𝔱) = _
  rw [← h_mem_hyp_2074, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_exists_lem_54 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (MatrixLinearStruct264 D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → MatrixLinearStruct264 D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ submoduleDef_92 D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : MatrixLinearStruct264 D.L (algebraicClosure ℚ ℂ)), x ∈ submoduleDef_92 D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := sum_mem_lem_1300
  have := matrix_linear_eq_lem_13644 D.L (algebraicClosure ℚ ℂ) D.mem
  have := matrix_linear_prop_of_matrix_lem_238 D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => matrix_prop_of_submodule_lem D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := finrank_submodule_eq_lem_20 D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (MatrixLinearStruct264 D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := finrank_submodule_exists_lem (matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => matrix_linear_eq_zero_lem_1310 D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ matrixLinearDef_790 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end h_step_hyp_38956

section h_step_hyp_134
open Module
variable {K : Type} [Field K] [CharZero K] {matrixDef_200 : Type} [LieRing matrixDef_200] [LieAlgebra K matrixDef_200] {r : ℕ}

abbrev IsMatrixLinearEqZeroPred44 (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem matrix_linear_eq_zero_lem_164 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem matrix_linear_ne_zero_lem_848 : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem matrix_linear_ne_zero_lem_84 {σ : Fin r} {i : Fin r × Fin 3} (h : IsMatrixLinearEqZeroPred44 K σ i ≠ 0) : σ = i.1 := by
  unfold IsMatrixLinearEqZeroPred44 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem abs_ne_zero_lem_210 (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases matrix_linear_eq_zero_lem_164 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [matrix_linear_ne_zero_lem_848]; norm_num

theorem matrix_linear_eq_lem_4460 (s : Fin r) (i : Fin r × Fin 3) (h : IsMatrixLinearEqZeroPred44 K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold IsMatrixLinearEqZeroPred44 at h
  split_ifs at h with hst
  · subst hst
    rcases matrix_linear_eq_zero_lem_164 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [matrix_linear_ne_zero_lem_848] at h; norm_num at h
  · norm_num at h

theorem matrix_linear_eq_lem_12702 (s : Fin r) (i : Fin r × Fin 3) (h : IsMatrixLinearEqZeroPred44 K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold IsMatrixLinearEqZeroPred44 at h
  split_ifs at h with hst
  · subst hst
    rcases matrix_linear_eq_zero_lem_164 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem matrix_linear_eq_lem_576 (e : Basis (Fin r × Fin 3) K matrixDef_200) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (v : matrixDef_200) (l : Fin r → K) (core_arithmetic_eq_lem_15176 : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : IsMatrixLinearEqZeroPred44 K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * IsMatrixLinearEqZeroPred44 K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (core_arithmetic_eq_lem_15176 σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (IsMatrixLinearEqZeroPred44 K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem matrix_linear_eq_lem_5004 (e : Basis (Fin r × Fin 3) K matrixDef_200) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : matrixDef_200 →ₗ[K] matrixDef_200) (hw : ∀ x y : matrixDef_200, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have matrix_linear_le_lem_796 : ∀ (k : Fin 3) (c : K), IsMatrixLinearEqZeroPred44 K s (s, k) = c → (∀ i, IsMatrixLinearEqZeroPred44 K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have core_arithmetic_eq_lem_15176 : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = IsMatrixLinearEqZeroPred44 K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra coeff_ne_zero_of_val_lem
      exact hi (huniq i ((matrix_linear_eq_lem_576 e ht _ _ core_arithmetic_eq_lem_15176 i coeff_ne_zero_of_val_lem s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := matrix_linear_le_lem_796 0 1 (by simp [IsMatrixLinearEqZeroPred44]) (fun i hi => matrix_linear_eq_lem_4460 s i hi)
  have h2 := matrix_linear_le_lem_796 2 (-1) (by simp only [IsMatrixLinearEqZeroPred44]; rw [matrix_linear_ne_zero_lem_848]; norm_num)
    (fun i hi => matrix_linear_eq_lem_12702 s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have coeff_ne_zero_of_val_lem : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [h_ne_hyp_266, h2, lie_smul, h_ne_hyp_266, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective matrixDef_200 (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, h_ne_hyp_266]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have core_arithmetic_eq_lem_23628 := smul_left_injective K coeff_ne_zero_of_val_lem h1
    linear_combination (-(1 : K) / 2) * core_arithmetic_eq_lem_23628
  intro k
  rcases matrix_linear_eq_zero_lem_164 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem matrix_linear_exists_lem_1336 (e : Basis (Fin r × Fin 3) K matrixDef_200) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases matrix_linear_eq_zero_lem_164 a with rfl | rfl | rfl <;> rcases matrix_linear_eq_zero_lem_164 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [IsMatrixLinearEqZeroPred44]⟩
  · exact ⟨2, 1, h_ne_hyp_266 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [IsMatrixLinearEqZeroPred44]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [IsMatrixLinearEqZeroPred44]; rw [matrix_linear_ne_zero_lem_848]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, h_ne_hyp_266, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [IsMatrixLinearEqZeroPred44]; rw [matrix_linear_ne_zero_lem_848]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem matrix_linear_eq_zero_lem_1418 (e : Basis (Fin r × Fin 3) K matrixDef_200) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [IsMatrixLinearEqZeroPred44, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [IsMatrixLinearEqZeroPred44, Ne.symm hst]
  have core_arithmetic_eq_lem_15176 : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (IsMatrixLinearEqZeroPred44 K σ (s, a) + IsMatrixLinearEqZeroPred44 K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := matrix_linear_eq_lem_576 e ht _ _ core_arithmetic_eq_lem_15176 i hi
  have h1 : IsMatrixLinearEqZeroPred44 K s i ≠ 0 := by
    rw [j s]; simp only [IsMatrixLinearEqZeroPred44, if_neg hst, add_zero]; exact abs_ne_zero_lem_210 a ha
  have h2 : IsMatrixLinearEqZeroPred44 K t i ≠ 0 := by
    rw [j t]; simp only [IsMatrixLinearEqZeroPred44, if_neg (Ne.symm hst), zero_add]; exact abs_ne_zero_lem_210 b hb
  exact hst ((matrix_linear_ne_zero_lem_84 h1).trans (matrix_linear_ne_zero_lem_84 h2).symm)

def matrixLinearDef_300 (e : Basis (Fin r × Fin 3) K matrixDef_200) (s : Fin r) : matrixDef_200 →ₗ[K] matrixDef_200 :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem matrix_linear_eq_lem_5986 (e : Basis (Fin r × Fin 3) K matrixDef_200) (s : Fin r) (i : Fin r × Fin 3) :
    matrixLinearDef_300 e s (e i) = if i.1 = s then e i else 0 := by
  rw [matrixLinearDef_300, Basis.constr_basis]

theorem matrix_linear_eq_lem_7434 (e : Basis (Fin r × Fin 3) K matrixDef_200) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : matrixDef_200) :
    matrixLinearDef_300 e s ⁅x, y⁆ = ⁅x, matrixLinearDef_300 e s y⁆ := by
  have hb : ∀ i j, matrixLinearDef_300 e s ⁅e i, e j⁆ = ⁅e i, matrixLinearDef_300 e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [matrix_linear_eq_lem_5986]
    by_cases h_ne_hyp_304 : t = t'
    · subst h_ne_hyp_304
      obtain ⟨c, m, abs_eq_lem_1044⟩ := matrix_linear_exists_lem_1336 e ht h_ne_hyp_266 t a b
      rw [abs_eq_lem_1044, map_smul, matrix_linear_eq_lem_5986]
      by_cases primeSpectrumIdealPrimeDef : t = s
      · subst primeSpectrumIdealPrimeDef; simp [abs_eq_lem_1044]
      · simp [primeSpectrumIdealPrimeDef]
    · rw [matrix_linear_eq_zero_lem_1418 e ht t t' h_ne_hyp_304 a b, map_zero]
      split_ifs <;> simp [matrix_linear_eq_zero_lem_1418 e ht t t' h_ne_hyp_304 a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end h_step_hyp_134

section h_step_hyp_57878
open Module
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem matrix_linear_eq_lem_6788 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [sum_eq_lem_972, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def submoduleMatrixDef_10 : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem matrix_linear_iff_of_matrix_lem_56 (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ submoduleMatrixDef_10 L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem matrix_linear_eq_of_matrix_lem_1304 {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [sum_eq_lem_972, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem matrix_linear_eq_lem_5372 (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem matrix_linear_eq_of_matrix_lem_124 (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ submoduleMatrixDef_10 L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [matrix_linear_eq_lem_5372 L K, ← Matrix.map_mul, ← Matrix.map_mul, (matrix_linear_iff_of_matrix_lem_56 L W).mp hW i]

def matrixMatrixDef_122 (P : Matrix (Fin n) (Fin n) K) : MatrixLinearStruct264 L K →ₗ[K] MatrixLinearStruct264 L K :=
  (matrixLinearDef_572 L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrixLinearDef_572 L K).symm.toLinearMap

theorem matrix_linear_eq_of_matrix_lem_32 (P : Matrix (Fin n) (Fin n) K) (v : MatrixLinearStruct264 L K) :
    matrixMatrixDef_122 L K P v = matrixLinearDef_572 L K (P *ᵥ (matrixLinearDef_572 L K).symm v) := rfl

theorem matrix_linear_eq_of_matrix_lem_994 (c : K) (P : Matrix (Fin n) (Fin n) K) (v : MatrixLinearStruct264 L K) :
    matrixMatrixDef_122 L K (c • P) v = c • matrixMatrixDef_122 L K P v := by
  rw [matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, Matrix.smul_mulVec, map_smul]

def matrixDef_296 (v : MatrixLinearStruct264 L K) : Matrix (Fin n) (Fin n) K →ₗ[K] MatrixLinearStruct264 L K where
  toFun P := matrixMatrixDef_122 L K P v
  map_add' P Q := by rw [matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [matrix_linear_eq_of_matrix_lem_994, RingHom.id_apply]

theorem matrix_linear_eq_of_matrix_lem_708 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : MatrixLinearStruct264 L K) :
    matrixMatrixDef_122 L K P ⁅x, y⁆ = ⁅x, matrixMatrixDef_122 L K P y⁆ := by
  rw [matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_lem_14020, matrix_linear_eq_lem_14020, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrix_linear_eq_of_matrix_lem_1304 L P hP]

theorem matrix_eq_lem_1716 (f : MatrixLinearStruct264 L K →ₗ[K] MatrixLinearStruct264 L K) (hf : ∀ x y : MatrixLinearStruct264 L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, matrixMatrixDef_122 L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((matrixLinearDef_572 L K).symm.toLinearMap ∘ₗ f ∘ₗ (matrixLinearDef_572 L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [matrix_linear_eq_of_matrix_lem_32, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (matrixLinearDef_572 L K (Pi.single i 1)) (matrixLinearDef_572 L K y)
    simp only [matrix_linear_eq_lem_14020, LinearEquiv.symm_apply_apply, matrix_linear_eq_lem_8230] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem matrix_sum_exists_lem_2 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ submoduleMatrixDef_10 L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, core_arithmetic_eq_lem_15176⟩ := lin_indep_sum_exists_lem_6 K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have h_step_hyp_10226 : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun core_arithmetic_eq_lem_15176 (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixLinearDef_458] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, h_step_hyp_10226⟩
  rw [matrix_linear_iff_of_matrix_lem_56]
  intro i
  have hC := matrix_linear_eq_lem_5372 L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [h_step_hyp_10226, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := matrix_linear_eq_zero_of_lin_indep_sum_lem K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, matrixLinearDef_458, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem matrix_exists_lem_52 (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (MatrixLinearStruct264 L K))

def matrixDef_578 (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (matrixMatrixDef_122 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, matrix_linear_eq_of_matrix_lem_32, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, matrix_linear_eq_of_matrix_lem_994, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem matrix_linear_eq_of_matrix_lem_186 (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    matrixDef_578 e s W = e.repr (matrixMatrixDef_122 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem matrix_linear_exists_lem_1402 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ submoduleMatrixDef_10 L, matrixDef_578 e s W ≠ matrixDef_578 e t W := by
  obtain ⟨P, hPf, hPc⟩ := matrix_eq_lem_1716 L K (matrixLinearDef_300 e s) (matrix_linear_eq_lem_7434 e ht h_ne_hyp_266 s)
  obtain ⟨d, l, V, hV, h_step_hyp_10226⟩ := matrix_sum_exists_lem_2 L K P hPc
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have key : ∀ u : Fin r, matrixLinearDef_300 e s (e (u, 0)) = (∑ k, l k * matrixDef_578 e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, h_step_hyp_10226]
    have h1 := map_sum (matrixDef_296 L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrixDef_296, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_linear_eq_of_matrix_lem_994, matrix_linear_eq_lem_5004 e ht h_ne_hyp_266 _ (matrix_linear_eq_of_matrix_lem_708 L K _ (matrix_linear_eq_of_matrix_lem_124 L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have h_ne_hyp_304 := key t
  rw [matrix_linear_eq_lem_5986, if_pos rfl] at hs
  rw [matrix_linear_eq_lem_5986, if_neg (Ne.symm hst)] at h_ne_hyp_304
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * matrixDef_578 e t (V k)) = 0 := by
    rcases smul_eq_zero.mp h_ne_hyp_304.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have matrix_linear_eq_lem_12938 : (∑ k, l k * matrixDef_578 e s (V k)) = ∑ k, l k * matrixDef_578 e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [core_arithmetic_eq_lem_7230 (V k) (hV k)]
  rw [matrix_linear_eq_lem_12938, c2] at c1
  exact one_ne_zero c1

theorem matrix_linear_ne_lem_128 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ submoduleMatrixDef_10 L, ∀ s t : Fin r, s ≠ t → matrixDef_578 e s W ≠ matrixDef_578 e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (submoduleMatrixDef_10 L) := fun q =>
    LinearMap.ker ((matrixDef_578 e q.1.1 - matrixDef_578 e q.1.2).comp (submoduleMatrixDef_10 L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_1402 e ht h_ne_hyp_266 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : submoduleMatrixDef_10 L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact coeff_ne_zero_of_val_lem h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem matrix_inj_exists_lem_2 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = IsMatrixLinearEqZeroPred44 K σ i • e i)
    (h_ne_hyp_266 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, matrixMatrixDef_122 L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := matrix_linear_ne_lem_128 e ht h_ne_hyp_266
  obtain ⟨N, ω, hN, hω⟩ := matrix_exists_lem_52 W
  have val_fld_532 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have h_eq_hyp_6364 : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * matrixDef_578 e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ val_fld_532 h)
  · intro x
    have h_step_hyp_42952 := matrix_linear_eq_of_matrix_lem_1304 L W ((matrix_linear_iff_of_matrix_lem_56 L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have h_step_hyp_54674 : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using matrix_linear_eq_lem_6788 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, h_step_hyp_54674, smul_mul_assoc, mul_smul_comm, h_step_hyp_42952]
  · rintro ⟨s, k⟩
    have hs := matrix_linear_eq_lem_5004 e ht h_ne_hyp_266 (matrixMatrixDef_122 L K (W.map (algebraMap ℚ K)))
      (matrix_linear_eq_of_matrix_lem_708 L K _ (matrix_linear_eq_of_matrix_lem_124 L K W hW)) s k
    rw [h_eq_hyp_6364, matrix_linear_eq_of_matrix_lem_994, hs, smul_smul]
    rfl

end h_step_hyp_57878

section h_step_hyp_38836
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def IsLinIndepSumExistsPred {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem lin_indep_sum_exists_lem_4 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • IsLinIndepSumExistsPred (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, IsLinIndepSumExistsPred, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem matrix_linear_prop_of_lin_indep_sum_lem_2 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • IsLinIndepSumExistsPred (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, IsLinIndepSumExistsPred] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem lin_indep_eq_lem_70 {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => IsLinIndepSumExistsPred (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_exists_lem_4 (F := F) μ
  have h1 : ∑ k, l k • IsLinIndepSumExistsPred (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IsLinIndepSumExistsPred, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := matrix_linear_prop_of_lin_indep_sum_lem_2 l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [IsLinIndepSumExistsPred, h3]

theorem matrix_linear_prop_of_matrix_lem_156 {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ IsLinIndepSumExistsPred (K := K) v = IsLinIndepSumExistsPred (K := K) (A *ᵥ v) := by
  funext i
  simp [IsLinIndepSumExistsPred, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem matrix_linear_eq_lem_10902 {m : Type} (c : F) (v : m → F) : IsLinIndepSumExistsPred (K := K) (c • v) = algebraMap F K c • IsLinIndepSumExistsPred (K := K) v := by
  funext i; simp [IsLinIndepSumExistsPred]

theorem matrix_linear_eq_lem_2940 {m : Type} (v w : m → F) : IsLinIndepSumExistsPred (K := K) (v + w) = IsLinIndepSumExistsPred (K := K) v + IsLinIndepSumExistsPred (K := K) w := by
  funext i; simp [IsLinIndepSumExistsPred]

theorem matrix_linear_eq_lem_7776 {m : Type} (v : m → F) : IsLinIndepSumExistsPred (K := K) (-v) = -IsLinIndepSumExistsPred (K := K) v := by
  funext i; simp [IsLinIndepSumExistsPred]

theorem matrix_eq_zero_lem_118 {m : Type} : IsLinIndepSumExistsPred (K := K) (0 : m → F) = 0 := by
  funext i; simp [IsLinIndepSumExistsPred]

theorem matrix_linear_eq_of_matrix_lem_1146 {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => IsLinIndepSumExistsPred (K := K) (b j : m → F)) :=
    lin_indep_eq_lem_70 (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span K (Set.range fun j => IsLinIndepSumExistsPred (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (b j).2
      refine ⟨IsLinIndepSumExistsPred (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [matrix_linear_prop_of_matrix_lem_156]
      rw [show A *ᵥ v = (b j : m → F) from core_arithmetic_eq_lem_15176]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have h_step_hyp_33510 : ∀ i, (Pi.single i (1 : K) : m → K) = IsLinIndepSumExistsPred (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [IsLinIndepSumExistsPred]
        · simp [IsLinIndepSumExistsPred, Pi.single_apply, h]
      have h_step_hyp_13652 : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • IsLinIndepSumExistsPred (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [h_step_hyp_13652]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, h_step_hyp_33510, matrix_linear_prop_of_matrix_lem_156]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : IsLinIndepSumExistsPred (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • IsLinIndepSumExistsPred (K := K) (b j : m → F) := by
        funext t; simp [IsLinIndepSumExistsPred, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_eq_card hli, Fintype.card_fin]

end h_step_hyp_38836

section h_step_hyp_62478
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem matrix_linear_prop_lem_238 {n : ℕ} (L : MatrixMatrixSumStruct n) (x : Fin n → 𝕜) :
    ad L ℂ (IsLinIndepSumExistsPred (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (matrix_linear_eq_lem_6788 L (algebraMap 𝕜 ℂ) x).symm

theorem matrix_linear_eq_lem_6268 {n : ℕ} (L : MatrixMatrixSumStruct n) (y : Fin n → ℚ) :
    mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y) = IsLinIndepSumExistsPred (K := ℂ) ((matrixLinearDef_572 L 𝕜).symm (submoduleDef_182 L 𝕜 y)) := by
  funext j
  simp only [submoduleDef_182, LinearEquiv.symm_apply_apply, IsLinIndepSumExistsPred, matrixLinearDef_458, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem matrix_linear_prop_of_submodule_lem_42 {n : ℕ} (L : MatrixMatrixSumStruct n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : MatrixLinearStruct264 L 𝕜)
    (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_92 L 𝕜 𝔱) : IsLinIndepSumExistsPred (K := ℂ) ((matrixLinearDef_572 L 𝕜).symm v) ∈ core_arithmetic_le_lem 𝔱 := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, matrix_linear_eq_lem_6268 L y⟩
  | zero => rw [map_zero, matrix_eq_zero_lem_118]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, matrix_linear_eq_lem_2940]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, matrix_linear_eq_lem_10902]; exact Submodule.smul_mem _ _ hx

theorem submodule_eq_of_finrank_lem_2 {n : ℕ} (L : MatrixMatrixSumStruct n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (MatrixLinearStruct264 L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ submoduleDef_92 L 𝕜 𝔱) :
    submoduleDef_92 L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (finrank_submodule_eq_lem_20 L 𝕜 𝔱 hab).symm

theorem inj_exists_of_finrank_lem (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) (ω : CoreArithmeticNs1920 D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ core_arithmetic_le_lem 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ core_arithmetic_le_lem 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := finrank_exists_lem_54 D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, h_le_hyp_352⟩ := matrix_inj_exists_lem_2 e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => IsLinIndepSumExistsPred (K := ℂ) ((matrixLinearDef_572 D.L 𝕜).symm (e₀ i))) :=
    lin_indep_eq_lem_70 (K := ℂ) (fun i => (matrixLinearDef_572 D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (matrixLinearDef_572 D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h_eq_hyp_9622 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h_eq_hyp_9622
    exact h_eq_hyp_9622
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      IsLinIndepSumExistsPred (K := ℂ) ((matrixLinearDef_572 D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_mem_hyp_2074 := submodule_eq_of_finrank_lem_2 D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((matrixLinearDef_572 D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact matrix_linear_prop_of_submodule_lem_42 D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, matrix_linear_prop_lem_238, matrix_linear_prop_of_matrix_lem_156]
    have ht := h2 σ i
    rw [matrix_linear_eq_lem_14020] at ht
    have ht' : ad D.L 𝕜 ((matrixLinearDef_572 D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (matrixLinearDef_572 D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (matrixLinearDef_572 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (matrixLinearDef_572 D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', matrix_linear_eq_lem_10902]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, matrix_linear_prop_of_matrix_lem_156]
    have hi := h_le_hyp_352 i
    rw [matrix_linear_eq_of_matrix_lem_32] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (matrixLinearDef_572 D.L 𝕜).symm (e₀ i) = a₀ i.1 • (matrixLinearDef_572 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (matrixLinearDef_572 D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', matrix_linear_eq_lem_10902]
  · intro v core_arithmetic_eq_lem_15176
    refine (Submodule.span_le.mpr ?_) core_arithmetic_eq_lem_15176
    rintro _ ⟨y, hy, rfl⟩
    show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y) ∈ _
    have h_eq_hyp_1518 : submoduleDef_182 D.L 𝕜 y ∈ submoduleDef_92 D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [h_mem_hyp_2074] at h_eq_hyp_1518
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h_eq_hyp_1518
    rw [matrix_linear_eq_lem_6268 D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), IsLinIndepSumExistsPred (K := ℂ) (∑ σ, w σ) = ∑ σ, IsLinIndepSumExistsPred (K := ℂ) (w σ) := by
      intro w; funext j; simp [IsLinIndepSumExistsPred, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, matrix_linear_eq_lem_10902, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end h_step_hyp_62478

section h_step_hyp_58520
open Module

def matrixLinearDef_958 {n : ℕ} (L : MatrixMatrixSumStruct n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [matrix_linear_eq_lem_13508, Matrix.add_mulVec]
  map_smul' c x := by rw [matrix_linear_eq_lem_320, Matrix.smul_mulVec, RingHom.id_apply]

theorem submodule_abs_mem_lem_32 {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ matrixLinearDef_666 U) : mvpoly_poly_eq_lem_10 y ∈ core_arithmetic_le_lem U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : mvpoly_poly_eq_lem_10 (0 : Fin n → ℝ) = 0 := by funext j; simp [mvpoly_poly_eq_lem_10]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : mvpoly_poly_eq_lem_10 (x + y) = mvpoly_poly_eq_lem_10 x + mvpoly_poly_eq_lem_10 y := by funext j; simp [mvpoly_poly_eq_lem_10]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : mvpoly_poly_eq_lem_10 (c • x) = (c : ℂ) • mvpoly_poly_eq_lem_10 x := by funext j; simp [mvpoly_poly_eq_lem_10]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem card_eq_of_matrix_lem_12 {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_eq_card hli, Fintype.card_coe]

theorem card_eq_lem_204 {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases matrix_linear_eq_zero_lem_164 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [matrix_linear_ne_zero_lem_848]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem matrix_linear_eq_zero_lem_1006 (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem matrix_linear_eq_of_matrix_lem_88 {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def IsMatrixLinearEqPred1290 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem matrix_linear_ne_lem_88 : ∀ k, IsMatrixLinearEqPred1290 (IsMatrixLinearEqPred1290 k) = k := by decide

theorem matrix_linear_eq_zero_lem_1638 : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem matrix_linear_prop_of_submodule_inj_lem_6 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (IsPolynomialRingsEqPred490 D.n ℂ))
    (ω : CoreArithmeticNs1920 D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (h_step_hyp_50694 : ∀ σ, e (σ, 1) ∈ core_arithmetic_le_lem 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (prop_fld_860 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (mvpoly_poly_submodule_exists_lem_6 : ∀ v ∈ core_arithmetic_le_lem 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (ArtinGaloisNs2632 D 𝔱) := by
  classical
  have hy : mvpoly_poly_eq_lem_10 D.y₀ ∈ core_arithmetic_le_lem 𝔱 := submodule_abs_mem_lem_32 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mvpoly_poly_submodule_exists_lem_6 _ hy)
  have hB : ∀ i, ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (matrixLinearDef_958 D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [matrixLinearDef_958, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [matrix_linear_eq_lem_320, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (matrix_linear_eq_lem_6788 D.L Complex.ofRealHom D.y₀).symm
  have val_fld_5392 : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have h_step_hyp_36490 : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply matrix_linear_eq_zero_lem_1006
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have core_arithmetic_eq_lem_15176 := matrix_linear_eq_of_matrix_lem_88 _ _ _ h0 3
    rw [val_fld_5392, Matrix.neg_mulVec, h0, ← neg_smul] at core_arithmetic_eq_lem_15176
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) core_arithmetic_eq_lem_15176).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, IsMatrixLinearEqPred1290 i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, matrix_linear_ne_lem_88]
    · simp [π, hi]
  have h_step_hyp_15080 : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have matrix_linear_eq_zero_lem_1192 : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [matrix_linear_eq_zero_lem_1192]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, IsMatrixLinearEqPred1290]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have matrix_linear_eq_zero_lem_508 : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) := by
    rw [hm]; rfl
  have hdm : matrixLinearDef_510 D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← matrix_linear_eq_of_matrix_lem_1146 (F := ℝ) (K := ℂ), matrix_linear_eq_zero_lem_508, card_eq_of_matrix_lem_12 e _ _ T hT hB, card_eq_lem_204 c T S hT hS]
    omega
  let E : Fin (matrixLinearDef_510 D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨prop_fld_860.1, prop_fld_860.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [matrix_linear_eq_zero_lem_1192]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (h_step_hyp_50694 σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, matrix_linear_eq_zero_lem_1192, matrix_linear_eq_lem_320, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases matrix_linear_eq_zero_lem_164 k with rfl | rfl | rfl <;> simp [π, u, hf, IsMatrixLinearEqPred1290, matrix_linear_ne_zero_lem_848] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [h_step_hyp_15080]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [matrix_linear_eq_zero_lem_1192, Matrix.mulVec_smul, prop_fld_860.2.2, h_step_hyp_15080, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • mvpoly_poly_eq_lem_10 D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases h_step_hyp_36490 σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, matrix_linear_eq_zero_lem_1638]

theorem finrank_lt_lem_112 : IsPolySeparableInjExistsPred := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, h_step_hyp_50694, hwt, prop_fld_860, mvpoly_poly_submodule_exists_lem_6⟩ := inj_exists_of_finrank_lem D 𝔱 h hpos
    exact matrix_linear_prop_of_submodule_inj_lem_6 D 𝔱 h e ω a halg h_step_hyp_50694 hwt prop_fld_860 mvpoly_poly_submodule_exists_lem_6
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have h_eq_hyp_9622 := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at h_eq_hyp_9622
      simpa using h_eq_hyp_9622
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : matrixLinearDef_510 D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end h_step_hyp_58520

end PureShimura.SchemesCurvesNs
