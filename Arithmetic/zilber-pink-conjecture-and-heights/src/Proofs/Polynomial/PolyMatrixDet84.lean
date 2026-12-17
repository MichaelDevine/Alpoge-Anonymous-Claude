import Mathlib
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank12

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix

section h_step_24861
variable {n : ℕ} (L : MatrixSumStruct n)

theorem sum_lem_244 (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem sum_eq_lem_339 (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem aux_eq_lem_15997 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [sum_eq_lem_339, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_386 (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [sum_eq_lem_339, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem aux_eq_lem_791 (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [sum_eq_lem_339, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [sum_lem_244, Finset.smul_sum, smul_smul]
  rw [sum_eq_lem_339]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_339, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem aux_eq_zero_lem_1521 (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, sum_eq_lem_339, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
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

def auxDef_10058 (_L : MatrixSumStruct n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance auxDef_10058.h_step_23748 : AddCommGroup (auxDef_10058 L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance auxDef_10058.h_step_13 : Module K (auxDef_10058 L K) := inferInstanceAs (Module K (Fin n → K))
instance auxDef_10058.h_step_34261 : FiniteDimensional K (auxDef_10058 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def linearMapDef_49 : (Fin n → K) ≃ₗ[K] auxDef_10058 L K := LinearEquiv.refl K _

theorem aux_eq_lem_5433 (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [aux_eq_lem_15997, Matrix.add_mulVec]

theorem aux_eq_lem_10396 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [aux_eq_lem_791, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance auxDef_10058.h_step_10927 : LieRing (auxDef_10058 L K) where
  bracket x y := (linearMapDef_49 L K) (ad L K ((linearMapDef_49 L K).symm x) *ᵥ (linearMapDef_49 L K).symm y)
  add_lie x y z := aux_eq_lem_5433 L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := aux_eq_zero_lem_1521 L K x
  leibniz_lie x y z := aux_eq_lem_10396 L K x y z

instance auxDef_10058.h_step_18393 : LieAlgebra K (auxDef_10058 L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem aux_eq_lem_16506 (x y : auxDef_10058 L K) :
    ⁅x, y⁆ = linearMapDef_49 L K (ad L K ((linearMapDef_49 L K).symm x) *ᵥ (linearMapDef_49 L K).symm y) := rfl

end h_step_24861

section h_step_37696
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem matrix_trace_lem (x y : auxDef_10058 L K) :
    killingForm K (auxDef_10058 L K) x y =
      Matrix.trace (ad L K ((linearMapDef_49 L K).symm x) * ad L K ((linearMapDef_49 L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (auxDef_10058 L K) x ∘ₗ LieAlgebra.ad K (auxDef_10058 L K) y =
      (linearMapDef_49 L K).conj (Matrix.toLin' (ad L K ((linearMapDef_49 L K).symm x) * ad L K ((linearMapDef_49 L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((linearMapDef_49 L K).symm v) (ad L K ((linearMapDef_49 L K).symm x)) (ad L K ((linearMapDef_49 L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem matrix_trace_eq_lem (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (aux_sym_9261 L K *ᵥ y) := by
  have aux_sym_6778 : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [sum_eq_lem_339, sum_eq_lem_339, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, aux_sym_6778, smul_eq_mul, dotProduct, Matrix.mulVec,
    aux_sym_9261, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux_eq_lem_6586 (x y : auxDef_10058 L K) :
    killingForm K (auxDef_10058 L K) x y = ((linearMapDef_49 L K).symm x) ⬝ᵥ (aux_sym_9261 L K *ᵥ (linearMapDef_49 L K).symm y) := by
  rw [matrix_trace_lem]; exact matrix_trace_eq_lem L K _ _

theorem aux_eq_lem_15870 (R : Type) [CommRing R] : aux_sym_9261 L R = (Int.castRingHom R).mapMatrix (aux_sym_9261 L ℤ) := by
  ext i j; simp [aux_sym_9261]

theorem det_ne_zero_lem_5 {J : Fin n → ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) : (aux_sym_9261 L ℤ).det ≠ 0 := by
  intro h0
  have hp := aux_sym_5952.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, aux_eq_lem_15870, ← RingHom.map_det, h0] at hp
  simp at hp

theorem det_ne_zero_lem_46 {J : Fin n → ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) : (aux_sym_9261 L K).det ≠ 0 := by
  rw [aux_eq_lem_15870, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (det_ne_zero_lem_5 L aux_sym_5952)

theorem aux_lem_32408 {J : Fin n → ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) : LieAlgebra.IsKilling K (auxDef_10058 L K) := by
  have aux_sym_6395 := det_ne_zero_lem_46 L K aux_sym_5952
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : aux_sym_9261 L K *ᵥ ((linearMapDef_49 L K).symm x) = 0 := by
    funext i
    have := hx (linearMapDef_49 L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [aux_eq_lem_6586, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end h_step_37696


section h_step_12579
open Polynomial

theorem eq_of_matrix_lem_17 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem eq_of_matrix_lem_140 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem aeval_eq_of_poly_matrix_lem_2 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, eq_of_matrix_lem_140 P A hA, mul_smul_comm]

theorem aeval_eq_zero_of_poly_matrix_lem_2 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := aeval_eq_of_poly_matrix_lem_2 P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := aeval_eq_of_poly_matrix_lem_2 P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra aux_sym_8036
    have := hP.dotProduct_mulVec_pos aux_sym_8036
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have aux_sym_6589 : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [eq_of_matrix_lem_17, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [eq_of_matrix_lem_17,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, aux_sym_6589, Matrix.mulVec_zero, dotProduct_zero]

theorem alg_hom_aeval_eq_of_poly_lem_21 {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem of_matrix_alg_hom_lem {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra h_step_22354
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have h_step_23329 : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [alg_hom_aeval_eq_of_poly_lem_21]
      apply aeval_eq_zero_of_poly_matrix_lem_2 P _ hP hA
      rw [← alg_hom_aeval_eq_of_poly_lem_21, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_step_23329, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero aux_sym_2439 hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero aux_sym_2439 aux_sym_2439) hr0, Polynomial.natDegree_mul aux_sym_2439 aux_sym_2439,
    Polynomial.natDegree_mul aux_sym_2439 hr0] at hle
  apply h_step_22354
  have aux_sym_1386 : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree aux_sym_2439, aux_sym_1386]
  rfl

theorem matrix_alg_hom_lem_4 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← alg_hom_aeval_eq_of_poly_lem_21, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem eq_zero_of_matrix_lem_8 {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (aux_sym_6589 : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at aux_sym_6589; simp [aux_sym_6589]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact aux_sym_6589
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end h_step_12579


section h_step_7684
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

def algHomDef_78 {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem aux_eq_zero_lem_1533 {ι : Type} : algHomDef_78 K (0 : ι → ℚ) = 0 := by funext i; simp [algHomDef_78]

theorem alg_hom_eq_lem_56 (x : Fin n → ℚ) : ad L K (algHomDef_78 K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [sum_eq_lem_339, algHomDef_78, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem aux_eq_lem_11706 (x y : Fin n → ℚ) :
    ad L K (algHomDef_78 K x) *ᵥ algHomDef_78 K y = algHomDef_78 K (ad L ℚ x *ᵥ y) := by
  rw [alg_hom_eq_lem_56]; funext i
  simp [algHomDef_78, Matrix.mulVec, dotProduct, map_sum, map_mul]

def matrixLinearMapDef_2 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := aux_eq_lem_15997 L R
  map_smul' := aux_eq_lem_386 L R

theorem sum_eq_of_finset_lem_9 {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (matrixLinearMapDef_2 L K) f s

theorem aux_eq_lem_9689 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := aux_eq_zero_lem_1521 L K (x + y)
  rw [aux_eq_lem_15997, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, aux_eq_zero_lem_1521, aux_eq_zero_lem_1521] at h
  linear_combination h

theorem lin_indep_sum_eq_lem_2 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • algHomDef_78 K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, algHomDef_78, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem eq_zero_of_lin_indep_sum_lem {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • algHomDef_78 K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, algHomDef_78] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem lin_indep_lem_6 {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => algHomDef_78 K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_eq_lem_2 K μ
  have h1 : ∑ k, l k • algHomDef_78 K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algHomDef_78, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := eq_zero_of_lin_indep_sum_lem K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [algHomDef_78, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem submodule_mem_lem (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ algHomDef_78 K b = 0) :
    x ∈ Submodule.span K (algHomDef_78 K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_eq_lem_2 K x
  have aux_sym_6589 : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • algHomDef_78 K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, sum_eq_of_finset_lem_9, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aux_eq_lem_386, Matrix.smul_mulVec, aux_eq_lem_11706]
    exact eq_zero_of_lin_indep_sum_lem K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, aux_sym_6589 k, rfl⟩)

def auxDef_7319 (x : Fin n → ℚ) : auxDef_10058 L K := linearMapDef_49 L K (algHomDef_78 K x)

def submoduleDef_36 : Submodule K (auxDef_10058 L K) := Submodule.span K (auxDef_7319 L K '' (𝔱 : Set (Fin n → ℚ)))

theorem aux_eq_lem_3393 (x y : Fin n → ℚ) : ⁅auxDef_7319 L K x, auxDef_7319 L K y⁆ = auxDef_7319 L K (ad L ℚ x *ᵥ y) :=
  aux_eq_lem_11706 L K x y

theorem aux_eq_zero_lem_626 : auxDef_7319 L K (0 : Fin n → ℚ) = 0 := by
  show linearMapDef_49 L K (algHomDef_78 K 0) = 0
  rw [aux_eq_zero_lem_1533, map_zero]


theorem aux_eq_zero_lem_1674 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : auxDef_10058 L K) (hx : x ∈ submoduleDef_36 L K 𝔱) (hy : y ∈ submoduleDef_36 L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [aux_eq_lem_3393, hab a ha b hb, aux_eq_zero_lem_626]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def auxDef_7084 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (auxDef_10058 L K) :=
  { submoduleDef_36 L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [aux_eq_zero_lem_1674 L K 𝔱 hab x y hx hy]; exact (submoduleDef_36 L K 𝔱).zero_mem }

theorem aux_lem_24009 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (auxDef_7084 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact aux_eq_zero_lem_1674 L K 𝔱 hab x y x.2 y.2⟩

theorem alg_hom_lem_97 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : auxDef_7319 L K b ∈ auxDef_7084 L K 𝔱 hab) (j : ℕ) (v : auxDef_10058 L K) :
    ((LieModule.toEnd K (auxDef_7084 L K 𝔱 hab) (auxDef_10058 L K) ⟨auxDef_7319 L K b, hb⟩) ^ j) v =
      linearMapDef_49 L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearMapDef_49 L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show linearMapDef_49 L K (ad L K (algHomDef_78 K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearMapDef_49 L K).symm v)) = _
    rw [alg_hom_eq_lem_56, Matrix.mulVec_mulVec, ← pow_succ']

theorem of_matrix_alg_hom_lem_3 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (auxDef_7084 L K 𝔱 hab).IsCartanSubalgebra := by
  have := aux_lem_24009 L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (auxDef_10058 L K) (auxDef_7084 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have h_step_53513 : ∀ b ∈ 𝔱, ad L K ((linearMapDef_49 L K).symm x) *ᵥ algHomDef_78 K b = 0 := by
    intro b hb
    have h_step_37044 : auxDef_7319 L K b ∈ auxDef_7084 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨auxDef_7319 L K b, h_step_37044⟩
    rw [alg_hom_lem_97 L K 𝔱 hab b h_step_37044] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (linearMapDef_49 L K)).mp hk
    have h1 := eq_zero_of_matrix_lem_8 K _ (hss b hb) k _ hk'
    rw [← alg_hom_eq_lem_56] at h1
    rw [aux_eq_lem_9689, h1, neg_zero]
  have hx' := submodule_mem_lem L K 𝔱 hc _ h_step_53513
  have h2 := Submodule.apply_mem_span_image_of_mem_span (linearMapDef_49 L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end h_step_7684


section h_step_41906
variable {n : ℕ} (L : MatrixSumStruct n)

theorem aux_eq_lem_9676 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [sum_eq_lem_339]
  simp [Pi.single_apply]

theorem aux_eq_lem_7600 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * aux_sym_9261 L R = -(aux_sym_9261 L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← aux_eq_lem_9676 L R i, ← aux_eq_lem_791, sum_eq_lem_339]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, aux_sym_9261 L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [aux_sym_9261, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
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

theorem eq_of_matrix_lem_40 (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * aux_sym_9261 L ℝ = -(aux_sym_9261 L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have aux_sym_514 : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, aux_sym_514.eq]

theorem matrix_alg_hom_of_submodule_lem (J : Fin n → ℝ) (aux_sym_5952 : J ∈ aux_sym_8060 L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply matrix_alg_hom_lem_4 _ _ K
  apply of_matrix_alg_hom_lem _ _ aux_sym_5952.2
  have hz : ad L ℝ (algHomDef_78 ℝ b) *ᵥ J = 0 := by
    clear aux_sym_5952
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = algHomDef_78 ℝ a := by funext i; simp [algHomDef_78]
      rw [e, aux_eq_lem_11706, hab b hb a ha, aux_eq_zero_lem_1533]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (algHomDef_78 ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (algHomDef_78 ℝ b) := by
    have := aux_eq_lem_791 L ℝ (algHomDef_78 ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [sum_eq_lem_339]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := eq_of_matrix_lem_40 L J _ (aux_eq_lem_7600 L ℝ _) hcomm
  rwa [alg_hom_eq_lem_56] at this

end h_step_41906


section finrank_finset_eq_lem_3
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {aux_sym_2217 : Type} [LieRing aux_sym_2217] [LieAlgebra K aux_sym_2217] [LieAlgebra.IsKilling K aux_sym_2217]
  [FiniteDimensional K aux_sym_2217] (H : LieSubalgebra K aux_sym_2217) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H aux_sym_2217]

theorem finrank_submodule_eq_lem_6 :
    finrank K aux_sym_2217 = ∑ χ : Weight K H aux_sym_2217, finrank K ((genWeightSpace aux_sym_2217 χ : LieSubmodule K H aux_sym_2217) : Submodule K aux_sym_2217) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H aux_sym_2217 => ((genWeightSpace aux_sym_2217 χ : LieSubmodule K H aux_sym_2217) : Submodule K aux_sym_2217)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H aux_sym_2217), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace aux_sym_2217 χ : LieSubmodule K H aux_sym_2217) : Submodule K aux_sym_2217))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrank_finset_eq_lem_3 [Nontrivial H] :
    finrank K aux_sym_2217 = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H aux_sym_2217 => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace aux_sym_2217 (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K aux_sym_2217 H
  haveI : Nontrivial (genWeightSpace aux_sym_2217 (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrank_submodule_eq_lem_6 H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H aux_sym_2217))]
  congr 1
  · show finrank K ((genWeightSpace aux_sym_2217 (0 : H → K) : LieSubmodule K H aux_sym_2217) : Submodule K aux_sym_2217) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H aux_sym_2217)}) = Finset.univ.filter (fun χ : Weight K H aux_sym_2217 => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end finrank_finset_eq_lem_3


section h_step_12997
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {aux_sym_2217 : Type} [LieRing aux_sym_2217] [LieAlgebra K aux_sym_2217] [LieAlgebra.IsKilling K aux_sym_2217]
  [FiniteDimensional K aux_sym_2217] (H : LieSubalgebra K aux_sym_2217) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H aux_sym_2217]

def finsetDef_115 : Finset (Weight K H aux_sym_2217) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H aux_sym_2217) χ < Fintype.equivFin (Weight K H aux_sym_2217) (-χ))

theorem aux_ne_lem_169 (χ : Weight K H aux_sym_2217) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H aux_sym_2217 => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem aux_lem_1789 (χ : Weight K H aux_sym_2217) (h : χ ∈ finsetDef_115 H) : χ.IsNonZero := by
  simp only [finsetDef_115, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem aux_sym_6629 (χ : Weight K H aux_sym_2217) (h : χ.IsNonZero) : χ ∈ finsetDef_115 H ∨ -χ ∈ finsetDef_115 H := by
  have aux_sym_8036 := aux_ne_lem_169 H χ h
  rcases lt_or_gt_of_ne (fun e => aux_sym_8036 ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [finsetDef_115, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [finsetDef_115, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem aux_lem_8127 (χ : Weight K H aux_sym_2217) (h1 : χ ∈ finsetDef_115 H) (h2 : -χ ∈ finsetDef_115 H) : False := by
  simp only [finsetDef_115, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem finset_card_eq_lem_11 :
    (Finset.univ.filter (fun χ : Weight K H aux_sym_2217 => χ.IsNonZero)).card = 2 * (finsetDef_115 H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H aux_sym_2217 => χ.IsNonZero) =
      finsetDef_115 H ∪ (finsetDef_115 H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases aux_sym_6629 H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact aux_lem_1789 H χ h'
      · exact (aux_lem_1789 H ψ hψ).neg
  have hd : Disjoint (finsetDef_115 H) ((finsetDef_115 H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact aux_lem_8127 H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem finrank_card_eq_lem_5 [Nontrivial H] (hn : finrank K aux_sym_2217 = 3 * finrank K H.toSubmodule) :
    (finsetDef_115 H).card = finrank K H.toSubmodule := by
  have := finrank_finset_eq_lem_3 H
  rw [finset_card_eq_lem_11] at this
  omega

theorem submodule_le_lem_34 :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : finsetDef_115 H => Weight.toLinear K H aux_sym_2217 (σ : Weight K H aux_sym_2217))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := aux_sym_2217) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases aux_sym_6629 H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H aux_sym_2217 χ = -(Weight.toLinear K H aux_sym_2217 (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem lin_indep_of_finrank_lem_2 [Nontrivial H] (hn : finrank K aux_sym_2217 = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : finsetDef_115 H => Weight.toLinear K H aux_sym_2217 (σ : Weight K H aux_sym_2217)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (submodule_le_lem_34 H)
  rw [Fintype.card_coe, finrank_card_eq_lem_5 H hn, Subspace.dual_finrank_eq]
  rfl

theorem ne_of_finrank_lem_2 [Nontrivial H] (hn : finrank K aux_sym_2217 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H aux_sym_2217)
    (hσ : σ ∈ finsetDef_115 H) (hτ : τ ∈ finsetDef_115 H) (aux_sym_8036 : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H aux_sym_2217) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (finsetDef_115 H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, finrank_card_eq_lem_5 H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (finsetDef_115 H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (lin_indep_of_finrank_lem_2 H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H aux_sym_2217 (κ : Weight K H aux_sym_2217) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : finsetDef_115 H) ≠ ⟨τ, hτ⟩ := fun e => aux_sym_8036 (congrArg Subtype.val e)
  have key : ∀ (ρ : finsetDef_115 H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H aux_sym_2217) : H → K) → False := by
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
    by_cases h_step_52297 : ρ = ⟨τ, hτ⟩
    · subst h_step_52297
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [h_step_52297, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases aux_sym_6629 H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply aux_lem_8127 H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply aux_sym_8036
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem eq_zero_of_finrank_lem [Nontrivial H] (hn : finrank K aux_sym_2217 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H aux_sym_2217)
    (hσ : σ ∈ finsetDef_115 H) (hτ : τ ∈ finsetDef_115 H) (aux_sym_8036 : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have h_step_41279 : (σ : H → K) ≠ 0 := aux_lem_1789 H σ hσ
  have h_step_4729 : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr h_step_41279
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ h_step_41279
    have h2 : genWeightSpace aux_sym_2217 ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact ne_of_finrank_lem_2 H hn σ τ hσ hτ aux_sym_8036 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot aux_sym_2217 (σ : H → K) τ h_step_41279).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ h_step_4729
    have h2 : genWeightSpace aux_sym_2217 ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact ne_of_finrank_lem_2 H hn σ τ hσ hτ aux_sym_8036 (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot aux_sym_2217 (-(σ : H → K)) τ h_step_4729).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end h_step_12997


section h_step_7606
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem lin_indep_lem_54 {K aux_sym_2217 : Type} [Field K] [CharZero K] [LieRing aux_sym_2217] [LieAlgebra K aux_sym_2217] {r : ℕ}
    (e : Fin r × Fin 3 → aux_sym_2217)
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
  have aux_sym_514 : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, aux_sym_514, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, aux_sym_514, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact aux_sym_514 τ

variable {K : Type} [Field K] [CharZero K] {aux_sym_2217 : Type} [LieRing aux_sym_2217] [LieAlgebra K aux_sym_2217] [LieAlgebra.IsKilling K aux_sym_2217]
  [FiniteDimensional K aux_sym_2217] (H : LieSubalgebra K aux_sym_2217) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H aux_sym_2217]

theorem finrank_eq_lem_30 [Nontrivial H] (hn : finrank K aux_sym_2217 = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K aux_sym_2217) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : aux_sym_2217), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : aux_sym_2217), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := finrank_card_eq_lem_5 H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ finsetDef_115 H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H aux_sym_2217 := fun σ => (eqv σ : Weight K H aux_sym_2217)
  have h_step_2338 : ∀ σ, α σ ∈ finsetDef_115 H := fun σ => (eqv σ).2
  have h_step_41202 : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 aux_sym_9368 aux_sym_8119 h_step_10971 h_step_55446 using fun σ => exists_isSl2Triple_of_weight_isNonZero (aux_lem_1789 H _ (h_step_2338 σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨h_step_10971 σ, (aux_sym_8119 σ).e_ne_zero⟩
  have hx2 : ∀ σ, aux_sym_9368 σ ∈ rootSpace H (-(α σ)) ∧ aux_sym_9368 σ ≠ 0 := fun σ => ⟨h_step_55446 σ, (aux_sym_8119 σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → aux_sym_2217 := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : aux_sym_2217)
  have aux_sym_4586 : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have h_step_16059 : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (aux_lem_1789 H _ (h_step_2338 σ))
    · exact eq_zero_of_finrank_lem H hn _ _ (h_step_2338 σ) (h_step_2338 τ) (fun e => h (h_step_41202 e))
  have hact : ∀ σ (x : aux_sym_2217) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : aux_sym_2217), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → aux_sym_2217 := fun i => ![x0 i.1, hh i.1, aux_sym_9368 i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, h_step_16059]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (aux_sym_4586 σ) _ (aux_sym_4586 τ)]
      simp
    · show ⁅hh σ, aux_sym_9368 τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, h_step_16059]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := lin_indep_lem_54 e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K aux_sym_2217 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact aux_sym_4586 σ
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
    show ⁅x0 σ, aux_sym_9368 σ⁆ = (2 : K) • hh σ
    rw [(aux_sym_8119 σ).lie_e_f, (aux_sym_8119 σ).h_eq_coroot (aux_lem_1789 H _ (h_step_2338 σ)) (h_step_10971 σ) (h_step_55446 σ)]
    simp only [hh, smul_smul]
    norm_num

end h_step_7606


section h_step_34420
open LieModule LieAlgebra Module

theorem complex_lem_230 : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem alg_hom_sum_eq_of_finset_lem_2 {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    algHomDef_78 K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • algHomDef_78 K (v j) := by
  funext i
  simp [algHomDef_78, map_sum, map_mul, Finset.sum_apply]

theorem finrank_eq_of_submodule_lem_4 (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (auxDef_7084 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => auxDef_7319 L K (b j : Fin n → ℚ)) := by
    have h1 := lin_indep_lem_6 K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (linearMapDef_49 L K).toLinearMap (LinearEquiv.ker _)
  have h_step_26873 : Submodule.span K (Set.range fun j => auxDef_7319 L K (b j : Fin n → ℚ)) = submoduleDef_36 L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [submoduleDef_36, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : auxDef_7319 L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • auxDef_7319 L K (b j : Fin n → ℚ) := by
        show linearMapDef_49 L K (algHomDef_78 K x) = _
        conv_lhs => rw [← hs]
        rw [alg_hom_sum_eq_of_finset_lem_2, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (submoduleDef_36 L K 𝔱) = _
  rw [← h_step_26873, finrank_span_eq_card hli, Fintype.card_fin]

theorem finrank_complex_eq_lem_19 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (auxDef_10058 D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → auxDef_10058 D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ submoduleDef_36 D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : auxDef_10058 D.L (algebraicClosure ℚ ℂ)), x ∈ submoduleDef_36 D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := complex_lem_230
  have := aux_lem_32408 D.L (algebraicClosure ℚ ℂ) D.mem
  have := of_matrix_alg_hom_lem_3 D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => matrix_alg_hom_of_submodule_lem D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := finrank_eq_of_submodule_lem_4 D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (auxDef_10058 D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := finrank_eq_lem_30 (auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => aux_eq_zero_lem_1674 D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ auxDef_7084 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end h_step_34420

section h_step_102
open Module
variable {K : Type} [Field K] [CharZero K] {aux_sym_2217 : Type} [LieRing aux_sym_2217] [LieAlgebra K aux_sym_2217] {r : ℕ}

abbrev auxDef_11372 (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem aux_sym_1482 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem aux_sym_10710 : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem aux_eq_lem_1323 {σ : Fin r} {i : Fin r × Fin 3} (h : auxDef_11372 K σ i ≠ 0) : σ = i.1 := by
  unfold auxDef_11372 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem aux_ne_zero_lem_734 (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases aux_sym_1482 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [aux_sym_10710]; norm_num

theorem aux_eq_lem_5320 (s : Fin r) (i : Fin r × Fin 3) (h : auxDef_11372 K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold auxDef_11372 at h
  split_ifs at h with hst
  · subst hst
    rcases aux_sym_1482 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [aux_sym_10710] at h; norm_num at h
  · norm_num at h

theorem aux_eq_lem_15010 (s : Fin r) (i : Fin r × Fin 3) (h : auxDef_11372 K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold auxDef_11372 at h
  split_ifs at h with hst
  · subst hst
    rcases aux_sym_1482 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem aux_eq_lem_723 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (v : aux_sym_2217) (l : Fin r → K) (aux_sym_6589 : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : auxDef_11372 K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * auxDef_11372 K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (aux_sym_6589 σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (auxDef_11372 K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem eq_of_linear_map_lem_31 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : aux_sym_2217 →ₗ[K] aux_sym_2217) (hw : ∀ x y : aux_sym_2217, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have aux_sym_3753 : ∀ (k : Fin 3) (c : K), auxDef_11372 K s (s, k) = c → (∀ i, auxDef_11372 K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have aux_sym_6589 : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = auxDef_11372 K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra aux_sym_8036
      exact hi (huniq i ((aux_eq_lem_723 e ht _ _ aux_sym_6589 i aux_sym_8036 s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := aux_sym_3753 0 1 (by simp [auxDef_11372]) (fun i hi => aux_eq_lem_5320 s i hi)
  have h2 := aux_sym_3753 2 (-1) (by simp only [auxDef_11372]; rw [aux_sym_10710]; norm_num)
    (fun i hi => aux_eq_lem_15010 s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have aux_sym_8036 : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [h_step_32407, h2, lie_smul, h_step_32407, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective aux_sym_2217 (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, h_step_32407]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have aux_sym_10106 := smul_left_injective K aux_sym_8036 h1
    linear_combination (-(1 : K) / 2) * aux_sym_10106
  intro k
  rcases aux_sym_1482 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem aux_eq_lem_14390 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases aux_sym_1482 a with rfl | rfl | rfl <;> rcases aux_sym_1482 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [auxDef_11372]⟩
  · exact ⟨2, 1, h_step_32407 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [auxDef_11372]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [auxDef_11372]; rw [aux_sym_10710]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, h_step_32407, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [auxDef_11372]; rw [aux_sym_10710]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem aux_eq_zero_lem_1818 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [auxDef_11372, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [auxDef_11372, Ne.symm hst]
  have aux_sym_6589 : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (auxDef_11372 K σ (s, a) + auxDef_11372 K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := aux_eq_lem_723 e ht _ _ aux_sym_6589 i hi
  have h1 : auxDef_11372 K s i ≠ 0 := by
    rw [j s]; simp only [auxDef_11372, if_neg hst, add_zero]; exact aux_ne_zero_lem_734 a ha
  have h2 : auxDef_11372 K t i ≠ 0 := by
    rw [j t]; simp only [auxDef_11372, if_neg (Ne.symm hst), zero_add]; exact aux_ne_zero_lem_734 b hb
  exact hst ((aux_eq_lem_1323 h1).trans (aux_eq_lem_1323 h2).symm)

def linearMapDef_28 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (s : Fin r) : aux_sym_2217 →ₗ[K] aux_sym_2217 :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem aux_eq_lem_7016 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (s : Fin r) (i : Fin r × Fin 3) :
    linearMapDef_28 e s (e i) = if i.1 = s then e i else 0 := by
  rw [linearMapDef_28, Basis.constr_basis]

theorem aux_eq_lem_8656 (e : Basis (Fin r × Fin 3) K aux_sym_2217) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : aux_sym_2217) :
    linearMapDef_28 e s ⁅x, y⁆ = ⁅x, linearMapDef_28 e s y⁆ := by
  have hb : ∀ i j, linearMapDef_28 e s ⁅e i, e j⁆ = ⁅e i, linearMapDef_28 e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [aux_eq_lem_7016]
    by_cases h_step_36891 : t = t'
    · subst h_step_36891
      obtain ⟨c, m, aux_sym_7610⟩ := aux_eq_lem_14390 e ht h_step_32407 t a b
      rw [aux_sym_7610, map_smul, aux_eq_lem_7016]
      by_cases aux_sym_1270 : t = s
      · subst aux_sym_1270; simp [aux_sym_7610]
      · simp [aux_sym_1270]
    · rw [aux_eq_zero_lem_1818 e ht t t' h_step_36891 a b, map_zero]
      split_ifs <;> simp [aux_eq_zero_lem_1818 e ht t t' h_step_36891 a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end h_step_102

section h_step_51223
open Module
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

theorem eq_of_ring_hom_lem_228 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [sum_eq_lem_339, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def matrixSubmoduleDef_7 : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem iff_of_matrix_lem_41 (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ matrixSubmoduleDef_7 L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem eq_of_matrix_lem_854 {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [sum_eq_lem_339, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem alg_hom_eq_lem_147 (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem alg_hom_of_matrix_lem_2 (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ matrixSubmoduleDef_7 L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [alg_hom_eq_lem_147 L K, ← Matrix.map_mul, ← Matrix.map_mul, (iff_of_matrix_lem_41 L W).mp hW i]

def matrixLinearMapDef_10 (P : Matrix (Fin n) (Fin n) K) : auxDef_10058 L K →ₗ[K] auxDef_10058 L K :=
  (linearMapDef_49 L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (linearMapDef_49 L K).symm.toLinearMap

theorem eq_of_matrix_lem_24 (P : Matrix (Fin n) (Fin n) K) (v : auxDef_10058 L K) :
    matrixLinearMapDef_10 L K P v = linearMapDef_49 L K (P *ᵥ (linearMapDef_49 L K).symm v) := rfl

theorem eq_of_matrix_lem_655 (c : K) (P : Matrix (Fin n) (Fin n) K) (v : auxDef_10058 L K) :
    matrixLinearMapDef_10 L K (c • P) v = c • matrixLinearMapDef_10 L K P v := by
  rw [eq_of_matrix_lem_24, eq_of_matrix_lem_24, Matrix.smul_mulVec, map_smul]

def matrixLinearMapRingHomDef_4 (v : auxDef_10058 L K) : Matrix (Fin n) (Fin n) K →ₗ[K] auxDef_10058 L K where
  toFun P := matrixLinearMapDef_10 L K P v
  map_add' P Q := by rw [eq_of_matrix_lem_24, eq_of_matrix_lem_24, eq_of_matrix_lem_24, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [eq_of_matrix_lem_655, RingHom.id_apply]

theorem eq_of_matrix_lem_459 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : auxDef_10058 L K) :
    matrixLinearMapDef_10 L K P ⁅x, y⁆ = ⁅x, matrixLinearMapDef_10 L K P y⁆ := by
  rw [eq_of_matrix_lem_24, eq_of_matrix_lem_24, aux_eq_lem_16506, aux_eq_lem_16506, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq_of_matrix_lem_854 L P hP]

theorem matrix_eq_of_linear_map_lem (f : auxDef_10058 L K →ₗ[K] auxDef_10058 L K) (hf : ∀ x y : auxDef_10058 L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, matrixLinearMapDef_10 L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((linearMapDef_49 L K).symm.toLinearMap ∘ₗ f ∘ₗ (linearMapDef_49 L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [eq_of_matrix_lem_24, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (linearMapDef_49 L K (Pi.single i 1)) (linearMapDef_49 L K y)
    simp only [aux_eq_lem_16506, LinearEquiv.symm_apply_apply, aux_eq_lem_9676] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem matrix_alg_hom_eq_lem_5 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ matrixSubmoduleDef_7 L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, aux_sym_6589⟩ := lin_indep_sum_eq_lem_2 K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have h_step_9001 : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun aux_sym_6589 (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algHomDef_78] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, h_step_9001⟩
  rw [iff_of_matrix_lem_41]
  intro i
  have hC := alg_hom_eq_lem_147 L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [h_step_9001, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := eq_zero_of_lin_indep_sum_lem K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, algHomDef_78, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem matrix_lt_lem_2 (W : Matrix (Fin n) (Fin n) ℚ) :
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
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (auxDef_10058 L K))

def matrixLinearMapRingHomDef_12 (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (matrixLinearMapDef_10 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), eq_of_matrix_lem_24, eq_of_matrix_lem_24, eq_of_matrix_lem_24, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, eq_of_matrix_lem_655, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem alg_hom_eq_of_matrix_lem_6 (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    matrixLinearMapRingHomDef_12 e s W = e.repr (matrixLinearMapDef_10 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem aux_ne_lem_230 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ matrixSubmoduleDef_7 L, matrixLinearMapRingHomDef_12 e s W ≠ matrixLinearMapRingHomDef_12 e t W := by
  obtain ⟨P, hPf, hPc⟩ := matrix_eq_of_linear_map_lem L K (linearMapDef_28 e s) (aux_eq_lem_8656 e ht h_step_32407 s)
  obtain ⟨d, l, V, hV, h_step_9001⟩ := matrix_alg_hom_eq_lem_5 L K P hPc
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have key : ∀ u : Fin r, linearMapDef_28 e s (e (u, 0)) = (∑ k, l k * matrixLinearMapRingHomDef_12 e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, h_step_9001]
    have h1 := map_sum (matrixLinearMapRingHomDef_4 L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrixLinearMapRingHomDef_4, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_of_matrix_lem_655, eq_of_linear_map_lem_31 e ht h_step_32407 _ (eq_of_matrix_lem_459 L K _ (alg_hom_of_matrix_lem_2 L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have h_step_36891 := key t
  rw [aux_eq_lem_7016, if_pos rfl] at hs
  rw [aux_eq_lem_7016, if_neg (Ne.symm hst)] at h_step_36891
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * matrixLinearMapRingHomDef_12 e t (V k)) = 0 := by
    rcases smul_eq_zero.mp h_step_36891.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have aux_sym_10146 : (∑ k, l k * matrixLinearMapRingHomDef_12 e s (V k)) = ∑ k, l k * matrixLinearMapRingHomDef_12 e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [aux_sym_3246 (V k) (hV k)]
  rw [aux_sym_10146, c2] at c1
  exact one_ne_zero c1

theorem aux_ne_lem_235 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ matrixSubmoduleDef_7 L, ∀ s t : Fin r, s ≠ t → matrixLinearMapRingHomDef_12 e s W ≠ matrixLinearMapRingHomDef_12 e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (matrixSubmoduleDef_7 L) := fun q =>
    LinearMap.ker ((matrixLinearMapRingHomDef_12 e q.1.1 - matrixLinearMapRingHomDef_12 e q.1.2).comp (matrixSubmoduleDef_7 L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, aux_sym_8036⟩ := aux_ne_lem_230 e ht h_step_32407 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : matrixSubmoduleDef_7 L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact aux_sym_8036 h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem matrix_eq_lem_167 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = auxDef_11372 K σ i • e i)
    (h_step_32407 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, matrixLinearMapDef_10 L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := aux_ne_lem_235 e ht h_step_32407
  obtain ⟨N, ω, hN, hω⟩ := matrix_lt_lem_2 W
  have aux_sym_1206 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_36712 : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * matrixLinearMapRingHomDef_12 e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ aux_sym_1206 h)
  · intro x
    have h_step_37944 := eq_of_matrix_lem_854 L W ((iff_of_matrix_lem_41 L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have h_step_48420 : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using eq_of_ring_hom_lem_228 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, h_step_48420, smul_mul_assoc, mul_smul_comm, h_step_37944]
  · rintro ⟨s, k⟩
    have hs := eq_of_linear_map_lem_31 e ht h_step_32407 (matrixLinearMapDef_10 L K (W.map (algebraMap ℚ K)))
      (eq_of_matrix_lem_459 L K _ (alg_hom_of_matrix_lem_2 L K W hW)) s k
    rw [h_step_36712, eq_of_matrix_lem_655, hs, smul_smul]
    rfl

end h_step_51223

section h_step_34308
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def aux_sym_2106 {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem lin_indep_sum_eq_lem {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • aux_sym_2106 (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, aux_sym_2106, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem eq_zero_of_lin_indep_sum_lem_2 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • aux_sym_2106 (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, aux_sym_2106] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem lin_indep_lem_52 {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => aux_sym_2106 (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := lin_indep_sum_eq_lem (F := F) μ
  have h1 : ∑ k, l k • aux_sym_2106 (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_2106, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := eq_zero_of_lin_indep_sum_lem_2 l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [aux_sym_2106, h3]

theorem alg_hom_eq_of_matrix_lem_16 {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ aux_sym_2106 (K := K) v = aux_sym_2106 (K := K) (A *ᵥ v) := by
  funext i
  simp [aux_sym_2106, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem alg_hom_eq_lem_318 {m : Type} (c : F) (v : m → F) : aux_sym_2106 (K := K) (c • v) = algebraMap F K c • aux_sym_2106 (K := K) v := by
  funext i; simp [aux_sym_2106]

theorem aux_eq_lem_3618 {m : Type} (v w : m → F) : aux_sym_2106 (K := K) (v + w) = aux_sym_2106 (K := K) v + aux_sym_2106 (K := K) w := by
  funext i; simp [aux_sym_2106]

theorem aux_eq_lem_9105 {m : Type} (v : m → F) : aux_sym_2106 (K := K) (-v) = -aux_sym_2106 (K := K) v := by
  funext i; simp [aux_sym_2106]

theorem aux_eq_zero_lem_914 {m : Type} : aux_sym_2106 (K := K) (0 : m → F) = 0 := by
  funext i; simp [aux_sym_2106]

theorem alg_hom_eq_of_matrix_lem_24 {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => aux_sym_2106 (K := K) (b j : m → F)) :=
    lin_indep_lem_52 (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have aux_sym_2720 : Submodule.span K (Set.range fun j => aux_sym_2106 (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, aux_sym_6589⟩ := (b j).2
      refine ⟨aux_sym_2106 (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [alg_hom_eq_of_matrix_lem_16]
      rw [show A *ᵥ v = (b j : m → F) from aux_sym_6589]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have h_step_29503 : ∀ i, (Pi.single i (1 : K) : m → K) = aux_sym_2106 (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [aux_sym_2106]
        · simp [aux_sym_2106, Pi.single_apply, h]
      have h_step_12048 : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • aux_sym_2106 (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [h_step_12048]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, h_step_29503, alg_hom_eq_of_matrix_lem_16]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : aux_sym_2106 (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • aux_sym_2106 (K := K) (b j : m → F) := by
        funext t; simp [aux_sym_2106, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← aux_sym_2720, finrank_span_eq_card hli, Fintype.card_fin]

end h_step_34308

section h_step_55323
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem alg_hom_complex_eq_lem_2 {n : ℕ} (L : MatrixSumStruct n) (x : Fin n → 𝕜) :
    ad L ℂ (aux_sym_2106 (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (eq_of_ring_hom_lem_228 L (algebraMap 𝕜 ℂ) x).symm

theorem complex_eq_lem_335 {n : ℕ} (L : MatrixSumStruct n) (y : Fin n → ℚ) :
    aux_sym_135 (aux_sym_8218 y) = aux_sym_2106 (K := ℂ) ((linearMapDef_49 L 𝕜).symm (auxDef_7319 L 𝕜 y)) := by
  funext j
  simp only [auxDef_7319, LinearEquiv.symm_apply_apply, aux_sym_2106, algHomDef_78, aux_sym_135, aux_sym_8218]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem aux_sym_4714 {n : ℕ} (L : MatrixSumStruct n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : auxDef_10058 L 𝕜)
    (aux_sym_6589 : v ∈ submoduleDef_36 L 𝕜 𝔱) : aux_sym_2106 (K := ℂ) ((linearMapDef_49 L 𝕜).symm v) ∈ aux_sym_13 𝔱 := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, complex_eq_lem_335 L y⟩
  | zero => rw [map_zero, aux_eq_zero_lem_914]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, aux_eq_lem_3618]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, alg_hom_eq_lem_318]; exact Submodule.smul_mem _ _ hx

theorem submodule_eq_of_finrank_lem_2 {n : ℕ} (L : MatrixSumStruct n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (auxDef_10058 L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ submoduleDef_36 L 𝕜 𝔱) :
    submoduleDef_36 L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (finrank_eq_of_submodule_lem_4 L 𝕜 𝔱 hab).symm

theorem submodule_complex_eq_of_finrank_lem_2 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (aux_sym_3583 D.n ℂ)) (ω : aux_sym_5046 D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ aux_sym_13 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ aux_sym_13 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := finrank_complex_eq_lem_19 D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, h_step_1233⟩ := matrix_eq_lem_167 e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => aux_sym_2106 (K := ℂ) ((linearMapDef_49 D.L 𝕜).symm (e₀ i))) :=
    lin_indep_lem_52 (K := ℂ) (fun i => (linearMapDef_49 D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (linearMapDef_49 D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h_step_54981 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h_step_54981
    exact h_step_54981
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (aux_sym_3583 D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      aux_sym_2106 (K := ℂ) ((linearMapDef_49 D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_step_26873 := submodule_eq_of_finrank_lem_2 D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((linearMapDef_49 D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact aux_sym_4714 D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, alg_hom_complex_eq_lem_2, alg_hom_eq_of_matrix_lem_16]
    have ht := h2 σ i
    rw [aux_eq_lem_16506] at ht
    have ht' : ad D.L 𝕜 ((linearMapDef_49 D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (linearMapDef_49 D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (linearMapDef_49 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearMapDef_49 D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', alg_hom_eq_lem_318]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, alg_hom_eq_of_matrix_lem_16]
    have hi := h_step_1233 i
    rw [eq_of_matrix_lem_24] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (linearMapDef_49 D.L 𝕜).symm (e₀ i) = a₀ i.1 • (linearMapDef_49 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearMapDef_49 D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', alg_hom_eq_lem_318]
  · intro v aux_sym_6589
    refine (Submodule.span_le.mpr ?_) aux_sym_6589
    rintro _ ⟨y, hy, rfl⟩
    show aux_sym_135 (aux_sym_8218 y) ∈ _
    have h_step_8828 : auxDef_7319 D.L 𝕜 y ∈ submoduleDef_36 D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [h_step_26873] at h_step_8828
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h_step_8828
    rw [complex_eq_lem_335 D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), aux_sym_2106 (K := ℂ) (∑ σ, w σ) = ∑ σ, aux_sym_2106 (K := ℂ) (w σ) := by
      intro w; funext j; simp [aux_sym_2106, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, alg_hom_eq_lem_318, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end h_step_55323

section h_step_51802
open Module

def matrixLinearMapRingHomDef_13 {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [aux_eq_lem_15997, Matrix.add_mulVec]
  map_smul' c x := by rw [aux_eq_lem_386, Matrix.smul_mulVec, RingHom.id_apply]

theorem mem_of_submodule_lem_83 {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ aux_sym_4713 U) : aux_sym_135 y ∈ aux_sym_13 U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : aux_sym_135 (0 : Fin n → ℝ) = 0 := by funext j; simp [aux_sym_135]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : aux_sym_135 (x + y) = aux_sym_135 x + aux_sym_135 y := by funext j; simp [aux_sym_135]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : aux_sym_135 (c • x) = (c : ℂ) • aux_sym_135 x := by funext j; simp [aux_sym_135]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem card_eq_of_matrix_finset_lem {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have aux_sym_2720 : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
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
  rw [← aux_sym_2720, finrank_span_eq_card hli, Fintype.card_coe]

theorem card_eq_of_complex_finset_lem {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases aux_sym_1482 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [aux_sym_10710]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem complex_eq_zero_lem_36 (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem eq_of_matrix_lem_59 {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def aux_sym_7301 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem aux_eq_lem_9972 : ∀ k, aux_sym_7301 (aux_sym_7301 k) = k := by decide

theorem complex_ne_lem_8 : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem nonempty_of_submodule_complex_lem (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (aux_sym_3583 D.n ℂ))
    (ω : aux_sym_5046 D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (h_step_44887 : ∀ σ, e (σ, 1) ∈ aux_sym_13 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (aux_sym_4296 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (aux_sym_2720 : ∀ v ∈ aux_sym_13 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (aux_sym_9152 D 𝔱) := by
  classical
  have hy : aux_sym_135 D.y₀ ∈ aux_sym_13 𝔱 := mem_of_submodule_lem_83 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (aux_sym_2720 _ hy)
  have hB : ∀ i, ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (matrixLinearMapRingHomDef_13 D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [matrixLinearMapRingHomDef_13, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [aux_eq_lem_386, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (aux_sym_135 D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (eq_of_ring_hom_lem_228 D.L Complex.ofRealHom D.y₀).symm
  have aux_sym_8842 : ad D.L ℂ (aux_sym_135 D.y₀) ^ 3 = -ad D.L ℂ (aux_sym_135 D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have h_step_32201 : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply complex_eq_zero_lem_36
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have aux_sym_6589 := eq_of_matrix_lem_59 _ _ _ h0 3
    rw [aux_sym_8842, Matrix.neg_mulVec, h0, ← neg_smul] at aux_sym_6589
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) aux_sym_6589).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, aux_sym_7301 i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, aux_eq_lem_9972]
    · simp [π, hi]
  have h_step_13317 : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have aux_sym_7719 : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [aux_sym_7719]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, aux_sym_7301]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have aux_sym_3668 : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (aux_sym_135 D.y₀) := by
    rw [hm]; rfl
  have hdm : aux_sym_3558 D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← alg_hom_eq_of_matrix_lem_24 (F := ℝ) (K := ℂ), aux_sym_3668, card_eq_of_matrix_finset_lem e _ _ T hT hB, card_eq_of_complex_finset_lem c T S hT hS]
    omega
  let E : Fin (aux_sym_3558 D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨aux_sym_4296.1, aux_sym_4296.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [aux_sym_7719]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (h_step_44887 σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, aux_sym_7719, aux_eq_lem_386, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases aux_sym_1482 k with rfl | rfl | rfl <;> simp [π, u, hf, aux_sym_7301, aux_sym_10710] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [h_step_13317]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [aux_sym_7719, Matrix.mulVec_smul, aux_sym_4296.2.2, h_step_13317, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • aux_sym_135 D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases h_step_32201 σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, complex_ne_lem_8]

theorem aux_lem_30815 : auxDef_1136 := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, h_step_44887, hwt, aux_sym_4296, aux_sym_2720⟩ := submodule_complex_eq_of_finrank_lem_2 D 𝔱 h hpos
    exact nonempty_of_submodule_complex_lem D 𝔱 h e ω a halg h_step_44887 hwt aux_sym_4296 aux_sym_2720
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have h_step_54981 := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at h_step_54981
      simpa using h_step_54981
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : aux_sym_3558 D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end h_step_51802

end aux_sym_6671.AuxNs64
