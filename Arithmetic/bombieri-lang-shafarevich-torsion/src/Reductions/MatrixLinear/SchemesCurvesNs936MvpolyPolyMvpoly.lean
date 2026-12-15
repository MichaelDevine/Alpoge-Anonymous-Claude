import Mathlib

universe u

namespace SchemesCurvesNs936

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def MvpolyPolyMvpolyStruct24 (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance h_step_hyp_45648 (f : τ → MvPolynomial σ R) : CommRing (MvpolyPolyMvpolyStruct24 f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance h_step_hyp_26180 (f : τ → MvPolynomial σ R) : Algebra R (MvpolyPolyMvpolyStruct24 f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def mvpolyPolyMvpolyDef_182 (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] MvpolyPolyMvpolyStruct24 f :=
  AlgEquiv.refl

def mvpolyPolyMvpolyDef_402 (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] MvpolyPolyMvpolyStruct24 f :=
  (mvpolyPolyMvpolyDef_182 f).toAlgHom.comp (MvPolynomial.aeval f)

instance h_step_hyp_1562 (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) :=
  (mvpolyPolyMvpolyDef_402 f).toRingHom.toAlgebra

theorem mvpoly_poly_eq_lem_1902 (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) p = mvpolyPolyMvpolyDef_182 f (MvPolynomial.aeval f p) :=
  rfl

private theorem mvpoly_poly_eq_lem_376 (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (MvpolyPolyMvpolyStruct24 f) r
      = algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [mvpoly_poly_eq_lem_1902, AlgHom.commutes, AlgEquiv.commutes]

instance h_step_hyp_53332 (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) :=
  IsScalarTower.of_algebraMap_eq (mvpoly_poly_eq_lem_376 f)

def mvpolyPolyIdealDef_72 (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev mvpolyPolyIdealDef_22 (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (mvpolyPolyIdealDef_72 f))

def mvpolyPolyMvpolyDef_226 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] MvpolyPolyMvpolyStruct24 f :=
  MvPolynomial.aeval (fun i : σ => mvpolyPolyMvpolyDef_182 f (MvPolynomial.X i))

theorem mvpoly_poly_eq_lem_554 (f : τ → MvPolynomial σ R) (i : σ) :
    mvpolyPolyMvpolyDef_226 f (MvPolynomial.X i) = mvpolyPolyMvpolyDef_182 f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem mvpoly_poly_eq_lem_2194 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    mvpolyPolyMvpolyDef_226 f (MvPolynomial.C a) = mvpolyPolyMvpolyDef_182 f (MvPolynomial.aeval f a) := by
  have h : mvpolyPolyMvpolyDef_226 f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) a := by
    simp [mvpolyPolyMvpolyDef_226]
  rw [h, mvpoly_poly_eq_lem_1902]

private theorem mvpoly_poly_eq_lem_2188 (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    mvpolyPolyMvpolyDef_226 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = mvpolyPolyMvpolyDef_182 f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, mvpoly_poly_eq_lem_2194, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, mvpoly_poly_eq_lem_554]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_4 (f : τ → MvPolynomial σ R) (i : τ) :
    mvpolyPolyMvpolyDef_226 f (mvpolyPolyIdealDef_72 f i) = 0 := by
  simp only [mvpolyPolyIdealDef_72, map_sub, mvpoly_poly_eq_lem_2194, mvpoly_poly_eq_lem_2188, MvPolynomial.aeval_X, sub_self]

theorem surj_prop_of_mvpoly_poly_lem_4 (f : τ → MvPolynomial σ R) :
    Function.Surjective (mvpolyPolyMvpolyDef_226 f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpolyPolyMvpolyDef_182 f).symm x), ?_⟩
  rw [mvpoly_poly_eq_lem_2188, AlgEquiv.apply_symm_apply]

private theorem mvpoly_poly_eq_lem_160 (f : τ → MvPolynomial σ R) (x : MvpolyPolyMvpolyStruct24 f) :
    mvpolyPolyMvpolyDef_226 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((mvpolyPolyMvpolyDef_182 f).symm x)) = x := by
  rw [mvpoly_poly_eq_lem_2188, AlgEquiv.apply_symm_apply]

private def mvpolyPolyMvpolyDef_64 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem mvpoly_poly_eq_lem_1220 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    mvpolyPolyMvpolyDef_64 f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [mvpolyPolyMvpolyDef_64]

private theorem mvpoly_poly_eq_lem_430 (f : τ → MvPolynomial σ R) (i : σ) :
    mvpolyPolyMvpolyDef_64 f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [mvpolyPolyMvpolyDef_64]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_64 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    mvpolyPolyMvpolyDef_226 f p = mvpolyPolyMvpolyDef_182 f (mvpolyPolyMvpolyDef_64 f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [mvpoly_poly_eq_lem_2194, mvpoly_poly_eq_lem_1220]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, mvpoly_poly_eq_lem_554, mvpoly_poly_eq_lem_430]

private theorem mvpoly_poly_mem_lem_308 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ mvpolyPolyIdealDef_22 f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : mvpolyPolyIdealDef_72 f j ∈ mvpolyPolyIdealDef_22 f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * mvpolyPolyIdealDef_72 f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [mvpolyPolyIdealDef_72, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem mvpoly_poly_mem_lem_268 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyPolyMvpolyDef_64 f p)
      ∈ mvpolyPolyIdealDef_22 f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [mvpoly_poly_eq_lem_1220]
      exact mvpoly_poly_mem_lem_308 f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyPolyMvpolyDef_64 f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyPolyMvpolyDef_64 f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (mvpolyPolyMvpolyDef_64 f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (mvpolyPolyMvpolyDef_64 f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyPolyMvpolyDef_64 f q))
            * MvPolynomial.X i := by
        simp only [map_mul, mvpoly_poly_eq_lem_430, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def mvpolyPolyMvpolyDef_438 (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) σ where
  val := fun i => mvpolyPolyMvpolyDef_182 f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpolyPolyMvpolyDef_182 f).symm x)
  aeval_val_σ' := mvpoly_poly_eq_lem_160 f

private theorem matrix_linear_iff_of_mvpoly_poly_lem_22 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (mvpolyPolyMvpolyDef_438 f).ker ↔ mvpolyPolyMvpolyDef_226 f p = 0 := Iff.rfl

private theorem ideal_eq_of_mvpoly_poly_lem_64 (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (mvpolyPolyIdealDef_72 f)) = (mvpolyPolyMvpolyDef_438 f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (matrix_linear_iff_of_mvpoly_poly_lem_22 f _).2 (matrix_linear_eq_zero_of_mvpoly_poly_lem_4 f i)
  · intro p hp
    have hp' : mvpolyPolyMvpolyDef_226 f p = 0 := (matrix_linear_iff_of_mvpoly_poly_lem_22 f p).1 hp
    have h0 : mvpolyPolyMvpolyDef_64 f p = 0 := by
      have h1 := matrix_linear_eq_of_mvpoly_poly_lem_64 f p
      rw [hp'] at h1
      have h2 : mvpolyPolyMvpolyDef_182 f (mvpolyPolyMvpolyDef_64 f p) = mvpolyPolyMvpolyDef_182 f 0 := by
        rw [← h1, map_zero]
      exact (mvpolyPolyMvpolyDef_182 f).injective h2
    have hmem := mvpoly_poly_mem_lem_268 f p
    rwa [h0, map_zero, sub_zero] at hmem

def mvpolyPolyMvpolyDef_410 (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) σ τ where
  toGenerators := mvpolyPolyMvpolyDef_438 f
  relation := mvpolyPolyIdealDef_72 f
  span_range_relation_eq_ker := ideal_eq_of_mvpoly_poly_lem_64 f

def mvpolyPolyMvpolyDef_236 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) σ τ where
  toPresentation := mvpolyPolyMvpolyDef_410 f
  map := v
  map_inj := core_arithmetic_eq_lem_15176

@[simp] theorem matrix_linear_eq_of_mvpoly_poly_lem_88 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).relation = mvpolyPolyIdealDef_72 f :=
  rfl

@[simp] theorem matrix_linear_eq_of_mvpoly_poly_lem_524 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).map = v :=
  rfl

def matrixDef_322 (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem mvpoly_poly_deriv_eq_lem_134 (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    matrixDef_322 f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem mvpoly_poly_matrix_eq_lem_30 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).jacobiMatrix
      = -((matrixDef_322 f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_88, matrix_linear_eq_of_mvpoly_poly_lem_524,
    mvpolyPolyIdealDef_72, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, mvpoly_poly_deriv_eq_lem_134]

theorem det_card_eq_of_mvpoly_poly_lem [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).jacobian
      = (-1 : MvpolyPolyMvpolyStruct24 f) ^ Fintype.card τ * mvpolyPolyMvpolyDef_182 f (matrixDef_322 f v).det := by
  have mvpoly_poly_coeff_eq_lem_106 : ((matrixDef_322 f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (matrixDef_322 f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (matrixDef_322 f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    mvpoly_poly_matrix_eq_lem_30, Matrix.det_neg, mvpoly_poly_coeff_eq_lem_106, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact mvpoly_poly_eq_lem_2188 f _

theorem det_iff_of_mvpoly_poly_lem_2 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    IsUnit (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).jacobian ↔ IsUnit (matrixDef_322 f v).det := by
  rw [det_card_eq_of_mvpoly_poly_lem]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (mvpolyPolyMvpolyDef_182 f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (mvpolyPolyMvpolyDef_182 f))

end

end SchemesCurvesNs936
