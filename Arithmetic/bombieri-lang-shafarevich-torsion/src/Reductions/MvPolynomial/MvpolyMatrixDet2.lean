import Mathlib

universe u

namespace AuxNs6572

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def mvpolyDef_349 (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance h_step_40302 (f : τ → MvPolynomial σ R) : CommRing (mvpolyDef_349 f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance h_step_23144 (f : τ → MvPolynomial σ R) : Algebra R (mvpolyDef_349 f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def mvpolyAlgHomDef_14 (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] mvpolyDef_349 f :=
  AlgEquiv.refl

def mvpolyAlgHomAevalDef_38 (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] mvpolyDef_349 f :=
  (mvpolyAlgHomDef_14 f).toAlgHom.comp (MvPolynomial.aeval f)

instance h_step_1336 (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (mvpolyDef_349 f) :=
  (mvpolyAlgHomAevalDef_38 f).toRingHom.toAlgebra

theorem mvpoly_alg_hom_eq_lem_46 (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (mvpolyDef_349 f) p = mvpolyAlgHomDef_14 f (MvPolynomial.aeval f p) :=
  rfl

private theorem mvpoly_alg_hom_eq_lem_10 (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (mvpolyDef_349 f) r
      = algebraMap (MvPolynomial τ R) (mvpolyDef_349 f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [mvpoly_alg_hom_eq_lem_46, AlgHom.commutes, AlgEquiv.commutes]

instance h_step_47224 (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (mvpolyDef_349 f) :=
  IsScalarTower.of_algebraMap_eq (mvpoly_alg_hom_eq_lem_10 f)

def mvpolyRingHomDef_5 (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev mvpolyIdealDef_6 (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (mvpolyRingHomDef_5 f))

def mvpolyAlgHomAevalDef_17 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] mvpolyDef_349 f :=
  MvPolynomial.aeval (fun i : σ => mvpolyAlgHomDef_14 f (MvPolynomial.X i))

theorem mvpoly_eq_lem_46 (f : τ → MvPolynomial σ R) (i : σ) :
    mvpolyAlgHomAevalDef_17 f (MvPolynomial.X i) = mvpolyAlgHomDef_14 f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem mvpoly_aeval_eq_lem_118 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    mvpolyAlgHomAevalDef_17 f (MvPolynomial.C a) = mvpolyAlgHomDef_14 f (MvPolynomial.aeval f a) := by
  have h : mvpolyAlgHomAevalDef_17 f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (mvpolyDef_349 f) a := by
    simp [mvpolyAlgHomAevalDef_17]
  rw [h, mvpoly_alg_hom_eq_lem_46]

private theorem mvpoly_ring_hom_eq_lem_18 (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    mvpolyAlgHomAevalDef_17 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = mvpolyAlgHomDef_14 f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, mvpoly_aeval_eq_lem_118, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, mvpoly_eq_lem_46]

theorem eq_zero_of_mvpoly_lem_2 (f : τ → MvPolynomial σ R) (i : τ) :
    mvpolyAlgHomAevalDef_17 f (mvpolyRingHomDef_5 f i) = 0 := by
  simp only [mvpolyRingHomDef_5, map_sub, mvpoly_aeval_eq_lem_118, mvpoly_ring_hom_eq_lem_18, MvPolynomial.aeval_X, sub_self]

theorem surjective_of_mvpoly_lem_2 (f : τ → MvPolynomial σ R) :
    Function.Surjective (mvpolyAlgHomAevalDef_17 f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpolyAlgHomDef_14 f).symm x), ?_⟩
  rw [mvpoly_ring_hom_eq_lem_18, AlgEquiv.apply_symm_apply]

private theorem mvpoly_ring_hom_eq_lem (f : τ → MvPolynomial σ R) (x : mvpolyDef_349 f) :
    mvpolyAlgHomAevalDef_17 f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((mvpolyAlgHomDef_14 f).symm x)) = x := by
  rw [mvpoly_ring_hom_eq_lem_18, AlgEquiv.apply_symm_apply]

private def mvpolyRingHomAlgHomDef_6 (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem mvpoly_aeval_eq_lem_63 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    mvpolyRingHomAlgHomDef_6 f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [mvpolyRingHomAlgHomDef_6]

private theorem mvpoly_eq_lem_39 (f : τ → MvPolynomial σ R) (i : σ) :
    mvpolyRingHomAlgHomDef_6 f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [mvpolyRingHomAlgHomDef_6]

private theorem eq_of_mvpoly_lem_26 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    mvpolyAlgHomAevalDef_17 f p = mvpolyAlgHomDef_14 f (mvpolyRingHomAlgHomDef_6 f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [mvpoly_aeval_eq_lem_118, mvpoly_aeval_eq_lem_63]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, mvpoly_eq_lem_46, mvpoly_eq_lem_39]

private theorem mvpoly_ring_hom_mem_lem_3 (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ mvpolyIdealDef_6 f := by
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
      have hrel : mvpolyRingHomDef_5 f j ∈ mvpolyIdealDef_6 f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * mvpolyRingHomDef_5 f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [mvpolyRingHomDef_5, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem mvpoly_ring_hom_mem_lem_2 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyRingHomAlgHomDef_6 f p)
      ∈ mvpolyIdealDef_6 f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [mvpoly_aeval_eq_lem_63]
      exact mvpoly_ring_hom_mem_lem_3 f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyRingHomAlgHomDef_6 f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyRingHomAlgHomDef_6 f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (mvpolyRingHomAlgHomDef_6 f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (mvpolyRingHomAlgHomDef_6 f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (mvpolyRingHomAlgHomDef_6 f q))
            * MvPolynomial.X i := by
        simp only [map_mul, mvpoly_eq_lem_39, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def mvpolyRingHomDef_19 (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (mvpolyDef_349 f) σ where
  val := fun i => mvpolyAlgHomDef_14 f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpolyAlgHomDef_14 f).symm x)
  aeval_val_σ' := mvpoly_ring_hom_eq_lem f

private theorem iff_of_mvpoly_lem_24 (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (mvpolyRingHomDef_19 f).ker ↔ mvpolyAlgHomAevalDef_17 f p = 0 := Iff.rfl

private theorem ideal_eq_of_mvpoly_lem_10 (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (mvpolyRingHomDef_5 f)) = (mvpolyRingHomDef_19 f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (iff_of_mvpoly_lem_24 f _).2 (eq_zero_of_mvpoly_lem_2 f i)
  · intro p hp
    have hp' : mvpolyAlgHomAevalDef_17 f p = 0 := (iff_of_mvpoly_lem_24 f p).1 hp
    have h0 : mvpolyRingHomAlgHomDef_6 f p = 0 := by
      have h1 := eq_of_mvpoly_lem_26 f p
      rw [hp'] at h1
      have h2 : mvpolyAlgHomDef_14 f (mvpolyRingHomAlgHomDef_6 f p) = mvpolyAlgHomDef_14 f 0 := by
        rw [← h1, map_zero]
      exact (mvpolyAlgHomDef_14 f).injective h2
    have hmem := mvpoly_ring_hom_mem_lem_2 f p
    rwa [h0, map_zero, sub_zero] at hmem

def mvpolyDef_319 (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (mvpolyDef_349 f) σ τ where
  toGenerators := mvpolyRingHomDef_19 f
  relation := mvpolyRingHomDef_5 f
  span_range_relation_eq_ker := ideal_eq_of_mvpoly_lem_10 f

def mvpolyDef_187 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (aux_sym_6589 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (mvpolyDef_349 f) σ τ where
  toPresentation := mvpolyDef_319 f
  map := v
  map_inj := aux_sym_6589

@[simp] theorem eq_of_mvpoly_lem_49 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (aux_sym_6589 : Function.Injective v) :
    (mvpolyDef_187 f v aux_sym_6589).relation = mvpolyRingHomDef_5 f :=
  rfl

@[simp] theorem eq_of_mvpoly_lem_258 (f : τ → MvPolynomial σ R) (v : τ → σ)
    (aux_sym_6589 : Function.Injective v) :
    (mvpolyDef_187 f v aux_sym_6589).map = v :=
  rfl

def matrixDef_117 (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem mvpoly_eq_lem_96 (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    matrixDef_117 f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem mvpoly_ring_hom_eq_lem_11 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    (mvpolyDef_187 f v aux_sym_6589).jacobiMatrix
      = -((matrixDef_117 f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [eq_of_mvpoly_lem_49, eq_of_mvpoly_lem_258,
    mvpolyRingHomDef_5, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, mvpoly_eq_lem_96]

theorem det_card_eq_of_mvpoly_lem [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    (mvpolyDef_187 f v aux_sym_6589).jacobian
      = (-1 : mvpolyDef_349 f) ^ Fintype.card τ * mvpolyAlgHomDef_14 f (matrixDef_117 f v).det := by
  have aux_sym_5060 : ((matrixDef_117 f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (matrixDef_117 f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (matrixDef_117 f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    mvpoly_ring_hom_eq_lem_11, Matrix.det_neg, aux_sym_5060, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact mvpoly_ring_hom_eq_lem_18 f _

theorem det_iff_of_mvpoly_lem [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    IsUnit (mvpolyDef_187 f v aux_sym_6589).jacobian ↔ IsUnit (matrixDef_117 f v).det := by
  rw [det_card_eq_of_mvpoly_lem]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (mvpolyAlgHomDef_14 f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (mvpolyAlgHomDef_14 f))

end

end AuxNs6572
