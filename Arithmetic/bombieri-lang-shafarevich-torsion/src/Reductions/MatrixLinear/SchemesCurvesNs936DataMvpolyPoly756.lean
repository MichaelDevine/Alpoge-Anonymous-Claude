import Mathlib

open scoped TensorProduct

namespace SchemesCurvesNs936
namespace MatrixLinearDataNs

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def mvpolyPolyDef_756 (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem mvpoly_poly_eq_lem_2070 (j : σ) :
    MvPolynomial.map (algebraMap S R) (mvpolyPolyDef_756 hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev MvpolyPolyIdealStruct164 : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))

private theorem mvpoly_poly_ideal_eq_lem_138 :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] MvpolyPolyIdealStruct164 hsurj P) := by
  have h_zmod_eq_hyp_14 : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] MvpolyPolyIdealStruct164 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] MvpolyPolyIdealStruct164 hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) q := by
    intro q
    rw [h_zmod_eq_hyp_14]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def matrixLinearDef_816 : Algebra.Generators S (MvpolyPolyIdealStruct164 hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (mvpoly_poly_ideal_eq_lem_138 hsurj P)
  aeval_val_σ' := Function.surjInv_eq (mvpoly_poly_ideal_eq_lem_138 hsurj P)

private theorem ideal_eq_lem_456 :
    Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)) = (matrixLinearDef_816 hsurj P).ker := by
  have zmodDef_48 : (matrixLinearDef_816 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (matrixLinearDef_816 hsurj P).val :
        MvPolynomial ι S →ₐ[S] MvpolyPolyIdealStruct164 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [zmodDef_48]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (matrixLinearDef_816 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (matrixLinearDef_816 hsurj P).ker ↔
      (MvPolynomial.aeval (matrixLinearDef_816 hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def matrixLinearDef_260 : Algebra.Presentation S (MvpolyPolyIdealStruct164 hsurj P) ι σ where
  toGenerators := matrixLinearDef_816 hsurj P
  relation := mvpolyPolyDef_756 hsurj P
  span_range_relation_eq_ker := ideal_eq_lem_456 hsurj P

noncomputable def matrixLinearDef_1104 :
    Algebra.PreSubmersivePresentation S (MvpolyPolyIdealStruct164 hsurj P) ι σ where
  toPresentation := matrixLinearDef_260 hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem matrix_linear_eq_lem_6504 (j : σ) :
    (matrixLinearDef_1104 hsurj P).relation j = mvpolyPolyDef_756 hsurj P j := rfl

@[simp] theorem matrix_linear_eq_lem_1402 :
    (matrixLinearDef_1104 hsurj P).map = P.map := rfl

abbrev MatrixLinearStruct294 : Type u := Localization.Away (matrixLinearDef_1104 hsurj P).jacobian

private theorem matrix_linear_prop_lem_1258 :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := MatrixLinearStruct294 hsurj P)
        (matrixLinearDef_1104 hsurj P).jacobian) (matrixLinearDef_1104 hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := MatrixLinearStruct294 hsurj P)
      (matrixLinearDef_1104 hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := MatrixLinearStruct294 hsurj P)
      (matrixLinearDef_1104 hsurj P).jacobian).jacobian_isUnit

noncomputable def matrixLinearDef_168 :
    Algebra.SubmersivePresentation S (MatrixLinearStruct294 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := MatrixLinearStruct294 hsurj P)
        (matrixLinearDef_1104 hsurj P).jacobian) (matrixLinearDef_1104 hsurj P)
  jacobian_isUnit := matrix_linear_prop_lem_1258 hsurj P

theorem matrix_linear_prop_lem_612 [Finite ι] :
    Algebra.IsStandardSmooth S (MatrixLinearStruct294 hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨matrixLinearDef_168 hsurj P⟩⟩

noncomputable def mvpolyPolyDef_84 :
    MvPolynomial ι R →ₐ[R] R ⊗[S] MatrixLinearStruct294 hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) (MvPolynomial.X i)))

private theorem mvpoly_poly_ideal_eq_lem_36 (f : MvPolynomial ι S) :
    mvpolyPolyDef_84 hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
        (MvPolynomial.C a) = algebraMap S (MvpolyPolyIdealStruct164 hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))).commutes a
    have hL : mvpolyPolyDef_84 hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] MatrixLinearStruct294 hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [mvpolyPolyDef_84, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] MatrixLinearStruct294 hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : mvpolyPolyDef_84 hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
              (MvPolynomial.X i))) := by
      simp [mvpolyPolyDef_84]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem matrix_linear_eq_zero_lem_538 (j : σ) :
    mvpolyPolyDef_84 hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
      (mvpolyPolyDef_756 hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := mvpoly_poly_ideal_eq_lem_36 hsurj P (mvpolyPolyDef_756 hsurj P j)
  rw [mvpoly_poly_eq_lem_2070 hsurj P j, hz] at h
  simpa using h

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_10 (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    mvpolyPolyDef_84 hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyPolyDef_84 hsurj P : MvPolynomial ι R →+* R ⊗[S] MatrixLinearStruct294 hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact matrix_linear_eq_zero_lem_538 hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem matrix_linear_eq_lem_882 :
    mvpolyPolyDef_84 hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyPolyDef_84 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact matrix_linear_eq_zero_lem_538 hsurj P j
  have h0 : mvpolyPolyDef_84 hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem matrix_linear_eq_lem_12952 (x y : B) :
    mvpolyPolyDef_84 hsurj P (P.σ' (x * y)) =
      mvpolyPolyDef_84 hsurj P (P.σ' x) * mvpolyPolyDef_84 hsurj P (P.σ' y) := by
  have det_exists_lem_30 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := matrix_linear_eq_zero_of_mvpoly_poly_lem_10 hsurj P _ det_exists_lem_30
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem matrix_linear_eq_zero_lem_612 :
    mvpolyPolyDef_84 hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, mvpolyPolyDef_84 hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
        (mvpolyPolyDef_756 hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← mvpoly_poly_eq_lem_2070 hsurj P j, mvpoly_poly_ideal_eq_lem_36]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyPolyDef_84 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem matrix_linear_eq_lem_2742 (x y : B) :
    mvpolyPolyDef_84 hsurj P (P.σ' (x + y)) =
      mvpolyPolyDef_84 hsurj P (P.σ' x) + mvpolyPolyDef_84 hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyPolyDef_84 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact matrix_linear_eq_zero_lem_538 hsurj P j
  have h0 : mvpolyPolyDef_84 hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem matrix_linear_eq_lem_10092 (r : R) :
    mvpolyPolyDef_84 hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] MatrixLinearStruct294 hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyPolyDef_84 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact matrix_linear_eq_zero_lem_538 hsurj P j
  have h0 : mvpolyPolyDef_84 hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : mvpolyPolyDef_84 hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] MatrixLinearStruct294 hsurj P) r := by
    have h_step_hyp_57348 := (mvpolyPolyDef_84 hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at h_step_hyp_57348
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def matrixLinearDef_1418 : B →ₐ[R] R ⊗[S] MatrixLinearStruct294 hsurj P where
  toFun b := mvpolyPolyDef_84 hsurj P (P.σ' b)
  map_one' := matrix_linear_eq_lem_882 hsurj P
  map_mul' := matrix_linear_eq_lem_12952 hsurj P
  map_zero' := matrix_linear_eq_zero_lem_612 hsurj P
  map_add' := matrix_linear_eq_lem_2742 hsurj P
  commutes' := matrix_linear_eq_lem_10092 hsurj P

theorem mvpoly_poly_eq_lem_1504 (q : MvPolynomial ι R) :
    matrixLinearDef_1418 hsurj P (MvPolynomial.aeval P.val q) = mvpolyPolyDef_84 hsurj P q := by
  have det_exists_lem_30 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := matrix_linear_eq_zero_of_mvpoly_poly_lem_10 hsurj P _ det_exists_lem_30
  rw [map_sub] at h
  have hf : matrixLinearDef_1418 hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = mvpolyPolyDef_84 hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem mvpoly_poly_eq_zero_lem_98 (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (mvpolyPolyDef_756 hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (mvpolyPolyDef_756 hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [mvpoly_poly_eq_lem_2070 hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (mvpolyPolyDef_756 hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def mvpolyPolyIdealDef_74 : MvpolyPolyIdealStruct164 hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (mvpoly_poly_eq_zero_lem_98 hsurj P)

@[simp] theorem mvpoly_poly_ideal_eq_lem_120 (q : MvPolynomial ι S) :
    mvpolyPolyIdealDef_74 hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem matrix_linear_prop_lem_1378 :
    IsUnit ((mvpolyPolyIdealDef_74 hsurj P).toRingHom (matrixLinearDef_1104 hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have zmodDef_48 : (matrixLinearDef_1104 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
        (MvPolynomial.X i) := rfl
  have artin_galois_eq_lem_782 : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (matrixLinearDef_1104 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) q := by
    have h : (MvPolynomial.aeval (matrixLinearDef_1104 hsurj P).val :
          MvPolynomial ι S →ₐ[S] MvpolyPolyIdealStruct164 hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [zmodDef_48]
    exact fun q => DFunLike.congr_fun h q
  have h_eq_hyp_8270 : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((matrixLinearDef_1104 hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, matrix_linear_eq_lem_1402,
      matrix_linear_eq_lem_6504, ← MvPolynomial.pderiv_map, mvpoly_poly_eq_lem_2070]
  have h1 : (matrixLinearDef_1104 hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact h_eq_hyp_8270 a b
  have diff_det_eq_of_matrix_lem_6 : MvPolynomial.map (algebraMap S R)
      ((matrixLinearDef_1104 hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((matrixLinearDef_1104 hsurj P).jacobiMatrix.det)
        = ((matrixLinearDef_1104 hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have h_mem_hyp_3684 : (matrixLinearDef_1104 hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P)))
        ((matrixLinearDef_1104 hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact artin_galois_eq_lem_782 _
  have h_lt_hyp_1456 : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (mvpolyPolyIdealDef_74 hsurj P ((matrixLinearDef_1104 hsurj P).jacobian)) := by
    have h_eq_hyp_322 : mvpolyPolyIdealDef_74 hsurj P ((matrixLinearDef_1104 hsurj P).jacobian) = P.jacobian := by
      rw [h_mem_hyp_3684, mvpoly_poly_ideal_eq_lem_120, h_lt_hyp_1456, ← diff_det_eq_of_matrix_lem_6]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [h_eq_hyp_322]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem matrix_linear_eq_lem_7326 (s : S) :
    ((IsLocalization.Away.lift (matrixLinearDef_1104 hsurj P).jacobian
        (matrix_linear_prop_lem_1378 hsurj P) : MatrixLinearStruct294 hsurj P →+* B))
      (algebraMap S (MatrixLinearStruct294 hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : MvpolyPolyIdealStruct164 hsurj P,
      ((IsLocalization.Away.lift (matrixLinearDef_1104 hsurj P).jacobian
          (matrix_linear_prop_lem_1378 hsurj P) : MatrixLinearStruct294 hsurj P →+* B))
        (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) x) =
        (mvpolyPolyIdealDef_74 hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) s, h]
  exact (mvpolyPolyIdealDef_74 hsurj P).commutes s

noncomputable def matrixLinearDef_612 : MatrixLinearStruct294 hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (matrixLinearDef_1104 hsurj P).jacobian
      (matrix_linear_prop_lem_1378 hsurj P) : MatrixLinearStruct294 hsurj P →+* B) with
    commutes' := matrix_linear_eq_lem_7326 hsurj P }

theorem matrix_linear_eq_lem_11200 (x : MvpolyPolyIdealStruct164 hsurj P) :
    matrixLinearDef_612 hsurj P (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) x) =
      mvpolyPolyIdealDef_74 hsurj P x := by
  have h : matrixLinearDef_612 hsurj P (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) x) =
      (IsLocalization.Away.lift (matrixLinearDef_1104 hsurj P).jacobian
        (matrix_linear_prop_lem_1378 hsurj P) : MatrixLinearStruct294 hsurj P →+* B)
        (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem surj_eq_lem_62 : Function.Surjective (matrixLinearDef_612 hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyPolyDef_756 hsurj P))) p), ?_⟩
  rw [matrix_linear_eq_lem_11200, mvpoly_poly_ideal_eq_lem_120, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def artinGaloisDef_28 : (R ⊗[S] MatrixLinearStruct294 hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (matrixLinearDef_612 hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem matrix_linear_eq_lem_4936 (q : MvpolyPolyIdealStruct164 hsurj P) :
    matrixLinearDef_1418 hsurj P (mvpolyPolyIdealDef_74 hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (MvpolyPolyIdealStruct164 hsurj P) (MatrixLinearStruct294 hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [mvpoly_poly_ideal_eq_lem_120, ← h1, mvpoly_poly_eq_lem_1504]
  exact mvpoly_poly_ideal_eq_lem_36 hsurj P p

private theorem matrix_linear_eq_lem_5326 (x : MatrixLinearStruct294 hsurj P) :
    matrixLinearDef_1418 hsurj P (matrixLinearDef_612 hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (matrixLinearDef_1418 hsurj P).toRingHom.comp (matrixLinearDef_612 hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        MatrixLinearStruct294 hsurj P →ₐ[S] R ⊗[S] MatrixLinearStruct294 hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (matrixLinearDef_1104 hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := matrix_linear_eq_lem_4936 hsurj P q
    rw [← matrix_linear_eq_lem_11200 hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem bij_eq_lem_18 : Function.Bijective (artinGaloisDef_28 hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (matrixLinearDef_1418 hsurj P) (artinGaloisDef_28 hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => matrixLinearDef_1418 hsurj P (artinGaloisDef_28 hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : artinGaloisDef_28 hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * matrixLinearDef_612 hsurj P x := by
          simp only [artinGaloisDef_28, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : matrixLinearDef_1418 hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : MatrixLinearStruct294 hsurj P) := (matrixLinearDef_1418 hsurj P).commutes r
        rw [h1, map_mul, h2, matrix_linear_eq_lem_5326,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := surj_eq_lem_62 hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [artinGaloisDef_28, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def bijDef_34 : (R ⊗[S] MatrixLinearStruct294 hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (artinGaloisDef_28 hsurj P) (bij_eq_lem_18 hsurj P)

theorem matrix_linear_eq_lem_634 (b' : MatrixLinearStruct294 hsurj P) :
    bijDef_34 hsurj P (1 ⊗ₜ[S] b') = matrixLinearDef_612 hsurj P b' := by
  have h : bijDef_34 hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * matrixLinearDef_612 hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem matrix_linear_eq_of_surj_lem [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨MatrixLinearStruct294 hsurj P, inferInstance, inferInstance, matrixLinearDef_612 hsurj P,
    matrix_linear_prop_lem_612 hsurj P, surj_eq_lem_62 hsurj P,
    bijDef_34 hsurj P, matrix_linear_eq_lem_634 hsurj P⟩

end Statement

end MatrixLinearDataNs
end SchemesCurvesNs936
