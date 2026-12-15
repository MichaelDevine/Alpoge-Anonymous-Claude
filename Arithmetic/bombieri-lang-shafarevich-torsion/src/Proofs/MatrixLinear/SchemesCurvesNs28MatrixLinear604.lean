module
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearNs708
public import Proofs.SchemesCurves.SchemesCurvesNs28SchemesCurves716

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev matrixLinearDef_604 : MatrixLinearNs708 k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  ComplexAnalyticNs64 := Unit
  Func := Unit
  PolynomialRingsNs232 := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  polynomialRingsDef_1236 := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  val_fld_3806 := 0
  prop_fld_932 _ := by rw [map_one]; exact isHomogeneous_one Unit k
  val_fld_294 := 0
  coreArithmeticDef_1082 := 0
  val_fld_3212 := 0

noncomputable def mvpolyPolyDef_1114 : SchemesCurvesNs160 ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  prop_fld_942 _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem matrix_linear_prop_lem_2332 {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (schemesCurvesDef_750 π).TensorLiouvilleNs20 1 := fun z γ => by
  have h : ∀ l j, (schemesCurvesDef_750 π).form l ((schemesCurvesDef_320 π).schemesCurvesDef_20 (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev convexMeasureDef_26 : ArtinGaloisNs80 (matrixLinearDef_604 k) (MvPolynomial Unit k) where
  val_fld_1912 := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  schemesCurvesDef_320 := schemesCurvesDef_320 (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  prop_fld_1670 _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  val_fld_5350 := inferInstance
  schemesCurvesDef_726 _ := mvpolyPolyDef_1114
  schemesCurvesDef_750 := schemesCurvesDef_750 _
  matrix_linear_prop_lem_2332 := matrix_linear_prop_lem_2332 _

noncomputable def matrixLinearDef_1380 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (schemesCurvesDef_320 π).SchemesCurvesNs576 (schemesCurvesDef_320 π') where
  mvpolyPolySuppDef_80 := φ
  onFun := schemesCurvesDef_36 φ
  matrix := 1
  prop_fld_790 r := by ext <;> simp [algebraMap_eq_inl, schemesCurvesDef_36]
  prop_fld_2246 _ _ _ := trivial
  prop_fld_1334 _ := map_one _
  sum_eq_fld b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [schemesCurvesDef_320, schemes_curves_eq_lem_3510, schemesCurvesDef_36]

theorem matrix_linear_prop_lem_8 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (schemesCurvesDef_750 π).PolynomialRingsValuesNs (schemesCurvesDef_750 π') (matrixLinearDef_1380 π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [schemesCurvesDef_750, matrixLinearDef_1380, schemesCurvesDef_36], fun l ω => by
    cases l <;> simp [schemesCurvesDef_750, matrixLinearDef_1380, schemesCurvesDef_36, SchemesCurvesNs262.SchemesCurvesNs576.push]⟩

noncomputable def tensorLiouvilleDef_6 {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem matrix_linear_eq_of_mvpoly_poly_lem_546 {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    tensorLiouvilleDef_6 V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [tensorLiouvilleDef_6, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def IsMvpolyPolyAbsExistsPred38 (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem matrix_linear_mem_of_mvpoly_poly_lem_72 (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, IsMvpolyPolyAbsExistsPred38 d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def matrixLinearDef_1280 : (convexMeasureDef_26 k).schemesCurvesDef_320.DegDegStruct where
  val_fld_1308 d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := IsMvpolyPolyAbsExistsPred38
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  prop_fld_1448 := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  deg_eq_fld_2 := top_unique fun v _ => matrix_linear_mem_of_mvpoly_poly_lem_72 v
  prop_fld_1968 _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (matrix_linear_mem_of_mvpoly_poly_lem_72 v)
  twist V _ ξ τ := by
    let h_poly_hyp_58 : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (tensorLiouvilleDef_6 V ((h_poly_hyp_58.comp Polynomial.C).comp C) τ
      (h_poly_hyp_58.comp Polynomial.C (X ()))) (h_poly_hyp_58 Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * h_poly_hyp_58 _
    rw [Polynomial.eval₂_monomial, matrix_linear_eq_of_mvpoly_poly_lem_546 _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def mvpolyPolyDef_160 (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_458 (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    mvpolyPolyDef_160 k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact matrix_linear_eq_of_mvpoly_poly_lem_546 (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def matrixLinearDef_1006 (t : kˣ) : (convexMeasureDef_26 k).MatrixLinearNs2736 (matrixLinearDef_1280 k) t where
  toSchemesCurvesNs576 := matrixLinearDef_1380 (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (mvpolyPolyDef_160 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  val_fld_4256 := mvpolyPolyDef_160 k t
  prop_fld_902 _ _ ha := by rw [matrix_linear_eq_of_mvpoly_poly_lem_458 k t ha, smul_eq_C_mul]
  prop_fld_1528 _ := rfl
  deg_mem_fld := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change schemesCurvesDef_36 _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : schemesCurvesDef_36 (mvpolyPolyDef_160 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [schemesCurvesDef_36]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [schemesCurvesDef_36, algebraMap_eq_inl, matrix_linear_eq_of_mvpoly_poly_lem_458 k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using matrix_linear_prop_lem_8 (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (mvpolyPolyDef_160 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  det_fld := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev matrixLinearDef_8 : MatrixLinearNs52 (matrixLinearDef_604 k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := convexMeasureDef_26 k
  loc _ := convexMeasureDef_26 k
  res _ :=
    { toSchemesCurvesNs576 := matrixLinearDef_1380 (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      val_fld_3996 := RingHom.id _
      prop_fld_2260 _ := rfl
      prop_fld_2156 _ := by ext1 <;> simp [matrixLinearDef_1380, schemesCurvesDef_36]
      prop_fld_750 _ _ _ := trivial
      prop_fld_418 _ := rfl
      prop_fld_1528 _ := rfl
      inj_fld_4 := Function.injective_id
      compatible := matrix_linear_prop_lem_8 _ _ _
      det_fld := Matrix.det_one }
  inj_prop_lem_228 := Function.injective_id
  convex_measure_eq_lem_4896 z _ := ⟨z, rfl⟩
  prop_fld_2212 _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := schemes_curves_lt_lem_16 _
  schemesCurvesDef_280 := matrixLinearDef_1280 k
  prop_fld_64 _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  matrixLinearDef_136 := matrixLinearDef_1006 k

theorem matrix_linear_prop_of_mvpoly_poly_lem_314 {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (matrixLinearDef_8 k).Regular2 x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem matrix_linear_prop_of_mvpoly_poly_lem_140 {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (matrixLinearDef_8 k).CoreArithmeticNs150 x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24.SchemesCurvesNs28
