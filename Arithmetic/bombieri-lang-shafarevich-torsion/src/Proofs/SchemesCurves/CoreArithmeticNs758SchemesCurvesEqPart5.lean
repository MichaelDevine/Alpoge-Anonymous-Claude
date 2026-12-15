module
public import Proofs.CoreArithmetic.CoreArithmeticNs758CoreArithmeticExistsPart3
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart19
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 MvPolynomial

private theorem schemes_curves_eq_lem_4020 : matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [matrixLinearDef_4]

private noncomputable def injSurjDef : ℤ ≃ₐ[ℤ] matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ schemes_curves_eq_lem_4020.symm)

private theorem surj_prop_lem_64 :
    Function.Surjective (algebraMap ℤ (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨injSurjDef.symm b, by
    rw [← injSurjDef.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance h_step_hyp_56918 : IsNoetherianRing (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) surj_prop_lem_64

private theorem schemes_curves_eq_lem_1540 (c : Unit) :
    artin_galois_eq_lem_7100 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [artin_galois_eq_lem_7100, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def bijDef_20 (c : Unit) :
    matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ) ≃ₐ[matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)]
      artin_galois_eq_lem_7100 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (schemes_curves_eq_lem_1540 c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem surj_prop_lem_68 (c : Unit) :
    Function.Surjective (algebraMap (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ))
      (artin_galois_eq_lem_7100 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(bijDef_20 c).symm x, by
    rw [← (bijDef_20 c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem schemes_curves_prop_lem_962 :
    Transcendental (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h surj_prop_lem_64 Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem schemes_curves_prop_lem_90 :
    IsMvpolyPolyIdealEqZeroPred10 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 schemes_curves_prop_lem_962).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem submodule_eq_lem_138 (m : ℕ) :
    abs_exists_lem_108 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [abs_exists_lem_108, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def schemesCurvesDef_324 (m : ℕ) :
    abs_exists_lem_108 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)] matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (submodule_eq_lem_138 m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem schemes_curves_eq_lem_2122 {m : ℕ}
    (s : abs_exists_lem_108 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : schemesCurvesDef_324 m s = 1 := by
  rw [schemesCurvesDef_324, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def schemesCurvesDef_184 :
    SchemesCurvesNs168 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  val_fld_3646 _ j := j.elim0
  volume := 1
  minor _ := 1
  matrix_det_eq_fld _ := by simp
  ideal_eq_fld := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem schemes_curves_eq_lem_2912 (c : Unit) : schemesCurvesDef_184.IsDerivSumEqZeroPred c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (surj_prop_lem_68 c)
  exact Subsingleton.elim _ _

private theorem schemes_curves_prop_of_ideal_lem_278 (c : Unit) :
    Algebra.Smooth (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ))
      (artin_galois_eq_lem_7100 (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (bijDef_20 c)

private theorem schemes_curves_eq_lem_2156 : Algebra.FormallySmooth ℤ (matrixLinearDef_4 (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv injSurjDef

private noncomputable def core_arithmetic_exists_lem_1110 (h : MatrixLinearNs8.MvpolyPolyIdealStruct190) :
    MatrixLinearNs1642 ℤ (RatFunc ℚ) 0 where
  val_fld_466 := Unit
  val_fld_2828 := Unit
  Open := Unit
  PolynomialRingsNs232 := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  witt_subspace_ne_zero_lem_272 _ := RatFunc.X_ne_zero
  prop_fld_604 _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  prop_fld_80 _ := ⟨0, by simp⟩
  deriv j := j.elim0
  val_fld_3646 _ j := j.elim0
  volume := 1
  minor _ := 1
  val_fld_4926 := 0
  val_fld_3212 := 0
  deriv_eq_fld_2 j := j.elim0
  prop_fld_432 _ j := j.elim0
  prop_fld_422 := by simp
  prop_fld_930 _ := schemesCurvesDef_184
  deriv_eq_fld_4 _ j := j.elim0
  prop_fld_1650 _ := rfl
  prop_fld_1182 _ := rfl
  prop_fld_1278 _ _ := (map_one _).symm
  smooth _ := schemes_curves_prop_of_ideal_lem_278
  faithful _ := schemes_curves_eq_lem_2912
  IsMatrixLinearIffPred80 _ := schemes_curves_prop_lem_90
  order := (MatrixLinearStruct312 h (fun _ ↦ RatFunc.X_ne_zero) schemes_curves_prop_lem_90
    schemes_curves_prop_of_ideal_lem_278).choose
  polynomial_rings_le_lem_78 _ := (MatrixLinearStruct312 h (fun _ ↦ RatFunc.X_ne_zero) schemes_curves_prop_lem_90
    schemes_curves_prop_of_ideal_lem_278).choose_spec
  rank := 0
  projective _ := .of_equiv' (schemesCurvesDef_324 _).symm
  finrank_eq _ := by rw [(schemesCurvesDef_324 _).finrank_eq, Module.finrank_self]
  mvpolyPolyDef_66 _ _ := 1
  coreArithmeticDef_1082 := 0
  prop_fld_286 _ _ := by simp
  form _ _ := (schemesCurvesDef_324 _).toLinearMap
  prop_fld_1378 _ _ _ := by
    rw [map_one]
    exact schemes_curves_eq_lem_2122 _ (by simp [prodDef_62])
  sum_exists_fld _ := ⟨fun _ ↦ (schemesCurvesDef_324 _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  schemes_curves_prop_lem_1272 := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((bijDef_20 ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  val_fld_3806 := 0
  prop_fld_1590 f := f.elim
  prop_fld_1430 f := f.elim
  val_fld_5350 _ := by
    convert schemes_curves_eq_lem_2156
    exact Subsingleton.elim _ _
  schemesCurvesDef_726 _ f := f.elim

private noncomputable def schemesCurvesDef_848 (h : MatrixLinearNs8.MvpolyPolyIdealStruct190) (k : Type) [Field k] :
    (core_arithmetic_exists_lem_1110 h).MatrixLinearNs112 k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  IsMatrixLinearIffPred80 := MvPolynomial.gradedAlgebra
  prop_fld_456 := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  prop_fld_2044 d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  val_fld_2800 := by simp [core_arithmetic_exists_lem_1110]
  prop_fld_1772 _ := by simp [core_arithmetic_exists_lem_1110]
  prop_fld_944 f := f.elim
  matrix_linear_mem_of_val_lem u v _ hu := by simpa [core_arithmetic_exists_lem_1110] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, submodule_abs_mem_lem_46 (core_arithmetic_exists_lem_1110 h).coord a c⟩ :
        artin_galois_eq_lem_7100 (matrixLinearDef_4 (RatFunc ℚ) ((core_arithmetic_exists_lem_1110 h).den i)) (core_arithmetic_exists_lem_1110 h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem schemes_curves_eq_lem_1390 : IsCoreArithmeticEqPred902 := fun h ↦
  ⟨core_arithmetic_exists_lem_1110 h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨schemesCurvesDef_848 h k⟩⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
