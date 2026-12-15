import Proofs.MatrixLinear.PolynomialRingsNs14MatrixLinear1592Part3

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.MatrixLinearNs768

namespace ArtinGaloisFieldNs2

theorem artin_galois_eq_lem_8932 {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def IsMvpolyPolyIdealIffPred20 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem ideal_iff_of_mvpoly_poly_lem_8 (r : MvPolynomial ι z.A) : IsMvpolyPolyIdealIffPred20 z q r = 0 ↔ r ∈ q := by
  simp [IsMvpolyPolyIdealIffPred20, Ideal.Quotient.eq_zero_iff_mem]

theorem artin_galois_mem_lem_4 (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem inj_prop_of_mvpoly_poly_lem {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((IsMvpolyPolyIdealIffPred20 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (ideal_iff_of_mvpoly_poly_lem_8 z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((IsMvpolyPolyIdealIffPred20 z q).comp C))

def schemesCurvesDef_62 : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem mvpoly_poly_eq_lem_1052 (a : z.A) : schemesCurvesDef_62 z q hC a = IsMvpolyPolyIdealIffPred20 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem artin_galois_eq_of_mvpoly_poly_lem_48 (r : MvPolynomial ι z.A) :
    eval₂ ((schemesCurvesDef_62 z q hC).comp z.A.subtype) (fun i => IsMvpolyPolyIdealIffPred20 z q (X i)) r = IsMvpolyPolyIdealIffPred20 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [mvpoly_poly_eq_lem_1052]) fun i => by simp) r

end Field

abbrev mvpolyPolyIdealDef_94 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (mvpolyPolyIdealDef_94 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem artin_galois_eq_lem_7474 (hq : q ≤ mvpolyPolyIdealDef_94 z x) (s : (mvpolyPolyIdealDef_94 z x).primeCompl) :
    IsUnit (IsMvpolyPolyIdealIffPred20 z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((ideal_iff_of_mvpoly_poly_lem_8 z q _).mp h))

variable (x) in
theorem mvpoly_poly_prime_le_lem_2 (s : (mvpolyPolyIdealDef_94 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def mvpolyPolyPrimeDef_28 (hq : q ≤ mvpolyPolyIdealDef_94 z x) : Localization.AtPrime (mvpolyPolyIdealDef_94 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (artin_galois_eq_lem_7474 z hq)

variable (x) in
def IsPrimeLePred12 : Localization.AtPrime (mvpolyPolyIdealDef_94 z x) →+* F :=
  IsLocalization.lift (mvpoly_poly_prime_le_lem_2 z x)

theorem artin_galois_le_lem_1298 (hq : q ≤ mvpolyPolyIdealDef_94 z x) : RingHom.ker (mvpolyPolyPrimeDef_28 z hq) ≤
    RingHom.ker (IsPrimeLePred12 z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mvpolyPolyIdealDef_94 z x).primeCompl l
  rw [RingHom.mem_ker, mvpolyPolyPrimeDef_28, artin_galois_eq_lem_8932, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((ideal_iff_of_mvpoly_poly_lem_8 z q a).mp h))
    · exact absurd h (artin_galois_eq_lem_7474 z hq s).ne_zero
  rw [RingHom.mem_ker, IsPrimeLePred12, artin_galois_eq_lem_8932, ha, zero_div]

def core_arithmetic_eq_lem_20738 (hq : q ≤ mvpolyPolyIdealDef_94 z x) : CoreArithmeticNs62 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (mvpolyPolyPrimeDef_28 z hq).range
  φ := (Ideal.Quotient.lift _ (IsPrimeLePred12 z x) fun _ h =>
      RingHom.mem_ker.mp (artin_galois_le_lem_1298 z hq h)).comp
    (RingHom.quotientKerEquivRange (mvpolyPolyPrimeDef_28 z hq)).symm.toRingHom

theorem prime_le_lem_30 (hq : q ≤ mvpolyPolyIdealDef_94 z x) (l : Localization.AtPrime (mvpolyPolyIdealDef_94 z x)) :
    mvpolyPolyPrimeDef_28 z hq l ∈ (core_arithmetic_eq_lem_20738 z hq).A :=
  ⟨l, rfl⟩

theorem artin_galois_eq_of_prime_lem_112 (hq : q ≤ mvpolyPolyIdealDef_94 z x) (l : Localization.AtPrime (mvpolyPolyIdealDef_94 z x)) :
    (core_arithmetic_eq_lem_20738 z hq).val (mvpolyPolyPrimeDef_28 z hq l) = IsPrimeLePred12 z x l := by
  simp only [CoreArithmeticNs62.val, prime_le_lem_30 z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (mvpolyPolyPrimeDef_28 z hq)).symm
      ⟨mvpolyPolyPrimeDef_28 z hq l, prime_le_lem_30 z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (IsPrimeLePred12 z x)
      (fun _ h => RingHom.mem_ker.mp (artin_galois_le_lem_1298 z hq h))
    ((RingHom.quotientKerEquivRange (mvpolyPolyPrimeDef_28 z hq)).symm ⟨mvpolyPolyPrimeDef_28 z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem artin_galois_eq_lem_4848 (hq : q ≤ mvpolyPolyIdealDef_94 z x) : MatrixLinearNs82 (core_arithmetic_eq_lem_20738 z hq) := by
  rintro _ ⟨l, rfl⟩ core_arithmetic_eq_lem_15176
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mvpolyPolyIdealDef_94 z x).primeCompl l
  rw [artin_galois_eq_of_prime_lem_112, IsPrimeLePred12, artin_galois_eq_lem_8932, div_ne_zero_iff] at core_arithmetic_eq_lem_15176
  have ha : a ∈ (mvpolyPolyIdealDef_94 z x).primeCompl := fun h => core_arithmetic_eq_lem_15176.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [mvpolyPolyPrimeDef_28, artin_galois_eq_lem_8932, inv_div]

end ArtinGaloisFieldNs2

open ArtinGaloisFieldNs2 in
theorem artin_galois_eq_lem_7936 : ArtinGaloisFieldNs2 := by
  intro K F ι _ _ _ _ _ z T x q hq hK h_ideal_hyp_104 hT
  have := hq
  have := artin_galois_mem_lem_4 z hK
  have hC := inj_prop_of_mvpoly_poly_lem hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (schemesCurvesDef_62 z q hC).toAlgebra
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => IsMvpolyPolyIdealIffPred20 z q (X i)) r = IsMvpolyPolyIdealIffPred20 z q r := artin_galois_eq_of_mvpoly_poly_lem_48 z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (schemesCurvesDef_62 z q hC).toAlgebra,
    fun i => IsMvpolyPolyIdealIffPred20 z q (X i), core_arithmetic_eq_lem_20738 z h_ideal_hyp_104, artin_galois_eq_lem_4848 z h_ideal_hyp_104, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ideal_iff_of_mvpoly_poly_lem_8]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = mvpolyPolyPrimeDef_28 z h_ideal_hyp_104
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (mvpolyPolyIdealDef_94 z x)) (C ⟨f, hf⟩)) := by
      rw [mvpolyPolyPrimeDef_28, IsLocalization.lift_eq]
      exact mvpoly_poly_eq_lem_1052 z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨prime_le_lem_30 z h_ideal_hyp_104 _, ?_⟩
    rw [artin_galois_eq_of_prime_lem_112, IsPrimeLePred12, IsLocalization.lift_eq]
    simp [CoreArithmeticNs62.val, hf]
  · have e : IsMvpolyPolyIdealIffPred20 z q (X i) = mvpolyPolyPrimeDef_28 z h_ideal_hyp_104
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (mvpolyPolyIdealDef_94 z x)) (X i)) := by
      rw [mvpolyPolyPrimeDef_28, IsLocalization.lift_eq]
    change IsMvpolyPolyIdealIffPred20 z q (X i) ∈ (core_arithmetic_eq_lem_20738 z h_ideal_hyp_104).A ∧ (core_arithmetic_eq_lem_20738 z h_ideal_hyp_104).val (IsMvpolyPolyIdealIffPred20 z q (X i)) = x i
    rw [e]
    refine ⟨prime_le_lem_30 z h_ideal_hyp_104 _, ?_⟩
    rw [artin_galois_eq_of_prime_lem_112, IsPrimeLePred12, IsLocalization.lift_eq]
    simp
  · have tower : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, mvpoly_poly_eq_lem_1052,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((ideal_iff_of_mvpoly_poly_lem_8 z q _).mp ?_)
    rw [← hp, ← matrix_linear_eq_of_mvpoly_poly_lem_12, show (fun t : T => IsMvpolyPolyIdealIffPred20 z q (X (t : ι))) =
        (fun i => IsMvpolyPolyIdealIffPred20 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, IsMvpolyPolyIdealIffPred20 z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => IsMvpolyPolyIdealIffPred20 z q (X i)) := by
      intro r
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
