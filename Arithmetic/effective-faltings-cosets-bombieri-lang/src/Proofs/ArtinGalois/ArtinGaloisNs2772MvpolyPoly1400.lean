module
public import Proofs.ArtinGalois.ArtinGaloisNs2772AlternatingArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues.ArtinGaloisNs2772
open MvPolynomial Arithmetic2.V.SchemeSetting

variable {K : Type} [Field K] [CharZero K]

def mvpolyPolyDef_1400 (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem mvpoly_poly_eq_lem_2156 (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    mvpolyPolyDef_1400 a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_32 (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : mvpolyPolyDef_1400 a p = 0)
    (d : ℕ) : mvpolyPolyDef_1400 a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, mvpolyPolyDef_1400 a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, mvpoly_poly_eq_lem_2156]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def cone_2 (a : Fin 4 → K) (h0 : a 0 = 1) : PolynomialRingsNs1224 ℚ where
  M := 3
  ideal := RingHom.ker (mvpolyPolyDef_1400 a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := artin_galois_eq_zero_of_mvpoly_poly_lem_32 a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, mvpoly_poly_eq_lem_2156, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def mvpolyPolyInjDef_14 : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem mvpoly_poly_inj_eq_lem_10 : Function.Injective (mvpolyPolyInjDef_14 (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def mvpolyPolyDef_46 (a : Fin 4 → K) (h0 : a 0 = 1) : (cone_2 a h0).MvpolyPolyStruct28 →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((cone_2 a h0).M + 1)) ℚ ⧸ (cone_2 a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (mvpolyPolyDef_1400 a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem mvpoly_poly_eq_lem_532 (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    mvpolyPolyDef_46 a h0 ((cone_2 a h0).artinGaloisDef_50 i) = mvpolyPolyInjDef_14 (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold mvpolyPolyDef_46 PolynomialRingsNs1224.artinGaloisDef_50
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (mvpolyPolyDef_1400 a) (Ideal.Quotient.mk (RingHom.ker (mvpolyPolyDef_1400 a)) (X i))) = _
  rw [RingHom.kerLift_mk, mvpoly_poly_eq_lem_2156, aeval_X, map_mul]
  rfl

theorem artin_galois_eq_lem_2878 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    mvpolyPolyDef_46 a h0 ((cone_2 a h0).artinGaloisDef_50 i / (cone_2 a h0).artinGaloisDef_50 j) = mvpolyPolyInjDef_14 (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, mvpoly_poly_eq_lem_532, mvpoly_poly_eq_lem_532, mul_div_mul_right _ _ hX, map_div₀]

theorem artin_galois_exists_lem_262 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone_2 a h0).SchemesCurvesStruct8) : ∃ k, mvpolyPolyInjDef_14 k = mvpolyPolyDef_46 a h0 z := by
  let F : IntermediateField ℚ (cone_2 a h0).MvpolyPolyStruct28 := ((mvpolyPolyInjDef_14 (K := K)).fieldRange.comap (mvpolyPolyDef_46 a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (cone_2 a h0).SchemesCurvesStruct8 ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (artin_galois_eq_lem_2878 a h0 i j).symm⟩)
  exact hF z.2

def artinGaloisDef_1446 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone_2 a h0).SchemesCurvesStruct8) : K := (artin_galois_exists_lem_262 a h0 z).choose

theorem artin_galois_eq_lem_2056 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone_2 a h0).SchemesCurvesStruct8) :
    mvpolyPolyInjDef_14 (artinGaloisDef_1446 a h0 z) = mvpolyPolyDef_46 a h0 z := (artin_galois_exists_lem_262 a h0 z).choose_spec

def mvpolyPolyDef_80 (a : Fin 4 → K) (h0 : a 0 = 1) : (cone_2 a h0).SchemesCurvesStruct8 →+* K where
  toFun := artinGaloisDef_1446 a h0
  map_one' := mvpoly_poly_inj_eq_lem_10 (by
    rw [artin_galois_eq_lem_2056, RingHom.map_one mvpolyPolyInjDef_14, OneMemClass.coe_one, RingHom.map_one (mvpolyPolyDef_46 a h0)])
  map_mul' x y := mvpoly_poly_inj_eq_lem_10 (by
    rw [artin_galois_eq_lem_2056, RingHom.map_mul mvpolyPolyInjDef_14, artin_galois_eq_lem_2056, artin_galois_eq_lem_2056, MulMemClass.coe_mul,
      RingHom.map_mul (mvpolyPolyDef_46 a h0)])
  map_zero' := mvpoly_poly_inj_eq_lem_10 (by
    rw [artin_galois_eq_lem_2056, RingHom.map_zero mvpolyPolyInjDef_14, ZeroMemClass.coe_zero, RingHom.map_zero (mvpolyPolyDef_46 a h0)])
  map_add' x y := mvpoly_poly_inj_eq_lem_10 (by
    rw [artin_galois_eq_lem_2056, RingHom.map_add mvpolyPolyInjDef_14, artin_galois_eq_lem_2056, artin_galois_eq_lem_2056, AddMemClass.coe_add,
      RingHom.map_add (mvpolyPolyDef_46 a h0)])

theorem artin_galois_eq_lem_3296 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (cone_2 a h0).SchemesCurvesStruct8) :
    mvpolyPolyInjDef_14 (mvpolyPolyDef_80 a h0 z) = mvpolyPolyDef_46 a h0 z := artin_galois_eq_lem_2056 a h0 z

theorem artin_galois_eq_lem_7864 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (cone_2 a h0).artinGaloisDef_50 i / (cone_2 a h0).artinGaloisDef_50 j ∈ (cone_2 a h0).SchemesCurvesStruct8) :
    mvpolyPolyDef_80 a h0 ⟨(cone_2 a h0).artinGaloisDef_50 i / (cone_2 a h0).artinGaloisDef_50 j, h⟩ = a i / a j :=
  mvpoly_poly_inj_eq_lem_10 (by rw [artin_galois_eq_lem_3296, ← artin_galois_eq_lem_2878])

end Arithmetic2.Deduction.RationalValues.ArtinGaloisNs2772
