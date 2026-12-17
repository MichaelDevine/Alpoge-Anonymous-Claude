module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEqZero3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543.AuxNs6012
open MvPolynomial aux_sym_5167.V.aux_sym_956

variable {K : Type} [Field K] [CharZero K]

def mvpolyRingHomAlgHomDef_20 (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem mvpoly_aeval_eq_lem_113 (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    mvpolyRingHomAlgHomDef_20 a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem eq_zero_of_mvpoly_lem_10 (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : mvpolyRingHomAlgHomDef_20 a p = 0)
    (d : ℕ) : mvpolyRingHomAlgHomDef_20 a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, mvpolyRingHomAlgHomDef_20 a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, mvpoly_aeval_eq_lem_113]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def aux_decl_194 (a : Fin 4 → K) (h0 : a 0 = 1) : ProjVarietyInternal ℚ where
  M := 3
  ideal := RingHom.ker (mvpolyRingHomAlgHomDef_20 a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := eq_zero_of_mvpoly_lem_10 a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, mvpoly_aeval_eq_lem_113, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def mvpolyLocalizationRingHomDef_8 : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem aux_injective_lem_129 : Function.Injective (mvpolyLocalizationRingHomDef_8 (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def mvpolyLocalizationRingHomDef (a : Fin 4 → K) (h0 : a 0 = 1) : (aux_decl_194 a h0).mvpolyLocalizationDef_2 →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((aux_decl_194 a h0).M + 1)) ℚ ⧸ (aux_decl_194 a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (mvpolyRingHomAlgHomDef_20 a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem mvpoly_localization_eq_lem_2 (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    mvpolyLocalizationRingHomDef a h0 ((aux_decl_194 a h0).aux_sym_271 i) = mvpolyLocalizationRingHomDef_8 (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold mvpolyLocalizationRingHomDef ProjVarietyInternal.aux_sym_271
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (mvpolyRingHomAlgHomDef_20 a) (Ideal.Quotient.mk (RingHom.ker (mvpolyRingHomAlgHomDef_20 a)) (X i))) = _
  rw [RingHom.kerLift_mk, mvpoly_aeval_eq_lem_113, aeval_X, map_mul]
  rfl

theorem aux_eq_lem_4756 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    mvpolyLocalizationRingHomDef a h0 ((aux_decl_194 a h0).aux_sym_271 i / (aux_decl_194 a h0).aux_sym_271 j) = mvpolyLocalizationRingHomDef_8 (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, mvpoly_localization_eq_lem_2, mvpoly_localization_eq_lem_2, mul_div_mul_right _ _ hX, map_div₀]

theorem aux_eq_lem_4505 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (aux_decl_194 a h0).auxDef_212) : ∃ k, mvpolyLocalizationRingHomDef_8 k = mvpolyLocalizationRingHomDef a h0 z := by
  let F : IntermediateField ℚ (aux_decl_194 a h0).mvpolyLocalizationDef_2 := ((mvpolyLocalizationRingHomDef_8 (K := K)).fieldRange.comap (mvpolyLocalizationRingHomDef a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (aux_decl_194 a h0).auxDef_212 ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (aux_eq_lem_4756 a h0 i j).symm⟩)
  exact hF z.2

def auxDef_12591 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (aux_decl_194 a h0).auxDef_212) : K := (aux_eq_lem_4505 a h0 z).choose

theorem aux_eq_lem_3418 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (aux_decl_194 a h0).auxDef_212) :
    mvpolyLocalizationRingHomDef_8 (auxDef_12591 a h0 z) = mvpolyLocalizationRingHomDef a h0 z := (aux_eq_lem_4505 a h0 z).choose_spec

def auxDef_567 (a : Fin 4 → K) (h0 : a 0 = 1) : (aux_decl_194 a h0).auxDef_212 →+* K where
  toFun := auxDef_12591 a h0
  map_one' := aux_injective_lem_129 (by
    rw [aux_eq_lem_3418, RingHom.map_one mvpolyLocalizationRingHomDef_8, OneMemClass.coe_one, RingHom.map_one (mvpolyLocalizationRingHomDef a h0)])
  map_mul' x y := aux_injective_lem_129 (by
    rw [aux_eq_lem_3418, RingHom.map_mul mvpolyLocalizationRingHomDef_8, aux_eq_lem_3418, aux_eq_lem_3418, MulMemClass.coe_mul,
      RingHom.map_mul (mvpolyLocalizationRingHomDef a h0)])
  map_zero' := aux_injective_lem_129 (by
    rw [aux_eq_lem_3418, RingHom.map_zero mvpolyLocalizationRingHomDef_8, ZeroMemClass.coe_zero, RingHom.map_zero (mvpolyLocalizationRingHomDef a h0)])
  map_add' x y := aux_injective_lem_129 (by
    rw [aux_eq_lem_3418, RingHom.map_add mvpolyLocalizationRingHomDef_8, aux_eq_lem_3418, aux_eq_lem_3418, AddMemClass.coe_add,
      RingHom.map_add (mvpolyLocalizationRingHomDef a h0)])

theorem aux_eq_lem_5367 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (aux_decl_194 a h0).auxDef_212) :
    mvpolyLocalizationRingHomDef_8 (auxDef_567 a h0 z) = mvpolyLocalizationRingHomDef a h0 z := aux_eq_lem_3418 a h0 z

theorem aux_eq_lem_12466 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (aux_decl_194 a h0).aux_sym_271 i / (aux_decl_194 a h0).aux_sym_271 j ∈ (aux_decl_194 a h0).auxDef_212) :
    auxDef_567 a h0 ⟨(aux_decl_194 a h0).aux_sym_271 i / (aux_decl_194 a h0).aux_sym_271 j, h⟩ = a i / a j :=
  aux_injective_lem_129 (by rw [aux_eq_lem_5367, ← aux_eq_lem_4756])

end aux_sym_5167.AuxNs288.AuxNs2543.AuxNs6012
