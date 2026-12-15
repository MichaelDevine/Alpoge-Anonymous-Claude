module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open Polynomial IntermediateField.algebraAdjoinAdjoin Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs22

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem polynomial_rings_prop_lem_76 {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def mvpolyPolyDef_1042 (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem mvpoly_poly_eq_lem_1944 (z : Fin n → K) :
    (algebraMap (ring z) K).comp (mvpolyPolyDef_1042 z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_1042]) fun i => by simp [mvpolyPolyDef_1042]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_362 (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (mvpolyPolyDef_1042 z)) = mvpolyPolyDef_778 z y P := by
  rw [aeval_def, eval₂_map, mvpoly_poly_eq_lem_1944]
  rfl

theorem polynomial_rings_mem_lem_428 {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end PolynomialRingsNs22

open PolynomialRingsNs22 in
public theorem inj_eq_lem_232 : PolynomialRingsNs22 := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨h_step_hyp_18768, witt_subspace_prop_of_mvpoly_poly_lem_138, -, hgen⟩ := hW
  haveI := polynomial_rings_prop_lem_76 hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (mvpolyPolyDef_1042 z), h_step_hyp_18768.map _, by rw [← aeval_def, polynomial_rings_eq_of_mvpoly_poly_lem_362, witt_subspace_prop_of_mvpoly_poly_lem_138]⟩
  have polynomial_rings_eq_lem_5492 : IsIntegral (gen z) y := hyA.tower_top
  have h_closed_hyp_32 : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← h_closed_hyp_32]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic polynomial_rings_eq_lem_5492.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact polynomial_rings_eq_lem_5492.fg_adjoin_singleton⟩
  have h_sum_hyp_218 := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [h_sum_hyp_218, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (mvpolyPolyDef_1042 z)) (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_362]; exact witt_subspace_prop_of_mvpoly_poly_lem_138)
  have diff_deriv_eq_lem_12 : mvpolyPolyDef_778 z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_362, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [diff_deriv_eq_lem_12, mul_comm c, mul_assoc]
  exact polynomial_rings_mem_lem_428 (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end Arithmetic2.DivisorialModels
