module
public import Proofs.Derivation.DerivationMvpolyPoly35
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open Polynomial IntermediateField.algebraAdjoinAdjoin aux_sym_5167.V.aux_sym_7037

namespace AuxNs88

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aux_lem_1260 {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def ringHomDef_118 (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem mvpoly_alg_hom_eq_lem_51 (z : Fin n → K) :
    (algebraMap (ring z) K).comp (ringHomDef_118 z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [ringHomDef_118]) fun i => by simp [ringHomDef_118]

theorem aeval_eq_of_mvpoly_poly_lem_2 (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (ringHomDef_118 z)) = auxDef_7241 z y P := by
  rw [aeval_def, eval₂_map, mvpoly_alg_hom_eq_lem_51]
  rfl

theorem aux_mem_lem_1870 {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end AuxNs88

open AuxNs88 in
public theorem aux_lem_13388 : AuxNs88 := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨h_step_16576, aux_sym_5102, -, hgen⟩ := hW
  haveI := aux_lem_1260 hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (ringHomDef_118 z), h_step_16576.map _, by rw [← aeval_def, aeval_eq_of_mvpoly_poly_lem_2, aux_sym_5102]⟩
  have aux_sym_8175 : IsIntegral (gen z) y := hyA.tower_top
  have h_step_10179 : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← h_step_10179]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic aux_sym_8175.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact aux_sym_8175.fg_adjoin_singleton⟩
  have h_step_35907 := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [h_step_35907, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (ringHomDef_118 z)) (by rw [aeval_eq_of_mvpoly_poly_lem_2]; exact aux_sym_5102)
  have aux_sym_2511 : auxDef_7241 z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← aeval_eq_of_mvpoly_poly_lem_2, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [aux_sym_2511, mul_comm c, mul_assoc]
  exact aux_mem_lem_1870 (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end aux_sym_5167.aux_sym_6159
