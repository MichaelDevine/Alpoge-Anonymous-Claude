import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq24

namespace aux_sym_1701

open Polynomial

theorem ne_of_intermediate_field_lem {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] (s p : L) (top : ∀ M : IntermediateField K L, p ∈ M → M = ⊤) :
    {t : ℕ | Algebra.adjoin K {s + t * p} ≠ ⊤}.Finite := by
  have fin := Field.finite_intermediateField_of_exists_primitive_element K L
    (Field.exists_primitive_element K L)
  let M : ℕ → IntermediateField K L := fun t => IntermediateField.adjoin K {s + t * p}
  have f2 : {t | M t ≠ ⊤}.Finite := Set.Finite.of_finite_image (f := M) (Set.toFinite _)
    fun t ht t' _ e => by_contra fun c => ht (top _ (by
      have h1 : s + t * p ∈ M t := IntermediateField.mem_adjoin_simple_self _ _
      have h2 : s + t' * p ∈ M t := e ▸ IntermediateField.mem_adjoin_simple_self _ _
      have c' : (t : K) - t' ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne c)
      have := (M t).smul_mem (x := ((t : K) - t')⁻¹) (sub_mem h1 h2)
      convert this using 1
      rw [eq_inv_smul_iff₀ c', Algebra.smul_def, map_sub, map_natCast, map_natCast]
      ring))
  refine f2.subset fun t ht c => ht ?_
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)]
  exact congrArg IntermediateField.toSubalgebra c

variable {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
  [Module.Finite A R] [IsIntegrallyClosed A]
section
variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra A K] [Algebra R L] [Algebra A L]
  [IsFractionRing A K] [IsFractionRing R L] [IsScalarTower A K L] [IsScalarTower A R L]

omit [IsDomain A] [IsDomain R] [Module.Finite A R] [IsIntegrallyClosed A] in
theorem eq_of_intermediate_field_poly_lem_2 {p : R} (hp : ∀ x : R, ∃ (D : A) (G : A[X]), D ≠ 0 ∧
    algebraMap A R D * x = aeval p G) (M : IntermediateField K L) (hM : algebraMap R L p ∈ M) :
    M = ⊤ := by
  have k : ∀ x : R, algebraMap R L x ∈ M := fun x => by
    obtain ⟨D, G, aux_sym_1531, e⟩ := hp x
    have d1 : algebraMap A K D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 aux_sym_1531
    have e' := congrArg (algebraMap R L) e
    rw [map_mul, ← aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def, ← eq_inv_smul_iff₀ d1,
      ← aeval_map_algebraMap K] at e'
    rw [e']
    exact M.smul_mem (Algebra.adjoin_le (S := M.toSubalgebra) (Set.singleton_subset_iff.2 hM)
      (aeval_mem_adjoin_singleton _ _))
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  exact div_mem (k a) (k b)

theorem poly_aeval_eq_of_alg_hom_lem_2 [CharZero K] [FiniteDimensional K L] {h : R}
    (c : Algebra.adjoin K {algebraMap R L h} = ⊤) {a b : R} {Q : R[X]} (aux_sym_3389 : b ≠ 0) (hQ : Q.Monic)
    (e : (Q.scaleRoots b).eval a = 0) :
    ∃ G : A[X], aeval h (minpoly A h).derivative * a = aeval h G * b := by
  have inj := IsFractionRing.injective R L
  have aux_sym_8407 : algebraMap R L b ≠ 0 := (map_ne_zero_iff _ inj).2 aux_sym_3389
  have hi : IsIntegral A h := Algebra.IsIntegral.isIntegral h
  have hi' : IsIntegral A (algebraMap R L h) := hi.map (IsScalarTower.toAlgHom A R L)
  have aux_sym_4077 : IsIntegral A (algebraMap R L a / algebraMap R L b) := isIntegral_trans (A := R) _
    ⟨Q, hQ, by
      have := scaleRoots_eval₂_mul (p := Q) (algebraMap R L) (algebraMap R L a / algebraMap R L b) b
      rw [mul_div_cancel₀ _ aux_sym_8407, eval₂_at_apply, e, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ aux_sym_8407)⟩
  have m : algebraMap R L a / algebraMap R L b ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {algebraMap R L h})) := fun y hy =>
    Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (aux_sym_4077.mul
      (adjoin_le_integralClosure hi' hy))))
  rw [traceForm_dualSubmodule_adjoin A K c hi', Submodule.mem_smul_pointwise_iff_exists] at m
  obtain ⟨y, hy, e⟩ := m
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨G, rfl⟩ := hy
  have n := (Algebra.IsSeparable.isSeparable K (algebraMap R L h)).aeval_derivative_ne_zero
    (minpoly.aeval K (algebraMap R L h))
  rw [inv_smul_eq_iff₀ n, minpoly.isIntegrallyClosed_eq_field_fractions K L hi, derivative_map,
    aeval_map_algebraMap, smul_eq_mul, ← mul_div_assoc, eq_div_iff aux_sym_8407] at e
  refine ⟨G, inj ?_⟩
  rw [map_mul, map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
  exact e.symm

end

theorem poly_aeval_ne_zero_lem_23 [FaithfulSMul A R] [CharZero A] (s : R) : ∃ p : R,
    {t : ℕ | ¬ ∀ (a b : R) (Q : R[X]), b ≠ 0 → Q.Monic → (Q.scaleRoots b).eval a = 0 → ∃ G : A[X],
      aeval (s + t * p) (minpoly A (s + t * p)).derivative * a = aeval (s + t * p) G * b}.Finite := by
  let K := FractionRing A
  let L := FractionRing R
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have := FractionRing.isScalarTower_liftAlgebra A L
  have : CharZero K := IsFractionRing.charZero A
  have : FiniteDimensional K L := .of_isLocalization A R (nonZeroDivisors A)
  obtain ⟨p, hp⟩ := AuxNs2092.K.poly_alg_hom_ne_zero_lem_17 (A := A) (R := R)
  refine ⟨p, (ne_of_intermediate_field_lem (algebraMap R L s) _ (eq_of_intermediate_field_poly_lem_2 K L hp)).subset fun t ht c =>
    ht fun a b Q => poly_aeval_eq_of_alg_hom_lem_2 K L ?_⟩
  rwa [map_add, map_mul, map_natCast]

end aux_sym_1701
