module
public import Proofs.ArtinGalois.ArtinGaloisNs1256MvpolyPoly1432

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs158

theorem mvpoly_poly_eq_lem_442 {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, a.den_nz, monomial s a.num, ?_⟩
    have h : algebraMap ℤ ℚ a.num = (a.den : ℚ) * a := by
      rw [eq_intCast, mul_comm]; exact (Rat.mul_den_eq_num a).symm
    rw [map_monomial, h, ← C_mul_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, h₁, h₂, map_natCast, map_natCast, Nat.cast_mul]
    ring

theorem mvpoly_poly_eq_lem_108 {σ : Type} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : Polynomial (MvPolynomial σ ℤ), q.map (map (algebraMap ℤ ℚ)) = (N : _) * p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨N, hN, q, hq⟩ := mvpoly_poly_eq_lem_442 a
    refine ⟨N, hN, Polynomial.monomial n q, ?_⟩
    rw [Polynomial.map_monomial, hq, ← Polynomial.C_mul_monomial, ← map_natCast Polynomial.C]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : Polynomial (MvPolynomial σ ℤ)) * q₁ + (N₁ : _) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h₁, h₂, Polynomial.map_natCast,
      Polynomial.map_natCast, Nat.cast_mul]
    ring

end MatrixLinearNs158

open MatrixLinearNs158

variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)

attribute [local instance] mvpolyPolyDef_1236 mvpolyPolyDef_1294

def mvpolyPolyDef_350 : Polynomial (MvPolynomial (Fin M.dim) ℚ) := M.minimal.map (map (algebraMap ℤ ℚ))

theorem nat_deg_eq_lem_24 : M.mvpolyPolyDef_350.Monic := M.val_fld_4892.map _

theorem mvpoly_poly_nat_deg_eq_lem_28 : M.mvpolyPolyDef_350.natDegree = M.minimal.natDegree :=
  M.val_fld_4892.natDegree_map _

theorem poly_eq_of_mvpoly_lem_24 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (x : gen w) :
    ((Polynomial.aeval x (q.map (map (algebraMap ℤ ℚ))) : gen w) : E.K) =
      q.eval₂ (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom (x : E.K) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h := Polynomial.hom_eval₂ q ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    (map (algebraMap ℤ ℚ))) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom := RingHom.ext fun p => by
    show ((algebraMap _ (gen w) (map (algebraMap ℤ ℚ) p) : gen w) : E.K) = _
    rw [mvpoly_poly_eq_lem_24, aeval_map_algebraMap]
    rfl
  rw [hc] at h
  exact h

theorem poly_iff_of_mvpoly_lem_4 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    Polynomial.aeval M.artinGaloisDef_582 (q.map (map (algebraMap ℤ ℚ))) = 0 ↔ M.minimal ∣ q := by
  rw [← M.mvpoly_poly_fld_12, artin_galois_prop_of_mvpoly_poly_lem_392]
  change _ ↔ Polynomial.eval₂ _ M.artinGaloisDef_148 q = 0
  rw [← artin_galois_eq_lem_8714, ← poly_eq_of_mvpoly_lem_24]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.val_injective h⟩

theorem mvpoly_poly_eq_zero_lem_38 : Polynomial.aeval M.artinGaloisDef_582 M.mvpolyPolyDef_350 = 0 := (M.poly_iff_of_mvpoly_lem_4 _).mpr dvd_rfl

theorem mvpoly_poly_eq_lem_494 : IsIntegral (MvPolynomial (Fin M.dim) ℚ) M.artinGaloisDef_582 :=
  ⟨M.mvpolyPolyDef_350, M.nat_deg_eq_lem_24, M.mvpoly_poly_eq_zero_lem_38⟩

theorem mvpoly_poly_eq_lem_1910 : minpoly (MvPolynomial (Fin M.dim) ℚ) M.artinGaloisDef_582 = M.mvpolyPolyDef_350 := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic M.mvpoly_poly_eq_lem_494) M.nat_deg_eq_lem_24
    (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd M.mvpoly_poly_eq_lem_494 M.mvpoly_poly_eq_zero_lem_38) ?_)
  obtain ⟨N, hN, q, hq⟩ := mvpoly_poly_eq_lem_108 (minpoly (MvPolynomial (Fin M.dim) ℚ) M.artinGaloisDef_582)
  have polynomial_rings_eq_lem_1442 : Polynomial.aeval M.artinGaloisDef_582 (q.map (map (algebraMap ℤ ℚ))) = 0 := by
    rw [hq, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨r, hr⟩ := (M.poly_iff_of_mvpoly_lem_4 q).mp polynomial_rings_eq_lem_1442
  have hunit : IsUnit ((N : Polynomial (MvPolynomial (Fin M.dim) ℚ))) := by
    have h := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN : (N : ℚ) ≠ 0)).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M.dim) ℚ)).map
      (Polynomial.C : MvPolynomial (Fin M.dim) ℚ →+* Polynomial (MvPolynomial (Fin M.dim) ℚ))
    simpa only [map_natCast] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹ * r.map (map (algebraMap ℤ ℚ)), ?_⟩
  rw [← mul_assoc, mul_comm M.mvpolyPolyDef_350, mul_assoc, mvpolyPolyDef_350, ← Polynomial.map_mul, ← hr, hq, ← mul_assoc,
    ← hu, Units.inv_mul, one_mul]

theorem matrix_linear_prop_of_mvpoly_poly_lem_290 (p : MvPolynomial (Fin M.dim) ℤ) :
    aeval w (aeval (R := ℤ) M.base p) = aeval (R := ℤ) M.artinGaloisDef_538 p := by
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_84 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    aeval w (q.eval₂ (aeval (R := ℤ) M.base).toRingHom u) =
      q.eval₂ (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom (aeval w u) := by
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom := RingHom.ext M.matrix_linear_prop_of_mvpoly_poly_lem_290
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact h2

theorem mvpoly_poly_eq_lem_2258 (l : ι) :
    algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) * mvpolyPolyDef_1432 w l =
      Polynomial.aeval M.artinGaloisDef_582 ((M.num l).map (map (algebraMap ℤ ℚ))) := by
  apply Subtype.val_injective
  have h := M.den_mul l
  rw [primePrimeDef, RingHom.mem_ker, map_sub, map_mul, aeval_X] at h
  change aeval w (aeval (R := ℤ) M.base M.den) * w l -
    aeval w ((M.num l).eval₂ (aeval (R := ℤ) M.base).toRingHom M.prim) = 0 at h
  rw [matrix_linear_prop_of_mvpoly_poly_lem_290, matrix_linear_prop_of_mvpoly_poly_lem_84, sub_eq_zero] at h
  rw [IntermediateField.coe_mul, mvpoly_poly_eq_lem_24, aeval_map_algebraMap, poly_eq_of_mvpoly_lem_24, artin_galois_eq_lem_8714]
  exact h

theorem mvpoly_poly_eq_lem_360 : Algebra.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.artinGaloisDef_582} = ⊤ := by
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.artinGaloisDef_582 := M.mvpoly_poly_eq_lem_494.tower_top
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.artinGaloisDef_582}
  let T : IntermediateField ℚ (gen w) := S.toSubfield.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : Polynomial (MvPolynomial (Fin M.dim) ℚ), Polynomial.aeval M.artinGaloisDef_582 p ∈ T := fun p => by
    show _ ∈ S
    rw [← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin M.dim) ℚ))]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hw : ∀ l, mvpolyPolyDef_1432 w l ∈ T := fun l => by
    have hd : algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.mvpoly_poly_inj_eq_lem.eq_iff,
        ← map_zero (map (algebraMap ℤ ℚ) : MvPolynomial (Fin M.dim) ℤ →+* _),
        (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).eq_iff]
      exact M.den_ne_zero
    have hm : mvpolyPolyDef_1432 w l = Polynomial.aeval M.artinGaloisDef_582 ((M.num l).map (map (algebraMap ℤ ℚ))) /
        algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) := by
      rw [eq_div_iff hd, mul_comm, M.mvpoly_poly_eq_lem_2258]
    rw [hm]
    refine div_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 _) ?_
    show _ ∈ S
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (gen w)]
    exact IntermediateField.algebraMap_mem _ _
  have hle : gen w ≤ T.map (gen w).val :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact ⟨mvpolyPolyDef_1432 w l, hw l, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  show x ∈ S
  exact this ▸ hy

def mvpolyPolyDef_8 : PowerBasis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  PowerBasis.ofAdjoinEqTop M.mvpoly_poly_eq_lem_494.tower_top M.mvpoly_poly_eq_lem_360

theorem mvpoly_poly_eq_lem_2 : M.mvpolyPolyDef_8.gen = M.artinGaloisDef_582 := PowerBasis.ofAdjoinEqTop_gen _ _

instance matrix_linear_eq_lem_48 : FiniteDimensional (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  M.mvpolyPolyDef_8.finite

theorem mvpoly_poly_nat_deg_eq_lem : M.mvpolyPolyDef_8.dim = M.minimal.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, mvpoly_poly_eq_lem_2,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ M.mvpoly_poly_eq_lem_494, mvpoly_poly_eq_lem_1910,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), mvpoly_poly_nat_deg_eq_lem_28]

def order : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w) := Algebra.adjoin _ {M.artinGaloisDef_582}

theorem mvpoly_poly_submodule_eq_lem_8 : Subalgebra.toSubmodule M.order =
    Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range M.mvpolyPolyDef_8.basis) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, order, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    have hpos : 0 < M.mvpolyPolyDef_350.natDegree := by
      rw [← M.mvpoly_poly_eq_lem_1910]; exact minpoly.natDegree_pos M.mvpoly_poly_eq_lem_494
    have hne1 : M.mvpolyPolyDef_350 ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
    have hlt := Polynomial.natDegree_modByMonic_lt p M.nat_deg_eq_lem_24 hne1
    rw [mvpoly_poly_nat_deg_eq_lem_28, ← mvpoly_poly_nat_deg_eq_lem] at hlt
    show Polynomial.aeval M.artinGaloisDef_582 p ∈ _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root M.mvpoly_poly_eq_zero_lem_38, Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
    rw [PowerBasis.coe_basis, mvpoly_poly_eq_lem_2]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.coe_basis, mvpoly_poly_eq_lem_2]
    exact Subalgebra.pow_mem M.order (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)

theorem mvpoly_poly_lin_indep_eq_lem_4 : LinearIndependent (MvPolynomial (Fin M.dim) ℚ) M.mvpolyPolyDef_8.basis :=
  M.mvpolyPolyDef_8.basis.linearIndependent.restrict_scalars (fun a b h => IsFractionRing.injective
    (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (by simpa only [Algebra.algebraMap_eq_smul_one] using h))

end ArtinGaloisNs80

namespace MatrixLinearNs158

theorem matrix_linear_exists_of_prime_lem_8 {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (c : F)
    (h : ∀ π : A, Prime π → ∃ a : A, ¬π ∣ a ∧ ∃ r, algebraMap A F r = algebraMap A F a * c) :
    ∃ r, algebraMap A F r = c := by
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction A c
  by_cases core_arithmetic_eq_lem_15176 : IsUnit (v : A)
  · obtain ⟨t, ht⟩ := core_arithmetic_eq_lem_15176
    refine ⟨u * ↑t⁻¹, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [← map_mul, mul_assoc, ← ht, Units.inv_mul, mul_one]
  · exfalso
    obtain ⟨π, hπ, prop_fld_54⟩ := WfDvdMonoid.exists_irreducible_factor core_arithmetic_eq_lem_15176 (nonZeroDivisors.coe_ne_zero v)
    have hπ' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    obtain ⟨a, ha, r, hr⟩ := h π hπ'
    have hrv : r * v = a * u := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hdvd : π ∣ a * u := hrv ▸ dvd_mul_of_dvd_right prop_fld_54 r
    rcases hπ'.dvd_or_dvd hdvd with h1 | h1
    · exact ha h1
    · exact hπ'.not_isUnit (huv h1 prop_fld_54)

end MatrixLinearNs158

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)
attribute [local instance] mvpolyPolyDef_1236 mvpolyPolyDef_1294

theorem mvpoly_poly_submodule_exists_lem_32 : DivisorialModels (Subalgebra.toSubmodule M.order) := by
  intro x hx
  have hc : ∀ i, ∃ r, algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ)) r =
      M.mvpolyPolyDef_8.basis.repr x i := fun i => by
    refine matrix_linear_exists_of_prime_lem_8 _ fun π hπ => ?_
    obtain ⟨a, ha, hax⟩ := hx π hπ
    refine ⟨a, ha, ?_⟩
    rw [mvpoly_poly_submodule_eq_lem_8, Submodule.mem_span_range_iff_exists_fun] at hax
    obtain ⟨c, hc⟩ := hax
    refine ⟨c i, ?_⟩
    have h1 := congrArg (fun y => M.mvpolyPolyDef_8.basis.repr y i) hc
    simp only [← algebraMap_smul (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (c _), ← algebraMap_smul
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) a, map_smul, Module.Basis.repr_sum_self] at h1
    simpa [Algebra.smul_def] using h1
  choose r hr using hc
  rw [← M.mvpolyPolyDef_8.basis.sum_repr x, mvpoly_poly_submodule_eq_lem_8]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hr i, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ArtinGaloisNs80
end Arithmetic2.ArtinGaloisNs1256
