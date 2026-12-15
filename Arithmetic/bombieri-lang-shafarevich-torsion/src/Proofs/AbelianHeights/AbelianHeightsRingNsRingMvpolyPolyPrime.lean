import Mathlib
import Proofs.AbelianHeights.LRingAbelianHeights726
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq
import Proofs.CombinatoricsGraph.AbelianHeightsNs202CombinatoricsGraphEq
import Proofs.AbelianHeights.VAbs186
import Proofs.CoreArithmetic.VCoreArithmeticEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.AbelianHeightsRingNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

theorem mvpoly_poly_prime_eq_lem_2 : IsLocalRing (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

theorem mvpoly_poly_prime_eq_lem_14 : IsScalarTower O (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))

theorem mvpoly_poly_eq_lem_630 (q : MvPolynomial (Fin 2) O) :
    abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) q) = mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy q :=
  IsLocalization.lift_eq _ _

theorem mvpoly_poly_eq_lem_1176 : ((abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) : O) : L) = x1 := by
  rw [mvpolyPolyDef_28, mvpoly_poly_eq_lem_630, mvpolyPolyIdealDef_180, MvPolynomial.eval_X]; rfl

theorem mvpoly_poly_eq_lem_2462 : ((abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) : O) : L) = core_arithmetic_le_lem_1694 := by
  rw [mvpolyPolyDef_1426, mvpoly_poly_eq_lem_630, mvpolyPolyIdealDef_180, MvPolynomial.eval_X]; rfl

theorem abelian_heights_eq_lem_740 (u : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (hu : IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy u)) : IsUnit u := by
  have := mvpoly_poly_prime_eq_lem_2 O x1 core_arithmetic_le_lem_1694 hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, mvpoly_poly_eq_lem_630]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem abelian_heights_eq_lem_322 {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem abelian_heights_eq_lem_2058 {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem abelian_heights_eq_lem_2860 {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def abelianHeightsDef_370 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := AbelianHeightsNs446.G.wittSubspaceDef_46 D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 A L D α).1
    simp only [← hΦ, map_add]

theorem abelian_heights_eq_lem_3232 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : abelianHeightsDef_370 D α b = AbelianHeightsNs446.G.wittSubspaceDef_46 D α b := rfl

theorem deriv_eq_lem_558 {R : Type*} [CommRing R] (l u : R) : (artinGaloisDef_1580 l).eval u = u * (u - 1) * (u - l) := by
  simp [artinGaloisDef_1580]

theorem deriv_eq_lem_686 {R : Type*} [CommRing R] (l u : R) :
    (derivative (artinGaloisDef_1580 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [artinGaloisDef_1580, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem deriv_eq_lem_606 {E : Type} [Field E] (l u : E) : (AbelianHeightsNs446.f l).eval u = u * (u - 1) * (u - l) := by
  simp [AbelianHeightsNs446.f]

theorem deriv_eq_lem_64 {E : Type} [Field E] (l u : E) :
    (derivative (AbelianHeightsNs446.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [AbelianHeightsNs446.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end AbelianHeightsNs446.L.AbelianHeightsRingNs

namespace AbelianHeightsNs446.L.AbelianHeightsRingNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_hyp_1542

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

theorem abelian_heights_prop_lem_682 {E : Type} [Field E] [DecidableEq E] (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_mem_hyp_2430 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))
          (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)))
        (hi : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)
          (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (hu2 : IsUnit (2 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h_step_hyp_32366 : IsUnit (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (hul : IsUnit (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1)))
    (h1 : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)))
    (h_step_hyp_30152 : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) = derivCoeffSumDef (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      wittSubspaceDef_1026 (i • Point.some _ _ h1) = α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h_eq_hyp_8490, hi', he⟩ := h_mem_hyp_2430 i hi.1 hi.2
    have matrix_linear_eq_zero_lem_1192 : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [matrix_linear_eq_zero_lem_1192]
    rfl
  have hC : abelianHeightsDef_522 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [abelianHeightsDef_522, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, val_fld_2864⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, h_step_hyp_30152] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at val_fld_2864
      · exact h0
    · rintro ⟨k, ⟨core_arithmetic_exists_lem_758, h_le_hyp_13218⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h_eq_hyp_8490, hi', he⟩ := h_mem_hyp_2430 k core_arithmetic_exists_lem_758 h_le_hyp_13218
      have matrix_linear_eq_zero_lem_1192 : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [matrix_linear_eq_zero_lem_1192]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ abelianHeightsDef_522 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, h_step_hyp_30152]; exact hi.2)
      (by rw [Set.mem_Iio, h_step_hyp_30152]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1) = matrixLinearDef_1608 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, matrixLinearDef_1608, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have core_arithmetic_eq_lem_1284 : α (∑ i ∈ Finset.Ioo 0 N, derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1) = lin_indep_iff_of_mvpoly_poly_lem (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, lin_indep_iff_of_mvpoly_poly_lem, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, derivAbsDef_2, deriv_eq_lem_686, deriv_eq_lem_64]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have polynomial_rings_eq_lem_2624 : α (∑ i ∈ Finset.Ioo 0 N, (2 * (artinGaloisDef_1580 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).eval (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 +
      (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 * derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)) = matrix_linear_iff_of_mvpoly_poly_lem_2 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, matrix_linear_iff_of_mvpoly_poly_lem_2, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, derivAbsDef_2, deriv_eq_lem_686, deriv_eq_lem_64, deriv_eq_lem_558, deriv_eq_lem_606]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((nat_deg_exists_lem (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [nat_deg_exists_lem, Nat.card_zmultiples, h_step_hyp_30152]
  have h_step_hyp_55344 : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [abelian_heights_eq_lem_322 α _ hu3, map_ofNat]
  have h_step_hyp_53080 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [abelian_heights_eq_lem_322 α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have core_arithmetic_prop_lem_2620 : α (Ring.inverse (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) = (N : E)⁻¹ := by
    rw [abelian_heights_eq_lem_322 α _ h_step_hyp_32366, map_natCast]
  have h_step_hyp_34358 : α (Ring.inverse (9 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [abelian_heights_eq_lem_322 α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)).mul (h_step_hyp_32366.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have norm_le_lem_352 : α (Ring.inverse (2 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [abelian_heights_eq_lem_322 α _ (hu2.mul (h_step_hyp_32366.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have artin_galois_eq_lem_4524 : α (Ring.inverse (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) = (2 * α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) - 1))⁻¹ := by
    rw [abelian_heights_eq_lem_322 α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) = AbelianHeightsNs446.a (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))
    rw [artin_galois_eq_lem_4524, AbelianHeightsNs446.a, one_div]
  · show α (((-(1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1) *
        Ring.inverse (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = AbelianHeightsNs446.P (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, h_step_hyp_55344, hsx, core_arithmetic_prop_lem_2620, AbelianHeightsNs446.P, AbelianHeightsNs446.p, hn, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) ^ 2 - 3 * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)) * Ring.inverse (9 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 2)) =
        AbelianHeightsNs446.Q (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, h_step_hyp_34358, map_sub, map_mul, map_sub, map_mul, core_arithmetic_eq_lem_1284, AbelianHeightsNs446.Q, hn, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) * ∑ i ∈ Finset.Ioo 0 N, derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (artinGaloisDef_1580 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).eval (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 +
            (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 * derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1))) *
        Ring.inverse (2 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) ^ 3)) = AbelianHeightsNs446.R (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, h_step_hyp_53080, h_step_hyp_55344, norm_le_lem_352, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624]
    rw [AbelianHeightsNs446.R, hn, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    ring

theorem abelian_heights_prop_lem_316 {E : Type} [Field E] [DecidableEq E] (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_mem_hyp_2430 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))
          (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)))
        (hi : (CoreArithmeticNs2748 (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy))).toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1)
          (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (hu2 : IsUnit (2 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h_step_hyp_32366 : IsUnit (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy))
    (hul : IsUnit (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1)))
    (l' x' y' : E) (hl : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = l') (hxx : α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = x')
    (h_step_hyp_19990 : α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = y') (h' : (CoreArithmeticNs2748 l').toAffine.Nonsingular x' y')
    (h_step_hyp_30152 : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) = derivCoeffSumDef l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx h_step_hyp_19990
  exact abelian_heights_prop_lem_682 O x1 core_arithmetic_le_lem_1694 hx hy α N hN h_mem_hyp_2430 hu3 hu2 h_step_hyp_32366 hul h' h_step_hyp_30152 i

end h_step_hyp_1542

end

end AbelianHeightsNs446.L.AbelianHeightsRingNs

namespace AbelianHeightsNs446.L.AbelianHeightsRingNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem mvpoly_poly_eq_lem_6 {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem mvpoly_poly_mem_lem_76 : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have core_arithmetic_eq_lem_7230 : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => core_arithmetic_eq_lem_7230 g

theorem abelian_heights_eq_lem_1786 {E : Type} [CommRing E] (δ : E → E) (matrix_linear_le_lem_250 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ matrix_linear_le_lem_250
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, matrix_linear_le_lem_250⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

theorem abelian_heights_eq_zero_lem_196 : ∃ d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) d ∧
    d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 0 ∧ d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = 1 := by
  haveI := mvpoly_poly_prime_eq_lem_14 O x1 core_arithmetic_le_lem_1694 hx hy
  obtain ⟨D', hD', -⟩ := AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 O (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)
    (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, mvpolyPolyDef_28, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, mvpolyPolyDef_1426, hD', MvPolynomial.pderiv_X]; simp

theorem abelian_heights_prop_lem_578 (N : ℕ) (d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (h_step_hyp_58820 : IsAbelianHeightsPropPred20 (O := O) d)
    (hdl : d (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 0) (h_step_hyp_60666 : IsUnit (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)))
    (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) (h_step_hyp_55360 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) :
    ∃ complex_analytic_eq_lem_248 : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) complex_analytic_eq_lem_248 ∧
      complex_analytic_eq_lem_248 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 1 ∧ complex_analytic_eq_lem_248 (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 := by
  obtain ⟨e, h_mem_hyp_2528, hex, h_step_hyp_43492⟩ := abelian_heights_eq_zero_lem_196 O x1 core_arithmetic_le_lem_1694 hx hy
  have h_step_hyp_55148 : e (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have h_le_hyp_4608 : e (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) =
      -(2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy * Ring.inverse (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) := by
    rw [abelianHeightsDef_64, map_sub, hex, Derivation.leibniz, abelian_heights_eq_lem_2860 e _ hw, h_step_hyp_55148, Derivation.leibniz_pow, h_step_hyp_43492]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
    rw [h_le_hyp_4608]; exact (h_step_hyp_55360.mul (abelian_heights_eq_lem_2058 _ hw)).neg
  have h_step_hyp_24858 : (Ring.inverse (e (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) • e) (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) • e -
    ((Ring.inverse (e (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) • e) (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) * Ring.inverse (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, h_mem_hyp_2528 c, h_step_hyp_58820 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ h_step_hyp_60666, mul_one, sub_self]

end Main

theorem abelian_heights_eq_lem_938 (h_step_hyp_40614 : ValStruct48) (h_step_hyp_54536 : AbelianHeightsStruct212) : AbelianHeightsStruct := by
  classical
  intro L _ _ _ convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O h5 h_step_hyp_30152 hU hx hy
  obtain ⟨hx', hy', -, -, h_step_hyp_55360, -, hw, h_ne_zero_hyp_608, h_mem_hyp_2430⟩ := h_step_hyp_40614 L convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O h5 h_step_hyp_30152 hU
  obtain ⟨d, h_step_hyp_58820, -, -, hdl, -, infPlaceFinPlaceDiscrDef, -, h_step_hyp_46414⟩ := h_step_hyp_54536 L convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O h5 h_step_hyp_30152 hU hx hy
  have hdu : IsUnit (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)) := abelian_heights_eq_lem_740 O x1 core_arithmetic_le_lem_1694 hx hy _ h_step_hyp_46414
  refine ⟨abelian_heights_prop_lem_578 O x1 core_arithmetic_le_lem_1694 hx hy N d h_step_hyp_58820 hdl hdu hw h_step_hyp_55360, ?_⟩
  intro complex_analytic_eq_lem_248 prop_fld_2140 h_discr_eq_hyp_4 h_eq_hyp_6942 Φ
  have log_height_abs_le_lem : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have h_step_hyp_30976 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := fun k hk => by
    have := hk.map (algebraMap O (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)); rwa [map_natCast] at this
  have h_step_hyp_60486 : IsUnit ((2 * N : ℕ) : O) := log_height_abs_le_lem _ (by push_cast; exact hU.1)
  have h_step_hyp_59782 : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at h_step_hyp_60486; exact isUnit_of_mul_isUnit_left h_step_hyp_60486
  have h_step_hyp_12972 : IsUnit (2 * (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
    have := h_step_hyp_30976 _ h_step_hyp_60486; push_cast at this; exact this
  have hu2 : IsUnit (2 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := isUnit_of_mul_isUnit_left h_step_hyp_12972
  have h_step_hyp_32366 : IsUnit (N : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := isUnit_of_mul_isUnit_right h_step_hyp_12972
  have hu3 : IsUnit (3 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) := by
    have := h_step_hyp_30976 3 (log_height_abs_le_lem 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) := by
    apply abelian_heights_eq_lem_740
    have ha : IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [h_ne_zero_hyp_608]; exact hU.2.2.1)
    have polynomial_rings_lt_lem_106 : IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [h_ne_zero_hyp_608, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) = ((2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (h_step_hyp_59782.mul ha).mul polynomial_rings_lt_lem_106
  let α0 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* L := (algebraMap O L).comp (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy)
  let S : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* PowerSeries L := abelianHeightsDef_370 complex_analytic_eq_lem_248 α0
  let α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have h_step_hyp_16626 : Φ (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)) = 0
    rw [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)) = 0
      rw [infPlaceFinPlaceDiscrDef, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, h_eq_hyp_6942, Function.iterate_fixed (map_zero complex_analytic_eq_lem_248), map_zero, smul_zero]
  have h_step_hyp_20656 : Φ (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = PowerSeries.C convexMeasureDef_642 + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) = _
    rw [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) = convexMeasureDef_642 from h_ne_zero_hyp_608]
      simp
    · rw [Function.iterate_one, h_discr_eq_hyp_4, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h_discr_eq_hyp_4, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero complex_analytic_eq_lem_248), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have h_eq_hyp_2994 := h_mem_hyp_2430 (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := h_eq_hyp_2994 1 (by omega) (by omega)
  have h_step_hyp_40678 : α (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy N)) = 0
    rw [hS, h_step_hyp_16626, map_zero]
  have h_step_hyp_16150 : α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (N - 1)).1 = α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) := by
    have := h_step_hyp_40678; rw [abelianHeightsDef_168, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨h_step_hyp_62540, hia, h_dvd_hyp_70⟩ := h_eq_hyp_2994 (N - 1) (by omega) (by omega)
  have h_eq_hyp_9464 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := h_dvd_hyp_70.symm
  obtain ⟨h1b, hib, h_step_hyp_48370⟩ := h_eq_hyp_2994 (N - 2) (by omega) (by omega)
  have h_eq_hyp_6228 : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := h_step_hyp_48370.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have h_eq_zero_hyp_4 : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 h_step_hyp_16150 with h_step_hyp_48096 | h_step_hyp_48096
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [h_eq_hyp_9464]; simp only [Point.some.injEq]; exact ⟨h_step_hyp_16150, h_step_hyp_48096⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, h_eq_hyp_6228] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [h_eq_hyp_9464, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨h_step_hyp_16150, h_step_hyp_48096⟩
      rw [hsplit, e1, neg_add_cancel]
  have h_step_hyp_39716 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨h_eq_zero_hyp_4, fun m hm hm0 => ?_⟩
    obtain ⟨h_eq_hyp_3992, hi, he⟩ := h_eq_hyp_2994 m hm0 hm
    have matrix_linear_eq_zero_lem_1192 : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [matrix_linear_eq_zero_lem_1192]; exact Point.some_ne_zero _
  have h_step_hyp_48756 : ∀ i, α (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) =
      derivCoeffSumDef (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    abelian_heights_prop_lem_682 O x1 core_arithmetic_le_lem_1694 hx hy α N (by omega) h_eq_hyp_2994 hu3 hu2 h_step_hyp_32366 hul hT h_step_hyp_39716
  have h_step_hyp_42550 : ∀ i, α0 (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) = derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    abelian_heights_prop_lem_316 O x1 core_arithmetic_le_lem_1694 hx hy α0 N (by omega) (h_mem_hyp_2430 L α0) hu3 hu2 h_step_hyp_32366 hul convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h_ne_zero_hyp_608
      (mvpoly_poly_eq_lem_1176 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpoly_poly_eq_lem_2462 O x1 core_arithmetic_le_lem_1694 hx hy) h h_step_hyp_30152
  obtain ⟨CoreArithmeticNs646, hD0⟩ := abelian_heights_eq_lem_1786 (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ CoreArithmeticNs646
  have prop_fld_1140 : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have h_eq_hyp_6124 := prop_fld_1140
  have h_step_hyp_34138 : ∀ b, α (complex_analytic_eq_lem_248 b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 (complex_analytic_eq_lem_248 b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 b))
    rw [h_eq_hyp_6124, (AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 _ L complex_analytic_eq_lem_248 α0).2 b]
  have h_step_hyp_15086 : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C convexMeasureDef_642 + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) = _
    rw [hS, h_step_hyp_20656]
  have coeff_ne_zero_of_val_lem : ∀ c : L, α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [h_step_hyp_15086] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have h_step_hyp_42454 : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  have h_step_hyp_19118 : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) ≠ 1 := by simpa using coeff_ne_zero_of_val_lem 1
  have h_step_hyp_62400 : δ (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) = 1 := by
    rw [h_step_hyp_15086, h_eq_hyp_6124, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_step_hyp_39716]; omega)
  have hV3 := AbelianHeightsNs446.V.core_arithmetic_eq_lem_18842 (LaurentSeries L) (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) h_step_hyp_42454 h_step_hyp_19118
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ h_step_hyp_62400
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i)) = _
    rw [(AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 _ L complex_analytic_eq_lem_248 α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (complex_analytic_eq_lem_248 (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i)) = α (MvPolynomial.aeval (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N k)) =
        derivCoeffSumDef (α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext h_step_hyp_48756
    rw [h_step_hyp_34138, h_step_hyp_48756, hV3 i, mvpoly_poly_eq_lem_6, hf2]
  refine ⟨h_step_hyp_16626, h_step_hyp_20656, hT, h_step_hyp_39716, fun i => h_step_hyp_48756 i, fun i => ?_⟩
  have key := AbelianHeightsNs446.G.deriv_eq_lem_650 (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ mvpoly_poly_mem_lem_76 Ψ hgen (MvPolynomial.X i)
  have h_step_hyp_36062 : Ψ (MvPolynomial.X i) = Φ (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← h_step_hyp_36062, key]
  unfold AbelianHeightsNs446.G.wittSubspaceDef_46
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (AbelianHeightsNs446.G.wittSubspaceDef_46 complex_analytic_eq_lem_248 α0 _) = _
  rw [AbelianHeightsNs446.G.wittSubspaceDef_46, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, mvpoly_poly_eq_lem_6]
  have hf : (fun k => α0 (abelianHeightsDef_374 O x1 core_arithmetic_le_lem_1694 hx hy N k)) = derivCoeffSumDef convexMeasureDef_642 (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext h_step_hyp_42550
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end AbelianHeightsNs446.L.AbelianHeightsRingNs

namespace AbelianHeightsNs446.L

theorem abelian_heights_eq_lem_1884 : AbelianHeightsStruct := AbelianHeightsRingNs.abelian_heights_eq_lem_938 core_arithmetic_eq_lem_15576 core_arithmetic_eq_lem_1076

end AbelianHeightsNs446.L
