import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation2
import Proofs.Derivation.DerivationKaehlerLinearMapEq
import Proofs.Derivation.DerivationPolyPowerSeriesEq
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.General.AuxLemmas176
import Proofs.General.AuxLemmas66

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.WeierstrassValuationNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

theorem local_ring_lem_8 : IsLocalRing (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

theorem mvpoly_lem_235 : IsScalarTower O (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) :=
  inferInstanceAs (IsScalarTower O (MvPolynomial (Fin 2) O) (Localization.AtPrime (aux_sym_5665 O x1 aux_sym_2778 hx hy)))

theorem alg_hom_eq_of_mvpoly_lem_5 (q : MvPolynomial (Fin 2) O) :
    aux_sym_9029 O x1 aux_sym_2778 hx hy (algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy) q) = aux_sym_8985 O x1 aux_sym_2778 hx hy q :=
  IsLocalization.lift_eq _ _

theorem aux_eq_lem_7186 : ((aux_sym_9029 O x1 aux_sym_2778 hx hy (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) : O) : L) = x1 := by
  rw [mvpolyAlgHomDef, alg_hom_eq_of_mvpoly_lem_5, aux_sym_8985, MvPolynomial.eval_X]; rfl

theorem aux_eq_lem_15520 : ((aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_10926 O x1 aux_sym_2778 hx hy) : O) : L) = aux_sym_2778 := by
  rw [aux_sym_10926, alg_hom_eq_of_mvpoly_lem_5, aux_sym_8985, MvPolynomial.eval_X]; rfl

theorem aux_lem_7546 (u : aux_sym_7019 O x1 aux_sym_2778 hx hy) (hu : IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy u)) : IsUnit u := by
  have := local_ring_lem_8 O x1 aux_sym_2778 hx hy
  by_contra hn
  have hm : u ∈ IsLocalRing.maximalIdeal (aux_sym_7019 O x1 aux_sym_2778 hx hy) := hn
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (aux_sym_5665 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy)] at hm
  have hle : Ideal.map (algebraMap (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy)) (aux_sym_5665 O x1 aux_sym_2778 hx hy) ≤
      RingHom.ker ((IsLocalRing.residue O).comp (aux_sym_9029 O x1 aux_sym_2778 hx hy)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, alg_hom_eq_of_mvpoly_lem_5]
    exact hq
  have h0 := hle hm
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff] at h0
  exact h0 hu

end Ring

theorem eq_of_ring_hom_lem_55 {A E : Type} [CommRing A] [Field E] (α : A →+* E) (u : A) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem aux_lem_21128 {A : Type} [CommRing A] (u : A) (hu : IsUnit u) : IsUnit (Ring.inverse u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact Units.isUnit _

theorem eq_of_derivation_lem_716 {A : Type} [CommRing A] (d : Derivation ℤ A A) (u : A) (hu : IsUnit u) :
    d (Ring.inverse u) = -(Ring.inverse u) ^ 2 * d u := by
  have h := congrArg d (Ring.mul_inverse_cancel u hu)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hi := Ring.inverse_mul_cancel u hu
  linear_combination (Ring.inverse u) * h - d (Ring.inverse u) * hi

def derivationPowerSeriesRingHomDef_2 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L) :
    A →+* PowerSeries L where
  toFun := aux_sym_8266.G.derivationPowerSeriesRingHomDef D α
  map_one' := by
    obtain ⟨Φ, hΦ⟩ := (aux_sym_8266.G.aux_lem_24701 A L D α).1
    rw [← hΦ, map_one]
  map_mul' a b := by
    obtain ⟨Φ, hΦ⟩ := (aux_sym_8266.G.aux_lem_24701 A L D α).1
    simp only [← hΦ, map_mul]
  map_zero' := by
    obtain ⟨Φ, hΦ⟩ := (aux_sym_8266.G.aux_lem_24701 A L D α).1
    rw [← hΦ, map_zero]
  map_add' a b := by
    obtain ⟨Φ, hΦ⟩ := (aux_sym_8266.G.aux_lem_24701 A L D α).1
    simp only [← hΦ, map_add]

theorem eq_of_derivation_ring_hom_lem_34 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A)
    (α : A →+* L) (b : A) : derivationPowerSeriesRingHomDef_2 D α b = aux_sym_8266.G.derivationPowerSeriesRingHomDef D α b := rfl

theorem eval_eq_lem_82 {R : Type*} [CommRing R] (l u : R) : (aux_sym_10732 l).eval u = u * (u - 1) * (u - l) := by
  simp [aux_sym_10732]

theorem eval_eq_lem_104 {R : Type*} [CommRing R] (l u : R) :
    (derivative (aux_sym_10732 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [aux_sym_10732, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

theorem eval_eq_lem_91 {E : Type} [Field E] (l u : E) : (aux_sym_8266.f l).eval u = u * (u - 1) * (u - l) := by
  simp [aux_sym_8266.f]

theorem eval_eq_lem_11 {E : Type} [Field E] (l u : E) :
    (derivative (aux_sym_8266.f l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [aux_sym_8266.f, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C, eval_add,
    eval_mul, eval_sub, eval_X, eval_one, eval_C, sub_zero]
  ring

end

end aux_sym_8266.L.WeierstrassValuationNs3

namespace aux_sym_8266.L.WeierstrassValuationNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_1310

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

theorem eq_of_ring_hom_lem_423 {E : Type} [Field E] [DecidableEq E] (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_step_31441 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))
          (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)))
        (hi : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)
          (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : aux_sym_7019 O x1 aux_sym_2778 hx hy)) (hu2 : IsUnit (2 : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (h_step_28530 : IsUnit (N : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (hul : IsUnit (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1)))
    (h1 : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy)) (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)))
    (h_step_26621 : addOrderOf (Point.some _ _ h1) = N) (i : Fin 5) :
    α (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) = aux_sym_2737 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) i := by
  have hpos : 0 < N := by omega
  have hxi : ∀ i ∈ Finset.Ioo 0 N,
      aux_sym_10735 (i • Point.some _ _ h1) = α (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    obtain ⟨h_step_48525, hi', he⟩ := h_step_31441 i hi.1 hi.2
    have aux_sym_7719 : i • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
    rw [aux_sym_7719]
    rfl
  have hC : auxDef_8330 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) =
      ((Finset.Ioo 0 N).image (fun i => i • Point.some _ _ h1) : Set _) := by
    ext T
    simp only [auxDef_8330, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Finset.coe_image,
      Set.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨hT, aux_sym_4786⟩
      have hfin : IsOfFinAddOrder (Point.some _ _ h1) := by rw [← addOrderOf_pos_iff]; omega
      rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, h_step_26621] at hT
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨k, ⟨?_, Finset.mem_range.1 hk⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at aux_sym_4786
      · exact h0
    · rintro ⟨k, ⟨aux_sym_6142, h_step_47642⟩, rfl⟩
      refine ⟨AddSubgroup.nsmul_mem_zmultiples _ k, ?_⟩
      obtain ⟨h_step_48525, hi', he⟩ := h_step_31441 k aux_sym_6142 h_step_47642
      have aux_sym_7719 : k • Point.some _ _ h1 = Point.some _ _ hi' := he.symm
      rw [aux_sym_7719]
      exact Point.some_ne_zero _
  have hsum : ∀ φ : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Point → E,
      ∑ᶠ T ∈ auxDef_8330 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)), φ T =
        ∑ i ∈ Finset.Ioo 0 N, φ (i • Point.some _ _ h1) := by
    intro φ
    rw [hC, finsum_mem_coe_finset, Finset.sum_image]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj
    exact nsmul_injOn_Iio_addOrderOf (x := Point.some _ _ h1) (by rw [Set.mem_Iio, h_step_26621]; exact hi.2)
      (by rw [Set.mem_Iio, h_step_26621]; exact hj.2) hij
  have hsx : α (∑ i ∈ Finset.Ioo 0 N, (auxDef_4087 O x1 aux_sym_2778 hx hy i).1) = aux_sym_10903 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, aux_sym_10903, hsum]
    exact Finset.sum_congr rfl fun i hi => (hxi i hi).symm
  have aux_sym_799 : α (∑ i ∈ Finset.Ioo 0 N, evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1) = aux_decl_162 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, aux_decl_162, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, evalDef_4, eval_eq_lem_104, eval_eq_lem_11]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have aux_sym_4050 : α (∑ i ∈ Finset.Ioo 0 N, (2 * (aux_sym_10732 (aux_sym_966 O x1 aux_sym_2778 hx hy)).eval (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 +
      (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 * evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)) = aux_decl_177 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) := by
    rw [map_sum, aux_decl_177, hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hxi i hi, evalDef_4, eval_eq_lem_104, eval_eq_lem_11, eval_eq_lem_82, eval_eq_lem_91]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hn : ((aux_sym_61 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1)) : ℕ) : E) = (N : E) := by
    rw [aux_sym_61, Nat.card_zmultiples, h_step_26621]
  have h_step_49003 : α (Ring.inverse 3) = (3 : E)⁻¹ := by rw [eq_of_ring_hom_lem_55 α _ hu3, map_ofNat]
  have h_step_46991 : α (Ring.inverse 27) = (27 : E)⁻¹ := by
    rw [eq_of_ring_hom_lem_55 α _ (by convert hu3.pow 3 using 1; norm_num), map_ofNat]
  have aux_sym_7472 : α (Ring.inverse (N : aux_sym_7019 O x1 aux_sym_2778 hx hy)) = (N : E)⁻¹ := by
    rw [eq_of_ring_hom_lem_55 α _ h_step_28530, map_natCast]
  have h_step_30276 : α (Ring.inverse (9 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 2)) = (9 * (N : E) ^ 2)⁻¹ := by
    rw [eq_of_ring_hom_lem_55 α _ ((by convert hu3.pow 2 using 1; norm_num : IsUnit (9 : aux_sym_7019 O x1 aux_sym_2778 hx hy)).mul (h_step_28530.pow 2))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have aux_sym_3241 : α (Ring.inverse (2 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 3)) = (2 * (N : E) ^ 3)⁻¹ := by
    rw [eq_of_ring_hom_lem_55 α _ (hu2.mul (h_step_28530.pow 3))]
    simp only [map_mul, map_pow, map_ofNat, map_natCast]
  have aux_sym_5033 : α (Ring.inverse (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1))) = (2 * α (aux_sym_966 O x1 aux_sym_2778 hx hy) * (α (aux_sym_966 O x1 aux_sym_2778 hx hy) - 1))⁻¹ := by
    rw [eq_of_ring_hom_lem_55 α _ hul]
    simp only [map_mul, map_sub, map_ofNat, map_one]
  fin_cases i
  · rfl
  · show α (Ring.inverse (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1))) = aux_sym_8266.a (α (aux_sym_966 O x1 aux_sym_2778 hx hy))
    rw [aux_sym_5033, aux_sym_8266.a, one_div]
  · show α (((-(1 + aux_sym_966 O x1 aux_sym_2778 hx hy)) * Ring.inverse 3 - ∑ i ∈ Finset.Ioo 0 N, (auxDef_4087 O x1 aux_sym_2778 hx hy i).1) *
        Ring.inverse (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) + aux_sym_966 O x1 aux_sym_2778 hx hy) = aux_sym_8266.P (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_add, map_mul, map_sub, map_mul, h_step_49003, hsx, aux_sym_7472, aux_sym_8266.P, aux_sym_8266.p, hn, aux_sym_8266.aux_decl_67]
    simp only [map_neg, map_add, map_one]
    ring
  · show α (((-(1 + aux_sym_966 O x1 aux_sym_2778 hx hy)) ^ 2 - 3 * (aux_sym_966 O x1 aux_sym_2778 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)) * Ring.inverse (9 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 2)) =
        aux_sym_8266.Q (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    rw [map_mul, h_step_30276, map_sub, map_mul, map_sub, map_mul, aux_sym_799, aux_sym_8266.Q, hn, aux_sym_8266.aux_decl_67]
    simp only [map_neg, map_add, map_one, map_pow, map_ofNat]
    ring
  · show α ((2 * (-(1 + aux_sym_966 O x1 aux_sym_2778 hx hy)) ^ 3 * Ring.inverse 27 - (-(1 + aux_sym_966 O x1 aux_sym_2778 hx hy)) * (aux_sym_966 O x1 aux_sym_2778 hx hy - 5 * ∑ i ∈ Finset.Ioo 0 N,
        evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1) * Ring.inverse 3 +
        (-4 * (-(1 + aux_sym_966 O x1 aux_sym_2778 hx hy)) * ∑ i ∈ Finset.Ioo 0 N, evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 -
          7 * ∑ i ∈ Finset.Ioo 0 N, (2 * (aux_sym_10732 (aux_sym_966 O x1 aux_sym_2778 hx hy)).eval (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 +
            (auxDef_4087 O x1 aux_sym_2778 hx hy i).1 * evalDef_4 O x1 aux_sym_2778 hx hy (auxDef_4087 O x1 aux_sym_2778 hx hy i).1))) *
        Ring.inverse (2 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) ^ 3)) = aux_sym_8266.R (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ h1))
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, map_one, h_step_46991, h_step_49003, aux_sym_3241, aux_sym_799, aux_sym_4050]
    rw [aux_sym_8266.R, hn, aux_sym_8266.aux_decl_67]
    ring

theorem eq_of_ring_hom_lem_198 {E : Type} [Field E] [DecidableEq E] (α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* E) (N : ℕ) (hN : 2 ≤ N)
    (h_step_31441 : ∀ i : ℕ, 0 < i → i < N →
      ∃ (h1 : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy))
          (α (aux_sym_10926 O x1 aux_sym_2778 hx hy)))
        (hi : (aux_sym_7379 (α (aux_sym_966 O x1 aux_sym_2778 hx hy))).toAffine.Nonsingular (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).1)
          (α (auxDef_4087 O x1 aux_sym_2778 hx hy i).2)),
        Point.some _ _ hi = i • Point.some _ _ h1)
    (hu3 : IsUnit (3 : aux_sym_7019 O x1 aux_sym_2778 hx hy)) (hu2 : IsUnit (2 : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (h_step_28530 : IsUnit (N : aux_sym_7019 O x1 aux_sym_2778 hx hy))
    (hul : IsUnit (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1)))
    (l' x' y' : E) (hl : α (aux_sym_966 O x1 aux_sym_2778 hx hy) = l') (hxx : α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = x')
    (h_step_17688 : α (aux_sym_10926 O x1 aux_sym_2778 hx hy) = y') (h' : (aux_sym_7379 l').toAffine.Nonsingular x' y')
    (h_step_26621 : addOrderOf (Point.some _ _ h') = N) (i : Fin 5) :
    α (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) = aux_sym_2737 l' (AddSubgroup.zmultiples (Point.some _ _ h')) i := by
  subst hl hxx h_step_17688
  exact eq_of_ring_hom_lem_423 O x1 aux_sym_2778 hx hy α N hN h_step_31441 hu3 hu2 h_step_28530 hul h' h_step_26621 i

end h_step_1310

end

end aux_sym_8266.L.WeierstrassValuationNs3

namespace aux_sym_8266.L.WeierstrassValuationNs3

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem aeval_lem {A E : Type} [CommRing A] [CommRing E] (α : A →+* E) (v : Fin 5 → A)
    (g : MvPolynomial (Fin 5) ℤ) : α (MvPolynomial.aeval v g) = MvPolynomial.aeval (fun i => α (v i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

theorem mvpoly_subring_eq_lem_2 : Subring.closure (Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ)) = ⊤ := by
  have aux_sym_3246 : ∀ g : MvPolynomial (Fin 5) ℤ, g ∈ Subring.closure (Set.range MvPolynomial.X) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [show MvPolynomial.C a = ((a : ℤ) : MvPolynomial (Fin 5) ℤ) by simp]
      exact intCast_mem _ a
    | add p q hp hq => exact Subring.add_mem _ hp hq
    | mul_X p i hp => exact Subring.mul_mem _ hp (Subring.subset_closure ⟨i, rfl⟩)
  exact eq_top_iff.2 fun g _ => aux_sym_3246 g

theorem derivation_eq_lem_23 {E : Type} [CommRing E] (δ : E → E) (aux_sym_1264 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : ∃ δ' : Derivation ℤ E E, ∀ a, δ' a = δ a := by
  let f : E →+ E := AddMonoidHom.mk' δ aux_sym_1264
  have h1 : δ 1 = 0 := by
    have := hmul 1 1; simp only [one_mul, mul_one] at this
    linear_combination -this
  refine ⟨Derivation.mk' ⟨⟨δ, aux_sym_1264⟩, fun n a => ?_⟩ (fun a b => ?_), fun a => rfl⟩
  · exact map_zsmul f n a
  · simp only [smul_eq_mul]; exact hmul a b

section Main

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 aux_sym_2778 : L) (hx : x1 ∈ O) (hy : aux_sym_2778 ∈ O)

theorem derivation_eq_zero_lem_3 : ∃ d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) d ∧
    d (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) = 0 ∧ d (aux_sym_10926 O x1 aux_sym_2778 hx hy) = 1 := by
  haveI := mvpoly_lem_235 O x1 aux_sym_2778 hx hy
  obtain ⟨D', hD', -⟩ := aux_sym_8266.G.aux_lem_28559 O (MvPolynomial (Fin 2) O) (aux_sym_7019 O x1 aux_sym_2778 hx hy)
    (aux_sym_5665 O x1 aux_sym_2778 hx hy).primeCompl (MvPolynomial.pderiv 1)
  refine ⟨D'.restrictScalars ℤ, fun c => ?_, ?_, ?_⟩
  · rw [Derivation.restrictScalars_apply]; exact D'.map_algebraMap c
  · rw [Derivation.restrictScalars_apply, mvpolyAlgHomDef, hD', MvPolynomial.pderiv_X]; simp
  · rw [Derivation.restrictScalars_apply, aux_sym_10926, hD', MvPolynomial.pderiv_X]; simp

theorem derivation_eq_zero_lem_2 (N : ℕ) (d : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy)) (h_step_52063 : derivationAlgHomDef_27 (O := O) d)
    (hdl : d (aux_sym_966 O x1 aux_sym_2778 hx hy) = 0) (h_step_53698 : IsUnit (d (aux_sym_1977 O x1 aux_sym_2778 hx hy N)))
    (hw : IsUnit (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))) (h_step_49017 : IsUnit (2 * aux_sym_10926 O x1 aux_sym_2778 hx hy)) :
    ∃ aux_sym_2868 : Derivation ℤ (aux_sym_7019 O x1 aux_sym_2778 hx hy) (aux_sym_7019 O x1 aux_sym_2778 hx hy), derivationAlgHomDef_27 (O := O) aux_sym_2868 ∧
      aux_sym_2868 (aux_sym_966 O x1 aux_sym_2778 hx hy) = 1 ∧ aux_sym_2868 (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 := by
  obtain ⟨e, h_step_32639, hex, h_step_38403⟩ := derivation_eq_zero_lem_3 O x1 aux_sym_2778 hx hy
  have h_step_48818 : e (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1)) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hex]; simp
  have h_step_16731 : e (aux_sym_966 O x1 aux_sym_2778 hx hy) =
      -(2 * aux_sym_10926 O x1 aux_sym_2778 hx hy * Ring.inverse (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy * (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy - 1))) := by
    rw [aux_sym_966, map_sub, hex, Derivation.leibniz, eq_of_derivation_lem_716 e _ hw, h_step_48818, Derivation.leibniz_pow, h_step_38403]
    simp only [smul_eq_mul, mul_zero, zero_add, zero_sub, mul_one]
    ring
  have hu : IsUnit (e (aux_sym_966 O x1 aux_sym_2778 hx hy)) := by
    rw [h_step_16731]; exact (h_step_49017.mul (aux_lem_21128 _ hw)).neg
  have h_step_22008 : (Ring.inverse (e (aux_sym_966 O x1 aux_sym_2778 hx hy)) • e) (aux_sym_966 O x1 aux_sym_2778 hx hy) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel _ hu]
  refine ⟨Ring.inverse (e (aux_sym_966 O x1 aux_sym_2778 hx hy)) • e -
    ((Ring.inverse (e (aux_sym_966 O x1 aux_sym_2778 hx hy)) • e) (aux_sym_1977 O x1 aux_sym_2778 hx hy N) * Ring.inverse (d (aux_sym_1977 O x1 aux_sym_2778 hx hy N))) • d,
    fun c => ?_, ?_, ?_⟩
  · rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, h_step_32639 c, h_step_52063 c]; simp
  · simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, hdl, mul_zero, sub_zero]
    exact Ring.inverse_mul_cancel _ hu
  · rw [Derivation.sub_apply, Derivation.smul_apply (r := _ * _), smul_eq_mul, mul_assoc,
      Ring.inverse_mul_cancel _ h_step_53698, mul_one, sub_self]

end Main

theorem aux_lem_9399 (h_step_35892 : ringHomDef_109) (h_step_48292 : derivationDef_120) : derivationMvpolyPowerSeriesDef := by
  classical
  intro L _ _ _ aux_sym_7933 x1 aux_sym_2778 h N O h5 h_step_26621 hU hx hy
  obtain ⟨hx', hy', -, -, h_step_49017, -, hw, h_step_17229, h_step_31441⟩ := h_step_35892 L aux_sym_7933 x1 aux_sym_2778 h N O h5 h_step_26621 hU
  obtain ⟨d, h_step_52063, -, -, hdl, -, aux_sym_8602, -, h_step_40990⟩ := h_step_48292 L aux_sym_7933 x1 aux_sym_2778 h N O h5 h_step_26621 hU hx hy
  have hdu : IsUnit (d (aux_sym_1977 O x1 aux_sym_2778 hx hy N)) := aux_lem_7546 O x1 aux_sym_2778 hx hy _ h_step_40990
  refine ⟨derivation_eq_zero_lem_2 O x1 aux_sym_2778 hx hy N d h_step_52063 hdl hdu hw h_step_49017, ?_⟩
  intro aux_sym_2868 aux_sym_9857 h_step_44293 h_step_39816 Φ
  have aux_sym_1276 : ∀ k : ℕ, O.valuation (k : L) = 1 → IsUnit (k : O) := fun k hk =>
    (O.valuation_eq_one_iff _).2 (by simpa using hk)
  have h_step_27337 : ∀ k : ℕ, IsUnit (k : O) → IsUnit (k : aux_sym_7019 O x1 aux_sym_2778 hx hy) := fun k hk => by
    have := hk.map (algebraMap O (aux_sym_7019 O x1 aux_sym_2778 hx hy)); rwa [map_natCast] at this
  have h_step_53530 : IsUnit ((2 * N : ℕ) : O) := aux_sym_1276 _ (by push_cast; exact hU.1)
  have h_step_52893 : IsUnit ((2 : ℕ) : O) := by
    rw [Nat.cast_mul] at h_step_53530; exact isUnit_of_mul_isUnit_left h_step_53530
  have h_step_11443 : IsUnit (2 * (N : aux_sym_7019 O x1 aux_sym_2778 hx hy)) := by
    have := h_step_27337 _ h_step_53530; push_cast at this; exact this
  have hu2 : IsUnit (2 : aux_sym_7019 O x1 aux_sym_2778 hx hy) := isUnit_of_mul_isUnit_left h_step_11443
  have h_step_28530 : IsUnit (N : aux_sym_7019 O x1 aux_sym_2778 hx hy) := isUnit_of_mul_isUnit_right h_step_11443
  have hu3 : IsUnit (3 : aux_sym_7019 O x1 aux_sym_2778 hx hy) := by
    have := h_step_27337 3 (aux_sym_1276 3 (by rw [Nat.cast_ofNat]; exact hU.2.1)); rwa [Nat.cast_ofNat] at this
  have hul : IsUnit (2 * aux_sym_966 O x1 aux_sym_2778 hx hy * (aux_sym_966 O x1 aux_sym_2778 hx hy - 1)) := by
    apply aux_lem_7546
    have ha : IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy)) :=
      (O.valuation_eq_one_iff _).2 (by rw [h_step_17229]; exact hU.2.2.1)
    have aux_sym_4153 : IsUnit (aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy) - 1) :=
      (O.valuation_eq_one_iff _).2 (by push_cast; rw [h_step_17229, Valuation.map_sub_swap]; exact hU.2.2.2)
    rw [show (2 : aux_sym_7019 O x1 aux_sym_2778 hx hy) = ((2 : ℕ) : aux_sym_7019 O x1 aux_sym_2778 hx hy) by norm_num, map_mul, map_mul, map_sub,
      map_natCast, map_one]
    exact (h_step_52893.mul ha).mul aux_sym_4153
  let α0 : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* L := (algebraMap O L).comp (aux_sym_9029 O x1 aux_sym_2778 hx hy)
  let S : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* PowerSeries L := derivationPowerSeriesRingHomDef_2 aux_sym_2868 α0
  let α : aux_sym_7019 O x1 aux_sym_2778 hx hy →+* LaurentSeries L := (HahnSeries.ofPowerSeries ℤ L).comp S
  have hS : ∀ b, S b = Φ b := fun b => rfl
  have h_step_14634 : Φ (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 := by
    ext j
    show (PowerSeries.coeff j) (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 (aux_sym_1977 O x1 aux_sym_2778 hx hy N)) = 0
    rw [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.coeff_mk]
    cases j with
    | zero =>
      show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_1977 O x1 aux_sym_2778 hx hy N)) = 0
      rw [aux_sym_8602, map_zero, smul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, h_step_39816, Function.iterate_fixed (map_zero aux_sym_2868), map_zero, smul_zero]
  have h_step_18276 : Φ (aux_sym_966 O x1 aux_sym_2778 hx hy) = PowerSeries.C aux_sym_7933 + PowerSeries.X := by
    ext j
    show (PowerSeries.coeff j) (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 (aux_sym_966 O x1 aux_sym_2778 hx hy)) = _
    rw [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.coeff_mk]
    rcases j with _ | _ | j
    · show ((Nat.factorial 0 : ℚ)⁻¹) • algebraMap O L (aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy)) = _
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_X, if_true]
      rw [show algebraMap O L (aux_sym_9029 O x1 aux_sym_2778 hx hy (aux_sym_966 O x1 aux_sym_2778 hx hy)) = aux_sym_7933 from h_step_17229]
      simp
    · rw [Function.iterate_one, h_step_44293, map_one]
      simp [PowerSeries.coeff_X]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h_step_44293, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero aux_sym_2868), map_zero, smul_zero]
      simp [PowerSeries.coeff_X]
  have h_step_17179 := h_step_31441 (LaurentSeries L) α
  obtain ⟨hT, -, -⟩ := h_step_17179 1 (by omega) (by omega)
  have h_step_35938 : α (aux_sym_1977 O x1 aux_sym_2778 hx hy N) = 0 := by
    show HahnSeries.ofPowerSeries ℤ L (S (aux_sym_1977 O x1 aux_sym_2778 hx hy N)) = 0
    rw [hS, h_step_14634, map_zero]
  have h_step_14239 : α (auxDef_4087 O x1 aux_sym_2778 hx hy (N - 1)).1 = α (mvpolyAlgHomDef O x1 aux_sym_2778 hx hy) := by
    have := h_step_35938; rw [aux_sym_1977, map_sub, sub_eq_zero] at this; exact this
  obtain ⟨h_step_55372, hia, h_step_15935⟩ := h_step_17179 (N - 1) (by omega) (by omega)
  have h_step_54052 : (N - 1) • Point.some _ _ hT = Point.some _ _ hia := h_step_15935.symm
  obtain ⟨h1b, hib, h_step_42796⟩ := h_step_17179 (N - 2) (by omega) (by omega)
  have h_step_35851 : (N - 2) • Point.some _ _ hT = Point.some _ _ hib := h_step_42796.symm
  have hsplit : N • Point.some _ _ hT = (N - 1) • Point.some _ _ hT + Point.some _ _ hT := by
    rw [← succ_nsmul]; congr 1; omega
  have h_step_208 : N • Point.some _ _ hT = 0 := by
    rcases Y_eq_of_X_eq hia.1 hT.1 h_step_14239 with h_step_42552 | h_step_42552
    · exfalso
      have e1 : (N - 1) • Point.some _ _ hT = Point.some _ _ hT := by
        rw [h_step_54052]; simp only [Point.some.injEq]; exact ⟨h_step_14239, h_step_42552⟩
      have e2 : (N - 1) • Point.some _ _ hT = (N - 2) • Point.some _ _ hT + Point.some _ _ hT := by
        rw [← succ_nsmul]; congr 1; omega
      rw [e2, add_eq_right, h_step_35851] at e1
      exact Point.some_ne_zero _ e1
    · have e1 : (N - 1) • Point.some _ _ hT = -Point.some _ _ hT := by
        rw [h_step_54052, Point.neg_some]; simp only [Point.some.injEq]; exact ⟨h_step_14239, h_step_42552⟩
      rw [hsplit, e1, neg_add_cancel]
  have h_step_35061 : addOrderOf (Point.some _ _ hT) = N := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨h_step_208, fun m hm hm0 => ?_⟩
    obtain ⟨h_step_22576, hi, he⟩ := h_step_17179 m hm0 hm
    have aux_sym_7719 : m • Point.some _ _ hT = Point.some _ _ hi := he.symm
    rw [aux_sym_7719]; exact Point.some_ne_zero _
  have h_step_43152 : ∀ i, α (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) =
      aux_sym_2737 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) i :=
    eq_of_ring_hom_lem_423 O x1 aux_sym_2778 hx hy α N (by omega) h_step_17179 hu3 hu2 h_step_28530 hul hT h_step_35061
  have h_step_37562 : ∀ i, α0 (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) = aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some _ _ h)) i :=
    eq_of_ring_hom_lem_198 O x1 aux_sym_2778 hx hy α0 N (by omega) (h_step_31441 L α0) hu3 hu2 h_step_28530 hul aux_sym_7933 x1 aux_sym_2778 h_step_17229
      (aux_eq_lem_7186 O x1 aux_sym_2778 hx hy) (aux_eq_lem_15520 O x1 aux_sym_2778 hx hy) h h_step_26621
  obtain ⟨aux_sym_1531, hD0⟩ := derivation_eq_lem_23 (E := PowerSeries L) (PowerSeries.derivative (R := L))
    (map_add _) (fun a b => by have h := (PowerSeries.derivative (R := L)).leibniz a b; simp only [smul_eq_mul] at h; exact h)
  obtain ⟨δ, hδ, -⟩ := @aux_sym_8266.G.aux_lem_28559 ℤ (PowerSeries L) (LaurentSeries L) _ _ _ (Ring.toIntAlgebra _) (Ring.toIntAlgebra _) _
    (by
      refine ⟨fun n a b => ?_⟩
      simp only [Algebra.smul_def]
      rw [map_zsmul, smul_mul_assoc])
    (Submonoid.powers PowerSeries.X) _ aux_sym_1531
  have aux_sym_5513 : ∀ a : PowerSeries L, δ (HahnSeries.ofPowerSeries ℤ L a) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.derivative (R := L) a) := by
    intro a; rw [← hD0]; exact hδ a
  have h_step_35303 := aux_sym_5513
  have h_step_30090 : ∀ b, α (aux_sym_2868 b) = δ (α b) := by
    intro b
    show HahnSeries.ofPowerSeries ℤ L (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 (aux_sym_2868 b)) =
      δ (HahnSeries.ofPowerSeries ℤ L (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 b))
    rw [h_step_35303, (aux_sym_8266.G.aux_lem_24701 _ L aux_sym_2868 α0).2 b]
  have h_step_13320 : α (aux_sym_966 O x1 aux_sym_2778 hx hy) = HahnSeries.ofPowerSeries ℤ L (PowerSeries.C aux_sym_7933 + PowerSeries.X) := by
    show HahnSeries.ofPowerSeries ℤ L (S (aux_sym_966 O x1 aux_sym_2778 hx hy)) = _
    rw [hS, h_step_18276]
  have aux_sym_8036 : ∀ c : L, α (aux_sym_966 O x1 aux_sym_2778 hx hy) ≠ HahnSeries.ofPowerSeries ℤ L (PowerSeries.C c) := by
    intro c hc
    rw [h_step_13320] at hc
    have := congrArg (PowerSeries.coeff 1) (HahnSeries.ofPowerSeries_injective hc)
    simp [PowerSeries.coeff_X] at this
  have h_step_37477 : α (aux_sym_966 O x1 aux_sym_2778 hx hy) ≠ 0 := by simpa using aux_sym_8036 0
  have h_step_16910 : α (aux_sym_966 O x1 aux_sym_2778 hx hy) ≠ 1 := by simpa using aux_sym_8036 1
  have h_step_55247 : δ (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) = 1 := by
    rw [h_step_13320, h_step_35303, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add, map_one]
  haveI : CharZero (LaurentSeries L) :=
    charZero_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective
  haveI : Finite (AddSubgroup.zmultiples (Point.some _ _ hT)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_step_35061]; omega)
  have hV3 := aux_sym_8266.V.aux_lem_24464 (LaurentSeries L) (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) h_step_37477 h_step_16910
    (AddSubgroup.zmultiples (Point.some _ _ hT)) δ h_step_55247
  let Ψ : MvPolynomial (Fin 5) ℤ →+* PowerSeries L :=
    S.comp (MvPolynomial.aeval (R := ℤ) (finsetEvalSumDef O x1 aux_sym_2778 hx hy N)).toRingHom
  have hΨ : ∀ g, Ψ g = S (MvPolynomial.aeval (finsetEvalSumDef O x1 aux_sym_2778 hx hy N) g) := fun g => rfl
  have hgen : ∀ g ∈ Set.range (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℤ),
      PowerSeries.derivative (R := L) (Ψ g) = Ψ (D ℤ g) := by
    rintro _ ⟨i, rfl⟩
    rw [hΨ, hΨ, MvPolynomial.aeval_X]
    show PowerSeries.derivative (R := L) (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i)) = _
    rw [(aux_sym_8266.G.aux_lem_24701 _ L aux_sym_2868 α0).2]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    show α (aux_sym_2868 (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i)) = α (MvPolynomial.aeval (finsetEvalSumDef O x1 aux_sym_2778 hx hy N) (D ℤ (MvPolynomial.X i)))
    have hf2 : (fun k => α (finsetEvalSumDef O x1 aux_sym_2778 hx hy N k)) =
        aux_sym_2737 (α (aux_sym_966 O x1 aux_sym_2778 hx hy)) (AddSubgroup.zmultiples (Point.some _ _ hT)) := funext h_step_43152
    rw [h_step_30090, h_step_43152, hV3 i, aeval_lem, hf2]
  refine ⟨h_step_14634, h_step_18276, hT, h_step_35061, fun i => h_step_43152 i, fun i => ?_⟩
  have key := aux_sym_8266.G.aux_lem_24291 (MvPolynomial (Fin 5) ℤ) L (D ℤ) _ mvpoly_subring_eq_lem_2 Ψ hgen (MvPolynomial.X i)
  have h_step_31809 : Ψ (MvPolynomial.X i) = Φ (finsetEvalSumDef O x1 aux_sym_2778 hx hy N i) := by
    rw [hΨ, MvPolynomial.aeval_X]; rfl
  rw [← h_step_31809, key]
  unfold aux_sym_8266.G.derivationPowerSeriesRingHomDef
  congr 1
  funext j
  congr 1
  rw [RingHom.comp_apply, hΨ]
  show PowerSeries.constantCoeff (aux_sym_8266.G.derivationPowerSeriesRingHomDef aux_sym_2868 α0 _) = _
  rw [aux_sym_8266.G.derivationPowerSeriesRingHomDef, PowerSeries.constantCoeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id, aeval_lem]
  have hf : (fun k => α0 (finsetEvalSumDef O x1 aux_sym_2778 hx hy N k)) = aux_sym_2737 aux_sym_7933 (AddSubgroup.zmultiples (Point.some _ _ h)) :=
    funext h_step_37562
  exact congrArg (fun v => MvPolynomial.aeval v ((⇑(D ℤ))^[j] (MvPolynomial.X i))) hf

end

end aux_sym_8266.L.WeierstrassValuationNs3

namespace aux_sym_8266.L

theorem aux_lem_19305 : derivationMvpolyPowerSeriesDef := WeierstrassValuationNs3.aux_lem_9399 aux_lem_20111 aux_lem_1560

end aux_sym_8266.L
