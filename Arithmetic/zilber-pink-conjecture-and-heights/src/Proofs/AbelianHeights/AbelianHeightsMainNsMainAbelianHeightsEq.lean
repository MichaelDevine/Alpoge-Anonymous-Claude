import Mathlib
import Proofs.AbelianHeights.LRingAbelianHeights726
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.SchemesCurves.AbelianHeightsNs60SchemesCurvesEq
import Proofs.CoreArithmetic.AbelianHeightsMainNsCoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.AbelianHeightsMainNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem abelian_heights_eq_lem_436 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem artin_galois_eq_lem_10566 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem abelian_heights_eq_lem_1900 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem val_eq_lem_136 {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section h_step_hyp_34454

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

def mvpolyPolyDef_710 : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* L := (algebraMap O L).comp (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy)

theorem mvpoly_poly_eq_lem_630 (p : MvPolynomial (Fin 2) O) :
    abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy (algebraMap _ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) p) = mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy p := by
  unfold abelianHeightsDef_700; exact IsLocalization.lift_eq _ _

theorem abelian_heights_eq_lem_1006 : mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = x1 := by
  simp [mvpolyPolyDef_710, mvpolyPolyDef_28, mvpoly_poly_eq_lem_630, mvpolyPolyIdealDef_180]

theorem abelian_heights_eq_lem_2354 : mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = core_arithmetic_le_lem_1694 := by
  simp [mvpolyPolyDef_710, mvpolyPolyDef_1426, mvpoly_poly_eq_lem_630, mvpolyPolyIdealDef_180]

theorem abelian_heights_eq_lem_740 (a : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (h : IsUnit (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) p s
  have hs : IsUnit (mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (mvpolyPolyIdealDef_180 O x1 core_arithmetic_le_lem_1694 hx hy p) := by
    have := congrArg (abelianHeightsDef_700 O x1 core_arithmetic_le_lem_1694 hx hy) hspec
    rw [map_mul, mvpoly_poly_eq_lem_630, mvpoly_poly_eq_lem_630] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy) p s).2 hpc

theorem val_eq_lem_90 (a : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (h : O.valuation (mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy a) = 1) : IsUnit a :=
  abelian_heights_eq_lem_740 O x1 core_arithmetic_le_lem_1694 hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem abelian_heights_eq_lem_1400 (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) :
    mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2 = mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy ^ 3 - (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2 +
      abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold abelianHeightsDef_64
  linear_combination (-(mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2)) * h

theorem abelian_heights_eq_lem_2632 (u : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :
    derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy u = 3 * u ^ 2 - 2 * (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * u + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy := by
  simp [derivAbsDef_2, artinGaloisDef_1580]; ring

theorem abelian_heights_prop_lem_406 {E : Type} [Field E] (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (l' : E)
    (hl : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = l') (h_step_hyp_55360 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))
    (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) :
    (CoreArithmeticNs2748 l').toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (abelian_heights_eq_lem_1400 O x1 core_arithmetic_le_lem_1694 hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2]
    linear_combination this
  · have := (h_step_hyp_55360.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [CoreArithmeticNs2748] using this

theorem abelian_heights_prop_lem_238 {E : Type} [Field E] [DecidableEq E] (α : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy →+* E) (l' : E)
    (hl : α (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = l') (h_step_hyp_55360 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))
    (h1 : (CoreArithmeticNs2748 l').toAffine.Nonsingular (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) →
      ∃ hi : (CoreArithmeticNs2748 l').toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1)
          (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) ≠ (CoreArithmeticNs2748 l').toAffine.negY (α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) (α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) := by
    have h0 := (h_step_hyp_55360.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, CoreArithmeticNs2748]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (CoreArithmeticNs2748 l').toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).1) (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have polynomial_rings_eq_lem_5442 := slope_of_Y_ne (W := (CoreArithmeticNs2748 l').toAffine) rfl hay
    apply abelian_heights_eq_lem_1900
    · show α ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))) = _
      rw [polynomial_rings_eq_lem_5442, abelian_heights_eq_lem_2632]
      simp only [addX, negY, abelianHeightsDef_726, CoreArithmeticNs2748, polynomial_rings_le_lem_2, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, abelian_heights_eq_lem_436 α _ h_step_hyp_55360, hl]
      ring
    · show α ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
        (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))) = _
      rw [polynomial_rings_eq_lem_5442, abelian_heights_eq_lem_2632]
      simp only [addY, negAddY, addX, negY, abelianHeightsDef_726, CoreArithmeticNs2748, polynomial_rings_le_lem_2, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, abelian_heights_eq_lem_436 α _ h_step_hyp_55360, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (CoreArithmeticNs2748 l').toAffine.Nonsingular (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).1)
        (α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have coeff_ne_zero_of_val_lem : α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 ≠ α (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne coeff_ne_zero_of_val_lem]
    have polynomial_rings_eq_lem_5442 := slope_of_X_ne (W := (CoreArithmeticNs2748 l').toAffine) (y₁ := α (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2)
      (y₂ := α (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) coeff_ne_zero_of_val_lem
    apply abelian_heights_eq_lem_1900
    · show α ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
          Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))) = _
      rw [polynomial_rings_eq_lem_5442]
      simp only [addX, abelianHeightsDef_726, CoreArithmeticNs2748, polynomial_rings_le_lem_2, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, abelian_heights_eq_lem_436 α _ hu2, hl]
      ring
    · show α ((abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2
        (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
          Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy))) = _
      rw [polynomial_rings_eq_lem_5442]
      simp only [addY, negAddY, addX, negY, abelianHeightsDef_726, CoreArithmeticNs2748, polynomial_rings_le_lem_2, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, abelian_heights_eq_lem_436 α _ hu2, hl]
      ring

end h_step_hyp_34454

end

end AbelianHeightsNs446.L.AbelianHeightsMainNs

namespace AbelianHeightsNs446.L.AbelianHeightsMainNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem val_le_lem_226 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem val_eq_lem_6 (O : ValuationSubring L) (N : ℕ) (h_val_hyp_254 : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  val_eq_lem_136 O 2 N (by exact_mod_cast val_le_lem_226 O 2) (val_le_lem_226 O N) h_val_hyp_254

theorem abelian_heights_eq_lem_420 {l a : L} (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact artin_galois_eq_lem_10566 rfl (by simp [negY, CoreArithmeticNs2748])

variable [DecidableEq L]

theorem abelian_heights_eq_zero_lem_210 {l a : L} (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← abelian_heights_eq_lem_420 h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem abelian_heights_mem_lem_68 (hint : AbelianHeightsNs446.C.IsValNeZeroPred10) (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : L) (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (h_step_hyp_30152 : addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N)
    (hU : IsValEqPred4 O convexMeasureDef_642 N) : x1 ∈ O ∧ core_arithmetic_le_lem_1694 ∈ O := by
  obtain ⟨h_val_hyp_254, -, h_step_hyp_914, h_step_hyp_8616⟩ := hU
  have h_eq_zero_hyp_4 : N • Point.some x1 core_arithmetic_le_lem_1694 h = 0 := h_step_hyp_30152 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 core_arithmetic_le_lem_1694 h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O convexMeasureDef_642 N (by omega) h_val_hyp_254 h_step_hyp_914 h_step_hyp_8616 _ h_eq_zero_hyp_4 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff core_arithmetic_le_lem_1694).1 h2⟩

theorem val_eq_lem_66 (h_step_hyp_306 : AbelianHeightsNs446.C.IsValNeZeroPred16) (hdiff : AbelianHeightsNs446.C.IsValNeZeroPred8) (convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 : L)
    (h : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (h_step_hyp_30152 : addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N) (hU : IsValEqPred4 O convexMeasureDef_642 N) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation core_arithmetic_le_lem_1694 = 1 ∧
      IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) ∧ IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) ∧
      mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = convexMeasureDef_642 ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy i).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) := by
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = Point.some x1 core_arithmetic_le_lem_1694 h := ⟨_, rfl⟩
  rw [← h_step_hyp_50862] at h_step_hyp_30152
  obtain ⟨h_val_hyp_254, -, h_step_hyp_914, h_step_hyp_8616⟩ := hU
  have h_ne_zero_hyp_608 : convexMeasureDef_642 ≠ 0 := by rintro rfl; simp at h_step_hyp_914
  have val_fld_1682 : convexMeasureDef_642 ≠ 1 := by rintro rfl; simp at h_step_hyp_8616
  have h_le_hyp_1950 : 0 < N := by omega
  have h_eq_zero_hyp_4 : N • P = 0 := h_step_hyp_30152 ▸ addOrderOf_nsmul_eq_zero _
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (h_step_hyp_30152 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using polynomial_rings_eq_of_mvpoly_poly_lem_560 1 one_pos (by omega)
  obtain ⟨matrix_linear_eq_lem_4296, -⟩ := val_eq_lem_6 O N h_val_hyp_254
  have hyv : O.valuation core_arithmetic_le_lem_1694 = 1 := by
    have := h_step_hyp_306 L O convexMeasureDef_642 N h_le_hyp_1950 h_val_hyp_254 h_step_hyp_914 h_step_hyp_8616 P h_eq_zero_hyp_4 hP0 (polynomial_rings_eq_of_mvpoly_poly_lem_560 2 (by norm_num) (by omega))
    rw [h_step_hyp_50862] at this; exact this
  have h_val_hyp_68 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, matrix_linear_eq_lem_4296, h_val_hyp_254, one_mul]
  have h_diff_hyp_80 : ∀ (a : L) (ha : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := abelian_heights_eq_zero_lem_210 ha N
    have h_step_hyp_9322 : 2 • Point.some a 0 ha = 0 := by simpa using abelian_heights_eq_zero_lem_210 ha 1
    have coeff_ne_zero_of_val_lem : P ≠ Point.some a 0 ha := fun he => polynomial_rings_eq_of_mvpoly_poly_lem_560 2 (by norm_num) (by omega) (by rw [he]; exact h_step_hyp_9322)
    have hne' : P ≠ -Point.some a 0 ha := by rw [abelian_heights_eq_lem_420]; exact coeff_ne_zero_of_val_lem
    have h_ne_zero_hyp_604 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have h_eq_zero_hyp_96 : (2 * N) • P = 0 := by rw [mul_nsmul', h_eq_zero_hyp_4, smul_zero]
    have := hdiff L O convexMeasureDef_642 (2 * N) (by omega) h_val_hyp_68 h_step_hyp_914 h_step_hyp_8616 _ _ h_eq_zero_hyp_96 hQ hP0 h_ne_zero_hyp_604 coeff_ne_zero_of_val_lem hne'
    rw [h_step_hyp_50862] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using h_diff_hyp_80 0 (abelian_heights_ne_zero_lem_262 h_ne_zero_hyp_608)
  have he1 : (CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2]; ring, Or.inl ?_⟩
    simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2]
    intro hc; apply val_fld_1682; linear_combination hc
  have h_val_hyp_298 : O.valuation (x1 - 1) = 1 := h_diff_hyp_80 1 he1
  have h_step_hyp_55360 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) := val_eq_lem_90 O x1 core_arithmetic_le_lem_1694 hx hy _
    (by rw [map_mul, map_ofNat, abelian_heights_eq_lem_2354, map_mul, matrix_linear_eq_lem_4296, hyv, one_mul])
  have hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) := val_eq_lem_90 O x1 core_arithmetic_le_lem_1694 hx hy _
    (by rw [map_mul, map_sub, map_one, abelian_heights_eq_lem_1006, map_mul, hvx, h_val_hyp_298, one_mul])
  have hl : mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = convexMeasureDef_642 := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have h_ne_zero_hyp_1438 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h_val_hyp_298; exact zero_ne_one h_val_hyp_298
    have he : core_arithmetic_le_lem_1694 ^ 2 = x1 ^ 3 - (1 + convexMeasureDef_642) * x1 ^ 2 + convexMeasureDef_642 * x1 := by
      have := (equation_iff x1 core_arithmetic_le_lem_1694).1 h.1
      simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at this; linear_combination this
    unfold abelianHeightsDef_64
    rw [map_sub, map_mul, map_pow, abelian_heights_eq_lem_436 _ _ hw, map_mul, map_sub, map_one, abelian_heights_eq_lem_1006, abelian_heights_eq_lem_2354, he]
    field_simp
    ring
  have h_eq_hyp_8490 := abelian_heights_prop_lem_406 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy) convexMeasureDef_642 hl h_step_hyp_55360 hw
  have h_eq_hyp_7050 : Point.some _ _ h_eq_hyp_8490 = P := by rw [h_step_hyp_50862]; exact artin_galois_eq_lem_10566 (abelian_heights_eq_lem_1006 ..) (abelian_heights_eq_lem_2354 ..)
  refine ⟨hvx, h_val_hyp_298, hyv, h_step_hyp_55360, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro norm_le_lem_352 convexMeasureDef_912
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := abelian_heights_prop_lem_238 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy) convexMeasureDef_642 hl h_step_hyp_55360 h_eq_hyp_8490 j
      (fun j' hj' h_ne_hyp_94 => IH j' (by omega) hj' (by omega))
    rw [h_eq_hyp_7050] at hPi
    have hS : wittSubspaceDef_1026 ((j + 2) • P) = mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have h_le_hyp_12420 : N • ((j + 2) • P) = 0 := by rw [smul_comm, h_eq_zero_hyp_4, smul_zero]
    have hS0 := polynomial_rings_eq_of_mvpoly_poly_lem_560 (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => polynomial_rings_eq_of_mvpoly_poly_lem_560 (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have h_ne_hyp_20 : (j + 2) • P ≠ -P := fun he => polynomial_rings_eq_of_mvpoly_poly_lem_560 (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have core_arithmetic_eq_lem_15176 := hdiff L O convexMeasureDef_642 N h_le_hyp_1950 h_val_hyp_254 h_step_hyp_914 h_step_hyp_8616 _ _ h_le_hyp_12420 h_eq_zero_hyp_4 hS0 hP0 hST h_ne_hyp_20
    rw [hS, h_step_hyp_50862] at core_arithmetic_eq_lem_15176
    apply val_eq_lem_90
    rw [map_sub, abelian_heights_eq_lem_1006]; exact core_arithmetic_eq_lem_15176

end Main

end

end AbelianHeightsNs446.L.AbelianHeightsMainNs

namespace AbelianHeightsNs446.L

open WeierstrassCurve.Affine

theorem abelian_heights_eq_lem_2636 (hint : AbelianHeightsNs446.C.IsValNeZeroPred10) (h_step_hyp_306 : AbelianHeightsNs446.C.IsValNeZeroPred16) (hdiff : AbelianHeightsNs446.C.IsValNeZeroPred8) : AbelianHeightsNs446.L.ValStruct48 := by
  intro L _ _ _ convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O hN h_step_hyp_30152 hU
  obtain ⟨hx, hy⟩ := AbelianHeightsMainNs.abelian_heights_mem_lem_68 hint convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O hN h_step_hyp_30152 hU
  obtain ⟨hvx, h_val_hyp_298, -, h_step_hyp_55360, hw, hl, hu⟩ := AbelianHeightsMainNs.val_eq_lem_66 h_step_hyp_306 hdiff convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O hN h_step_hyp_30152 hU hx hy
  refine ⟨hx, hy, hvx, h_val_hyp_298, h_step_hyp_55360, hu, hw, hl, ?_⟩
  intro E _ _ α i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912
  have h1 := AbelianHeightsMainNs.abelian_heights_prop_lem_406 O x1 core_arithmetic_le_lem_1694 hx hy α _ rfl h_step_hyp_55360 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact AbelianHeightsMainNs.abelian_heights_prop_lem_238 O x1 core_arithmetic_le_lem_1694 hx hy α _ rfl h_step_hyp_55360 h1 j (fun j' hj' h_ne_hyp_94 => hu j' hj' (by omega))

end AbelianHeightsNs446.L

namespace AbelianHeightsNs446.L.AbelianHeightsMainNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 core_arithmetic_le_lem_1694 : L) (hx : x1 ∈ O) (hy : core_arithmetic_le_lem_1694 ∈ O)

theorem polynomial_rings_eq_lem_6832 (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1))) :
    ∃ d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), IsAbelianHeightsPropPred20 (O := O) d ∧
      d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ∧
      d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let CoreArithmeticNs646 : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := AbelianHeightsNs446.G.schemes_curves_eq_lem_3456 ℤ (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)
    (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy).primeCompl (CoreArithmeticNs646.restrictScalars ℤ)
  have hR : ∀ p, (CoreArithmeticNs646.restrictScalars ℤ) p = CoreArithmeticNs646 p := fun _ => rfl
  have h_step_hyp_61424 : algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (MvPolynomial.X 0) = mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (MvPolynomial.X 1) = mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (mvpolyPolyIdealDef_116 O x1 core_arithmetic_le_lem_1694 hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← h_step_hyp_61424, hD', hR]
    simp only [CoreArithmeticNs646, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, h_step_hyp_61424, hX1, smul_eq_mul]
    linear_combination (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [CoreArithmeticNs646, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, h_step_hyp_61424, hX1, smul_eq_mul]
    rw [abelian_heights_eq_lem_2632]
    unfold abelianHeightsDef_64
    linear_combination (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * h

theorem abelian_heights_eq_zero_lem_190 (d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)))
    (hdx : d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
    (hdy : d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) :
    d (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have h_deg_hyp_22 : d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)) =
      (2 * mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1) * (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := core_arithmetic_eq_lem_13074 d _ _ h
  rw [h_deg_hyp_22] at hdu
  rw [abelian_heights_eq_lem_2632] at hdy
  unfold abelianHeightsDef_64 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) * h

theorem abelian_heights_le_lem_944 (d : Derivation ℤ (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) (IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy)) (h_step_hyp_55360 : IsUnit (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy))
    (hw : IsUnit (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy * (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - 1)))
    (hdx : d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
    (hdy : d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = 3 * mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy ^ 2 - 2 * (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy +
      abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)
    (hdl : d (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy j).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) →
      d (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 ∧
      d (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 = ((n + 2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) *
        (3 * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 ^ 2 - 2 * (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 +
          abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) ∧
      (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 ^ 2 = (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 ^ 3 -
        (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 ^ 2 +
          abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).1 =
        (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) ^ 2 +
          (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy := by
      show (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) = _
      simp only [addX, abelianHeightsDef_726]; ring
    have hy2 : (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).2 =
        -((derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) *
          ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) + mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) := by
      rw [show (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).2 = (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
          (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)
          (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) from rfl,
        show (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).1 = (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
          (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
          (derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) * Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, abelianHeightsDef_726]; ring
    have key := core_arithmetic_eq_lem_25774 d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)
      (Ring.inverse (2 * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy)) _ _ _ (abelian_heights_eq_lem_1400 O x1 core_arithmetic_le_lem_1694 hx hy hw)
      (Ring.mul_inverse_cancel _ h_step_hyp_55360) hdx hdy hdl (by rw [abelian_heights_eq_lem_2632]) hx2 hy2
    show d (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).1 = 2 * ((2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).1 =
        (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
          Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) ^ 2 +
          (1 + abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) - (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy := by
      show (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
        (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
          Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) = _
      simp only [addX, abelianHeightsDef_726]; ring
    have h_eq_hyp_7082 : (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).2 =
        -((((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
          Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) *
          ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).1 - (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1) + (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2) := by
      rw [show (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).2 = (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addY
          (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2
          (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
            Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) from rfl,
        show (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 3)).1 = (abelianHeightsDef_726 (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy)).toAffine.addX
          (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
          (((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).2 - mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) *
            Ring.inverse ((absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (n + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, abelianHeightsDef_726]; ring
    have key := core_arithmetic_prop_lem_1050 d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) (abelianHeightsDef_64 O x1 core_arithmetic_le_lem_1694 hx hy) _ _ _
      ((n + 2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) _ _ _ (abelian_heights_eq_lem_1400 O x1 core_arithmetic_le_lem_1694 hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 h_eq_hyp_7082
    have hk : ((n + 1 + 2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) = ((n + 2 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end AbelianHeightsNs446.L.AbelianHeightsMainNs

namespace AbelianHeightsNs446.L

open WeierstrassCurve.Affine

theorem abelian_heights_eq_lem_842 (h_step_hyp_306 : AbelianHeightsNs446.C.IsValNeZeroPred16) (hdiff : AbelianHeightsNs446.C.IsValNeZeroPred8) : AbelianHeightsNs446.L.AbelianHeightsStruct212 := by
  intro L _ _ _ convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O hN h_step_hyp_30152 hU hx hy
  obtain ⟨hvx, h_val_hyp_298, hyv, h_step_hyp_55360, hw, hl, hu⟩ :=
    AbelianHeightsMainNs.val_eq_lem_66 h_step_hyp_306 hdiff convexMeasureDef_642 x1 core_arithmetic_le_lem_1694 h N O hN h_step_hyp_30152 hU hx hy
  obtain ⟨d, h_step_hyp_48764, hdx, hdy⟩ := AbelianHeightsMainNs.polynomial_rings_eq_lem_6832 O x1 core_arithmetic_le_lem_1694 hx hy hw
  have hdl := AbelianHeightsMainNs.abelian_heights_eq_zero_lem_190 O x1 core_arithmetic_le_lem_1694 hx hy d hw hdx hdy
  have h_mem_hyp_934 := hdy
  rw [AbelianHeightsMainNs.abelian_heights_eq_lem_2632] at h_mem_hyp_934
  have h_mem_hyp_2430 := AbelianHeightsMainNs.abelian_heights_le_lem_944 O x1 core_arithmetic_le_lem_1694 hx hy d h_step_hyp_55360 hw hdx h_mem_hyp_934 hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h_eq_hyp_8490 := AbelianHeightsMainNs.abelian_heights_prop_lem_406 O x1 core_arithmetic_le_lem_1694 hx hy (AbelianHeightsMainNs.mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy) convexMeasureDef_642 hl h_step_hyp_55360 hw
  have h_eq_hyp_7050 : Point.some _ _ h_eq_hyp_8490 = Point.some x1 core_arithmetic_le_lem_1694 h :=
    AbelianHeightsMainNs.artin_galois_eq_lem_10566 (AbelianHeightsMainNs.abelian_heights_eq_lem_1006 ..) (AbelianHeightsMainNs.abelian_heights_eq_lem_2354 ..)
  obtain ⟨hi, hPi⟩ := AbelianHeightsMainNs.abelian_heights_prop_lem_238 O x1 core_arithmetic_le_lem_1694 hx hy (AbelianHeightsMainNs.mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy) convexMeasureDef_642 hl h_step_hyp_55360 h_eq_hyp_8490 m
    (fun j hj hjm => hu j hj (by omega))
  have h_eq_zero_hyp_4 : (m + 3) • Point.some x1 core_arithmetic_le_lem_1694 h = 0 := h_step_hyp_30152 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 core_arithmetic_le_lem_1694 h = -Point.some x1 core_arithmetic_le_lem_1694 h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact h_eq_zero_hyp_4
  rw [h_eq_hyp_7050, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, CoreArithmeticNs2748, zero_mul, sub_zero] at hY
  have hh : abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy (m + 3) = (absDef_172 O x1 core_arithmetic_le_lem_1694 hx hy (m + 2)).1 - mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy := rfl
  have h_step_hyp_60666 : AbelianHeightsMainNs.mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * core_arithmetic_le_lem_1694 := by
    rw [hh, map_sub, (h_mem_hyp_2430 m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, AbelianHeightsMainNs.abelian_heights_eq_lem_2354, hY]
    push_cast; ring
  refine ⟨d, h_step_hyp_48764, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i matrix_linear_eq_zero_lem_1390 convexMeasureDef_912
    rcases i with _ | _ | j
    · omega
    · show d (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy) = 2 * ((1 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy ∧
        d (mvpolyPolyDef_1426 O x1 core_arithmetic_le_lem_1694 hx hy) = ((1 : ℕ) : IsSubmoduleIffPred42 O x1 core_arithmetic_le_lem_1694 hx hy) * derivAbsDef_2 O x1 core_arithmetic_le_lem_1694 hx hy (mvpolyPolyDef_28 O x1 core_arithmetic_le_lem_1694 hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := h_mem_hyp_2430 j (fun j' hj' h_ne_hyp_94 => hu j' hj' (by omega))
      rw [AbelianHeightsMainNs.abelian_heights_eq_lem_2632]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : AbelianHeightsMainNs.mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, AbelianHeightsMainNs.abelian_heights_eq_lem_1006, sub_self]
    exact this
  · exact h_step_hyp_60666
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (AbelianHeightsMainNs.mvpolyPolyDef_710 O x1 core_arithmetic_le_lem_1694 hx hy (d (abelianHeightsDef_168 O x1 core_arithmetic_le_lem_1694 hx hy (m + 3)))) = 1
    obtain ⟨matrix_linear_eq_lem_4296, -⟩ := AbelianHeightsMainNs.val_eq_lem_6 O (m + 3) hU.1
    rw [h_step_hyp_60666, show -2 * ((m + 3 : ℕ) : L) * core_arithmetic_le_lem_1694 = -(2 * ((m + 3 : ℕ) : L) * core_arithmetic_le_lem_1694) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end AbelianHeightsNs446.L
