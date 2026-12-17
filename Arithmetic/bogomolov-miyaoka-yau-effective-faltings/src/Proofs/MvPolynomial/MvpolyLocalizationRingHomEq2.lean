module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3691
open MvPolynomial

theorem mvpoly_aeval_eq_lem_42 {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : aux_sym_5167.V.AuxStruct13 K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval x p := by
  classical
  have h_step_22643 : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let h_step_37535 : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr h_step_22643)
  let h_step_26192 : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, h_step_37535 (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, h_step_26192 (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have aux_sym_5181 : RingHom.ker h_step_37535.rangeRestrict ≤ RingHom.ker h_step_26192 := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : h_step_37535 h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have h_step_46113 := congrArg h_step_37535 ha
    have h_step_5195 := congrArg h_step_26192 ha
    rw [map_mul, hh', zero_mul, hY] at h_step_46113
    have ha0 : aeval x a = 0 := hx a h_step_46113.symm
    rw [map_mul, map_pow, hX, hX, ha0] at h_step_5195
    exact (mul_eq_zero.mp h_step_5195).resolve_right (pow_ne_zero _ hq)
  let φ : h_step_37535.range →+* F := h_step_37535.rangeRestrict.liftOfSurjective h_step_37535.rangeRestrict_surjective ⟨h_step_26192, aux_sym_5181⟩
  have hφ : ∀ a, φ (h_step_37535.rangeRestrict a) = h_step_26192 a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨h_step_37535.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * h_step_37535 (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ h_step_37535.range := ⟨algebraMap _ L p, hY p⟩
    simp only [aux_sym_5167.V.AuxStruct13.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : h_step_37535.range) = h_step_37535.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end AuxNs3019.AuxNs3294.AuxNs3691
