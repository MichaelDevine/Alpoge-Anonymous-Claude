module
public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst PolynomialRingsNs1760)
open Fintype (card)

namespace AbelianHeightsNs546

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem mvpoly_poly_le_lem_124 (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem core_arithmetic_le_lem_6308 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : ConvexMeasurePermNs X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : ConvexMeasurePermNs Y (size L') P :=
  ⟨hP.1.trans (polynomial_rings_le_lem_1326 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (polynomial_rings_le_lem_1326 hL)))⟩

theorem polynomial_rings_le_lem_766 {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end AbelianHeightsNs546

open AbelianHeightsNs546 in
theorem abelian_heights_eq_lem_2828 : AbelianHeightsNs546 := by
  intro h_step_hyp_9402 h_step_hyp_5954 h_step_hyp_28120 s τ _ _ a X L ℓ m J p ω U hsa h_step_hyp_52708 h_step_hyp_38750 hm hX h_step_hyp_20072 hns
  simp only [IsMvpolyPolyNeZeroPred36, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_23870, h_step_hyp_35388⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', prop_fld_520, IsPolyCoeffNatDegLePred6, hcoeff, h_step_hyp_53964⟩ := h_step_hyp_9402 (Fin s) U p H h_ne_zero_hyp_280 hsub
    refine Or.inl fun hno => hno H' prop_fld_520 ⟨IsPolyCoeffNatDegLePred6.trans h_step_hyp_23870.1, fun b => ?_⟩ h_step_hyp_53964
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact h_step_hyp_23870.2 e
  · obtain ⟨ρ, hρ, het⟩ := h_step_hyp_20072
    obtain ⟨j, hj, H'', IsPolyCoeffNatDegLePred6, hnorm, h_step_hyp_53846⟩ := h_step_hyp_5954 (Fin s) τ p U ρ ω H het hsub h_step_hyp_35388
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, h_step_hyp_53846⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := h_step_hyp_28120 (Fin s ⊕ U) a ℓ m X J H hcard h_step_hyp_52708 hm hX h_step_hyp_23870
      refine ⟨IsPolyCoeffNatDegLePred6.trans (h_step_hyp_23870.1.trans (polynomial_rings_le_lem_1326 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (polynomial_rings_le_lem_766 h_step_hyp_23870.1 (mvpoly_poly_le_lem_124 ℓ))
    · rw [Function.update_of_ne hij]
      exact core_arithmetic_le_lem_6308 (hρ i) hXY hY h_step_hyp_38750

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
