module
public import Proofs.MvPolynomial.MvpolyPolyIdeal41
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs2710

theorem mvpoly_poly_eq_lem_44 (G : ℚ[X][X]) :
    MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X]) (auxDef_14113 G) = G := by
  unfold auxDef_14113
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom
    (MvPolynomial.X 1)
  have hC : ((MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) = Polynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h hC
  rw [h, hC]
  simp

theorem ne_zero_of_poly_lem_16 {G : ℚ[X][X]} (hG : G ≠ 0) : auxDef_14113 G ≠ 0 := by
  intro h
  apply hG
  rw [← mvpoly_poly_eq_lem_44 G, h, map_zero]

theorem mvpoly_eq_lem_69 : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end AuxNs2710

open AuxNs2710 in
theorem aux_lem_16642 : AuxNs2710 := by
  intro G hG
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_poly_lem_16 hG))
  rw [mvpoly_eq_lem_69] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {auxDef_14113 G}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

end aux_sym_5167.AuxNs6785.AuxStruct209
