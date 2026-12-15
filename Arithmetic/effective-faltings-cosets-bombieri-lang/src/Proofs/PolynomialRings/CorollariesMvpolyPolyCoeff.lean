module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

@[expose] public section

namespace Corollaries

open Finset

private theorem mvpoly_poly_coeff_eq_lem_192 : IsMvpolyPolyEqPred32 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have h_card_hyp_132 : cardDef_46 F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold cardDef_46
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, h_norm_lt_hyp_2, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [h_card_hyp_132, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem abs_eq_lem_1342 : IsPolynomialRingsEqPred138 := by
  intro core_arithmetic_exists_lem_630 n
  induction n with
  | zero => exact mvpoly_poly_coeff_eq_lem_192
  | succ n ih => exact core_arithmetic_exists_lem_630 n ih

end Corollaries
