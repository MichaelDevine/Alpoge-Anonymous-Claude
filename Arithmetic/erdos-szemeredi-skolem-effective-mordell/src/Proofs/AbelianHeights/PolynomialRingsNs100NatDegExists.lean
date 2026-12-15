import Proofs.WittSubspace.PolynomialRingsNs100CalculusWittSubspace388
import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank
import Proofs.PolynomialRings.PolynomialRingsNs100MvpolyPolyEq
import Proofs.PolynomialRings.PolynomialRingsNs100HelpersMvpolyPolyDeriv

namespace Arithmetic2.PolynomialRingsNs100
open D Polynomial

private theorem nat_deg_exists_lem_10 {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem abelian_heights_ne_zero_lem_50 : D.IsMvpolyPolyNatDegExistsPred10 (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hf.ne_zero
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have IsPolyCoeffNatDegLePred6 : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, h_step_hyp_20038⟩ := nat_deg_exists_lem_10 core_arithmetic_eq_zero_lem_46
  refine ⟨abelianHeightsDef_452 f (a * N) N, 1, (j : F), 0, ⟨polynomial_rings_lt_lem_106, hN, abelian_heights_prop_lem_90 f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, mvpoly_poly_prop_of_nat_deg_lem hf hN1 IsPolyCoeffNatDegLePred6 haN, fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [tot_deg_eq_zero_of_deriv_nat_deg_lem hf hN1 IsPolyCoeffNatDegLePred6 h_step_hyp_20038 h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := abelian_heights_le_of_nat_deg_lem (N := N) hle hN1
    have hU : 0 ≤ hU_2 f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : AbcStatement.ht (1 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_one]
    have h0 : hP_2 (0 : ArtinGaloisNs1316 F) = 0 := by simp [hP_2]
    have hj' : AbcStatement.ht (j : F) ≤ m := by
      have h := Arithmetic2.D.ConvexMeasureNs2232.log_abs_le_lem_2 (0 : F) j
      rw [zero_add, show AbcStatement.ht (0 : F) = 0 by simp [AbcStatement.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [mvpoly_poly_eq_of_nat_deg_lem_22 hle, hst, sub_self]

end Arithmetic2.PolynomialRingsNs100
