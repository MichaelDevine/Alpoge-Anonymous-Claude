import Proofs.WittSubspace.PolynomialRingsNs100CalculusWittSubspace388
import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPolyEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs1664ConvexMeasureNs1494
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPoly892
import Proofs.PolynomialRings.PolynomialRingsNs1664MvpolyPolyDerivPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs1664HelpersLogHeightLe
import Proofs.AbelianHeights.PolynomialRingsNs1664LogHeightLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs100
open D E

section Heights
variable {F : Type} [Field F] [NumberField F]

private theorem log_height_le_lem_88 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_height_log_eq_zero_lem_2 : AbcStatement.ht (1 : F) = 0 := by
  rw [AbcStatement.ht, Height.logHeight₁_one, zero_div]

private theorem log_le_lem_392 (n : ℕ) : AbcStatement.ht (n : F) ≤ n := by
  have h := ConvexMeasureNs2232.log_abs_le_lem_2 (0 : F) n
  have h0 : AbcStatement.ht (0 : F) = 0 := by rw [AbcStatement.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem mvpoly_poly_supp_eq_zero_lem_36 {σ : Type} (c : F) : hP_2 (MvPolynomial.C c : MvPolynomial σ F) ≤ AbcStatement.ht c := by
  classical
  unfold hP_2
  by_cases hc : c = 0
  · subst hc
    simp [log_height_le_lem_88]
  · simp [MvPolynomial.support_C, hc]

private theorem abelian_heights_le_of_mvpoly_poly_lem_30 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_2 P :=
  Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

end Heights

theorem abelian_heights_ne_zero_lem_314 : D.IsMvpolyPolyExistsPred152 (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, hc⟩ := PolynomialRingsNs1664.polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hS.1 h_ne_zero_hyp_1506
  obtain ⟨j, hj, hR⟩ := PolynomialRingsNs1664.mvpoly_poly_deriv_lt_lem_2 hN hS hc
  have hH := PolynomialRingsNs1664.combinatorics_graph_le_of_mvpoly_poly_lem_42 (F := F) hS.1 hu core_arithmetic_eq_lem_15176
  have hA := abelian_heights_le_of_mvpoly_poly_lem_30 G
  set A := hP_2 G with h_step_hyp_60346
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with h_step_hyp_55996
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_le_hyp_5894 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_le_hyp_13352 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_le_hyp_8790 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨PolynomialRingsNs1664.IsSumEqZeroPred6 G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, PolynomialRingsNs1664.polynomial_rings_prop_of_mvpoly_poly_lem_720 hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      PolynomialRingsNs1664.irred_prop_of_mvpoly_poly_lem_14 hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [h_step_hyp_55996]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [h_step_hyp_55996]
      exact_mod_cast this
    have h3 := log_le_lem_392 (F := F) j
    have h4 : hP_2 (MvPolynomial.C ((j : F) ^ 2) : ArtinGaloisNs1316 F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (mvpoly_poly_supp_eq_zero_lem_36 _).trans ?_
      have := log_le_lem_392 (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [log_height_log_eq_zero_lem_2]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases PolynomialRingsNs1664.abelian_heights_eq_zero_of_mvpoly_poly_lem hS.1 hu core_arithmetic_eq_lem_15176 hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := log_height_le_lem_88 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + AbcStatement.ht t) ≤ 3 * Q * (1 + AbcStatement.ht t) := by
        gcongr
      have h_step_hyp_55370 : 0 ≤ Q * AbcStatement.ht t := mul_nonneg (by linarith) hT
      nlinarith

end Arithmetic2.PolynomialRingsNs100
