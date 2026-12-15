import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.PolynomialRings.HyperbolicTransPart2
import Proofs.PolynomialRings.HyperbolicMvpolyPoly444Part2

noncomputable section

open MvPolynomial Finset

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs1408

theorem sum_le_lem_16 {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have h_step_hyp_63056 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have core_arithmetic_eq_lem_3242 : d - 1 = s + r := by omega
    rw [hs, core_arithmetic_eq_lem_3242, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def mvpolyPolySuppDef_64 (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem mvpoly_poly_norm_le_lem_2 (H : MvPolynomial κ k) : 0 ≤ mvpolyPolySuppDef_64 H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem supp_coeff_le_of_mvpoly_poly_lem_78 [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ mvpolyPolySuppDef_64 H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', mvpolyPolySuppDef_64, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have IsPolyCoeffNatDegLePred6 : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]

end PolynomialRingsNs1408

open PolynomialRingsNs1408 in
theorem polynomial_rings_eq_lem_3194 : IsCoreArithmeticEqPred1232 := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G IsConvexMeasureExistsPred82 hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.mvpoly_poly_sum_exists_lem_48
  set c : ℕ → ℝ := fun r => mvpolyPolySuppDef_64 (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (G j)) p
  set x : ℂ := abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have zmodDef_48 : mvpolyPolyDef_444 ξ t S = 0 := by
    have hcomp : ∀ r, mvpolyPolyDef_444 ξ t (aeval G (H r)) = aeval (fun j => mvpolyPolyDef_778 ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [mvpolyPolyDef_444]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_1280]
    exact heq
  have matrix_linear_exists_lem_288 : mvpolyPolyDef_1128 p S = 0 := IsConvexMeasureExistsPred82.polynomial_rings_eq_zero_of_mvpoly_poly_lem_40 zmodDef_48 hp
  have h_step_hyp_63074 : ∀ r, mvpolyPolyDef_1128 p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [mvpolyPolyDef_1128]
    · funext j
      exact polynomial_rings_eq_of_mvpoly_poly_lem_610 p (G j)
  have h_sum_mem_hyp_96 : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, h_step_hyp_63074, polynomial_rings_eq_of_mvpoly_poly_lem_610] using matrix_linear_exists_lem_288
  set ρ : ℝ := Real.sqrt (matrixNormSumDef y)
  have h_lt_hyp_894 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h_step_hyp_41780 : 0 ≤ matrixNormSumDef y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left h_sum_mem_hyp_96
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact supp_coeff_le_of_mvpoly_poly_lem_78 (hH r) y hy
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := sum_le_lem_16 hd c h_lt_hyp_894 (fun r => mvpoly_poly_norm_le_lem_2 _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * matrixNormSumDef y := by rw [mul_pow, Real.sq_sqrt h_step_hyp_41780]

end Arithmetic2.Hyperbolic
