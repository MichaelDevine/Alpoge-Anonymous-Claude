import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs2028MvpolyPolyNorm
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs716CardNormLe

noncomputable section

open Polynomial

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs2414.PolynomialRingsNs2226

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs2414.CombinatoricsGraphNs716
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028

variable {n : ℕ} (Z : CombinatoricsGraphNs30 n)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1390 (ξ : Space2 n) (t : ℂ) :
    abelianHeightsDef_36 Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem mvpoly_poly_nat_deg_eq_lem_2 (ξ : Space2 n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem mvpoly_poly_nat_deg_eq_lem_8 (ξ : Space2 n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem mvpoly_poly_iff_lem_2 (ξ : Space2 n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ abelianHeightsDef_36 Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (mvpoly_poly_nat_deg_eq_lem_2 Z ξ).ne_zero, IsRoot.def, polynomial_rings_eq_of_mvpoly_poly_lem_1390]

theorem norm_exists_lem_148 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space2 n) (t : ℂ),
    abelianHeightsDef_36 Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => mvpoly_poly_norm_le_lem_10 (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := coeff_nat_deg_le_of_poly_lem_30 (mvpoly_poly_nat_deg_eq_lem_2 Z ξ) ((mvpoly_poly_iff_lem_2 Z ξ t).2 ht |> fun h =>
    (mem_roots (mvpoly_poly_nat_deg_eq_lem_2 Z ξ).ne_zero).1 h)
  rw [mvpoly_poly_nat_deg_eq_lem_8 Z ξ] at h1
  have h_le_hyp_2962 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem mvpoly_poly_norm_exists_lem_6 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space2 n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0 → abelianHeightsDef_36 Z.eqn (ξ, t) = 0 → abelianHeightsDef_36 Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨IsMvpolyPolyTotDegEqZeroPred2, Lr, hKr, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := norm_exists_lem_148 Z
  obtain ⟨a, b, hab⟩ := Z.artin_galois_eq_lem_1140
  obtain ⟨Cb, coreArithmeticDef_352, hb⟩ := mvpoly_poly_norm_exists_lem_10 b
  refine ⟨(|Cb| + 1) * (1 + IsMvpolyPolyTotDegEqZeroPred2) ^ coreArithmeticDef_352 * (2 * IsMvpolyPolyTotDegEqZeroPred2) ^ (Z.eqn.natDegree - 2),
    coreArithmeticDef_352 + Lr * coreArithmeticDef_352 + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' coeff_ne_zero_of_val_lem => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_step_hyp_27468 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ IsMvpolyPolyTotDegEqZeroPred2 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => witt_subspace_prop_of_mvpoly_poly_lem_138 ξ u ((mvpoly_poly_iff_lem_2 Z ξ u).1 hu)
  have diff_deriv_eq_lem_12 := deriv_nat_deg_norm_le_lem (mvpoly_poly_nat_deg_eq_lem_2 Z ξ) hR ((mvpoly_poly_iff_lem_2 Z ξ t).2 ht)
    ((mvpoly_poly_iff_lem_2 Z ξ t').2 ht') coeff_ne_zero_of_val_lem
  rw [mvpoly_poly_nat_deg_eq_lem_8 Z ξ] at diff_deriv_eq_lem_12
  have h_step_hyp_22856 : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1390]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + IsMvpolyPolyTotDegEqZeroPred2) * (1 + ‖ξ‖) ^ Lr := by
    have := witt_subspace_prop_of_mvpoly_poly_lem_138 ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ coreArithmeticDef_352 * ((1 + IsMvpolyPolyTotDegEqZeroPred2) * (1 + ‖ξ‖) ^ Lr) ^ coreArithmeticDef_352 := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t coreArithmeticDef_352) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← h_step_hyp_22856, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ coreArithmeticDef_352 * ((1 + IsMvpolyPolyTotDegEqZeroPred2) * (1 + ‖ξ‖) ^ Lr) ^ coreArithmeticDef_352) *
          (‖t - t'‖ * (2 * (IsMvpolyPolyTotDegEqZeroPred2 * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt diff_deriv_eq_lem_12 (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + IsMvpolyPolyTotDegEqZeroPred2) ^ coreArithmeticDef_352 * (2 * IsMvpolyPolyTotDegEqZeroPred2) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (coreArithmeticDef_352 + Lr * coreArithmeticDef_352 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + IsMvpolyPolyTotDegEqZeroPred2) ^ coreArithmeticDef_352 * (2 * IsMvpolyPolyTotDegEqZeroPred2) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (coreArithmeticDef_352 + Lr * coreArithmeticDef_352 + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem norm_exists_lem_126 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space2 n) (t s : ℂ),
    abelianHeightsDef_36 Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨IsMvpolyPolyTotDegEqZeroPred2, Lr, hKr, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := norm_exists_lem_148 Z
  refine ⟨(2 * IsMvpolyPolyTotDegEqZeroPred2 + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h_step_hyp_27468 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ IsMvpolyPolyTotDegEqZeroPred2 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => witt_subspace_prop_of_mvpoly_poly_lem_138 ξ u ((mvpoly_poly_iff_lem_2 Z ξ u).1 hu)
  have h := nat_deg_norm_le_lem_4 (mvpoly_poly_nat_deg_eq_lem_2 Z ξ) hR ((mvpoly_poly_iff_lem_2 Z ξ t).2 ht) s
  rw [mvpoly_poly_nat_deg_eq_lem_8 Z ξ, ← polynomial_rings_eq_of_mvpoly_poly_lem_1390] at h
  have hs : ‖s‖ + IsMvpolyPolyTotDegEqZeroPred2 * (1 + ‖ξ‖) ^ Lr ≤ (2 * IsMvpolyPolyTotDegEqZeroPred2 + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := witt_subspace_prop_of_mvpoly_poly_lem_138 ξ t ht
    nlinarith
  calc ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + IsMvpolyPolyTotDegEqZeroPred2 * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * IsMvpolyPolyTotDegEqZeroPred2 + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * IsMvpolyPolyTotDegEqZeroPred2 + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem norm_exists_of_nat_deg_lem_2 (ξ : Space2 n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖abelianHeightsDef_36 Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, abelianHeightsDef_36 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1390, ← mvpoly_poly_nat_deg_eq_lem_8 Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := norm_exists_of_nat_deg_lem_6 (mvpoly_poly_nat_deg_eq_lem_2 Z ξ) hρ hs
  exact ⟨t, (mvpoly_poly_iff_lem_2 Z ξ t).1 ht, hst⟩

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs2414.PolynomialRingsNs2226
