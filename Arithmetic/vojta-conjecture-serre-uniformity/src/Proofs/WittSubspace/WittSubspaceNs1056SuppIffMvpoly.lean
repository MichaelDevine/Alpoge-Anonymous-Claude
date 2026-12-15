import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs798

theorem supp_iff_of_mvpoly_poly_lem_14 {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def primeDef_144 (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) :
    mvpolyPolyDef_868 p K r m y = X (primeDef_144 r m y) ^ p ^ m := by
  simp only [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, primeDef_144, matrixLinearDef_134, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end WittSubspaceNs798

open WittSubspaceNs798 in
theorem inj_eq_lem_376 : WittSubspaceNs798 := by
  intro p _ K _ r m n y N Q hy hQ
  have core_arithmetic_eq_lem_15176 : Function.Injective fun j => primeDef_144 r m (y j) := fun i j h =>
    hy (congrArg (fun v : ConvexMeasureNs106 (matrixLinearDef_134 r m) => v.1.1) h)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j, mvpolyPolyDef_868 p K r m (y j) ^ N j = monomial (Finsupp.single (primeDef_144 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [witt_subspace_eq_of_prime_lem_28, ← pow_mul, X_pow_eq_monomial]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, mvpolyPolyDef_868 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (primeDef_144 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [deriv_coeff_nat_deg_le_lem_6, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, mvpoly_poly_tot_deg_le_lem_206, supp_iff_of_mvpoly_poly_lem_14]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, primeDef_144 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (core_arithmetic_eq_lem_15176 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, deriv_coeff_nat_deg_le_lem_6, supp_iff_of_mvpoly_poly_lem_14] at hj
    simpa using hj a ha (primeDef_144 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
