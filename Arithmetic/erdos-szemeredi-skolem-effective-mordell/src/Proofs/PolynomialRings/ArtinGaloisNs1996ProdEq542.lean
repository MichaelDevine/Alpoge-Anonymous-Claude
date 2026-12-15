module
public import Proofs.PolynomialRings.ArtinGaloisNs1996MvpolyPolySum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
open MvPolynomial

namespace PolynomialRingsNs1120

variable {ι B : Type} [Fintype ι] [Fintype B] [DecidableEq B]

theorem prod_eq_lem_542 {M : Type} [CommMonoid M] (β : ι → B) (f : B → M) (m : ι →₀ ℕ) :
    ∏ i, f (β i) ^ m i = ∏ b, f b ^ mvpolyPolySumDef_10 β b m := by
  rw [← Finset.prod_fiberwise Finset.univ β (fun i => f (β i) ^ m i)]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mvpolyPolySumDef_10, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

theorem sum_prod_eq_lem_122 {R K : Type} [CommRing R] [Field K] [Algebra R K] (o : B → ι)
    (k : B → ℕ) (z : ι → K) (m : ι →₀ ℕ) (c : R) :
    aeval z (monomial (m + ∑ b, k b • Finsupp.single (o b) 1) c) =
      algebraMap R K c * (∏ i, z i ^ m i) * ∏ b, z (o b) ^ k b := by
  have h : monomial (m + ∑ b, k b • Finsupp.single (o b) 1) c =
      monomial m c * ∏ b, X (o b) ^ k b := by
    rw [← mul_one c, ← monomial_mul, monomial_sum_one, mul_one]
    simp only [Finsupp.smul_single_one, X_pow_eq_monomial]
  rw [h, map_mul, map_prod, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [map_pow, aeval_X]

theorem deg_sum_eq_lem_2 (β : ι → B) (o : B → ι) (D : B → ℕ) (m : ι →₀ ℕ)
    (hD : ∀ b, mvpolyPolySumDef_10 β b m ≤ D b) :
    (m + ∑ b, (D b - mvpolyPolySumDef_10 β b m) • Finsupp.single (o b) 1).degree = ∑ b, D b := by
  rw [map_add, map_sum, Finsupp.degree_eq_sum m]
  simp only [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
  rw [← Finset.sum_fiberwise Finset.univ β (fun i => m i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Nat.add_sub_cancel' (hD b)

end PolynomialRingsNs1120

open PolynomialRingsNs1120 in
public theorem polynomial_rings_eq_lem_1266 : PolynomialRingsNs1120 := by
  intro ι B R K _ _ _ _ _ _ β o D P hβ hD
  refine ⟨fun y hy => ?_, fun κ y => ?_, ?_⟩
  · have hP := P.as_sum
    conv_rhs => rw [hP]
    rw [mvpolyPolyMvpolyDef_380, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [sum_prod_eq_lem_122, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have hQ : ∏ b, y (o b) ^ mvpolyPolySumDef_10 β b m ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hy b)
    have hE : (∏ b, y (o b) ^ (D b - mvpolyPolySumDef_10 β b m)) * ∏ b, y (o b) ^ mvpolyPolySumDef_10 β b m =
        ∏ b, y (o b) ^ D b := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (hD m hm b)]
    have log_height_le_lem_26 : ∏ i, (y i / y (o (β i))) ^ m i =
        (∏ i, y i ^ m i) / ∏ b, y (o b) ^ mvpolyPolySumDef_10 β b m := by
      simp only [div_pow, Finset.prod_div_distrib]
      rw [prod_eq_lem_542 β (fun b => y (o b)) m]
    rw [log_height_le_lem_26, ← hE]
    field_simp
  · rw [mvpolyPolyMvpolyDef_380, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [sum_prod_eq_lem_122, sum_prod_eq_lem_122]
    simp only [hβ, mul_pow, Finset.prod_mul_distrib]
    rw [prod_eq_lem_542 β κ m]
    have hK : (∏ b, κ b ^ mvpolyPolySumDef_10 β b m) * ∏ b, κ b ^ (D b - mvpolyPolySumDef_10 β b m) = ∏ b, κ b ^ D b := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.add_sub_cancel' (hD m hm b)]
    rw [← hK]
    ring
  · rw [mvpolyPolyMvpolyDef_380]
    exact IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ (deg_sum_eq_lem_2 β o D m (hD m hm))

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
