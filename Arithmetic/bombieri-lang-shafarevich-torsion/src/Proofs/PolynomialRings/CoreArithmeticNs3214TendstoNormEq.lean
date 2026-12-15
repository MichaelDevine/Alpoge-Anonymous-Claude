import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace MatrixLinearNs2844
variable {R ι : Type} [Ring R] [Fintype ι] {s f : ι → R} {t x : R}
theorem tendsto_norm_eq_lem_4 [Algebra ℂ R] (a : ∀ i j, s i * s j + s j * s i = 0) (c : ∀ i j, Commute (s i) (f j)) (k : ∀ i j, Commute (f i) (f j)) :
    (∑ i, s i * f i) * ∑ i, s i * f i = 0 := by
  refine smul_right_injective R (two_ne_zero (α := ℂ)) (((two_smul ℂ _).trans ?_).trans (smul_zero _).symm)
  rw [Finset.sum_mul_sum]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [(c j i).symm.mul_mul_mul_comm, (c i j).symm.mul_mul_mul_comm, (k j i).eq, ← add_mul, a, zero_mul]
theorem sum_iff_lem (a : ∀ i, Commute (s i) x) (b : ∀ i, Commute (f i) x) : Commute (∑ i, s i * f i) x := .sum_left _ _ _ fun i _ => (a i).mul_left (b i)
theorem matrix_linear_le_of_matrix_lem_2 (a : ∀ i, Commute (s i) x) : (∑ i, s i * f i) * x - x * ∑ i, s i * f i = ∑ i, s i * (f i * x - x * f i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_assoc, ← mul_assoc x, ← (a i).eq, mul_assoc]
theorem matrix_linear_eq_lem_6810 (a : ∀ i, Commute t (f i)) : (∑ i, s i * f i) * t + t * ∑ i, s i * f i = ∑ i, (s i * t + t * s i) * f i := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, mul_assoc, mul_assoc, mul_assoc, (a i).eq]
end MatrixLinearNs2844
open MatrixLinearNs2844

theorem polynomial_rings_eq_lem_4392 : CoreArithmeticNs134 → IsDerivEqZeroPred6 := by
  intro h n S _ _ M F ζ
  have L := h n S M
  refine ⟨⟨M.artin_galois_exists_lem_864 ζ, (L.mm ζ ζ).2.1, fun u v => ?_, (sum_iff_lem (fun _ => (L.em _ ζ).1) fun _ => (L.mm _ ζ).1).sub_left (sum_iff_lem (fun _ => (L.em _ ζ).1) fun i => (L.pm i ζ).2.1),
    (sum_iff_lem (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.2).sub_left (sum_iff_lem (fun _ => (L.em _ ζ).2.2.2) fun i => (L.pm i ζ).2.2.1),
    (sum_iff_lem (fun _ => (L.em _ ζ).2.2.1) fun i => (L.pm i ζ).2.1).add_left (sum_iff_lem (fun _ => (L.em _ ζ).2.2.1) fun _ => (L.mm _ ζ).1),
    (sum_iff_lem (fun _ => (L.em _ ζ).2.1) fun i => (L.pm i ζ).2.2.1).add_left (sum_iff_lem (fun _ => (L.em _ ζ).2.1) fun _ => (L.mm _ ζ).2.2), ?_, ?_,
    tendsto_norm_eq_lem_4 (fun _ _ => M.matrix_linear_le_lem_378.anti _ _) (fun _ _ => (L.em _ _).1) fun _ _ => (L.mm _ _).1,
    tendsto_norm_eq_lem_4 (fun _ _ => M.matrix_linear_le_lem_378.prop_fld_626 _ _) (fun _ _ => (L.em _ _).2.2.2) fun _ _ => (L.mm _ _).2.2⟩, ?_, ?_, fun i => ?_, fun u => ?_⟩
  · rw [ArtinGaloisNs80.A, ArtinGaloisNs80.A', LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.em _ _).1.eq]; exact (M.artin_galois_exists_lem_864 _ _ _).trans (M.matrix_linear_le_lem_378.adj _ _ _)
  · rw [ArtinGaloisNs80.P, add_mul, mul_add, (sum_iff_lem (fun _ => (L.em _ ζ).1) fun _ => (L.mm ζ _).2.1.symm).eq, add_sub_add_right_eq_sub, matrix_linear_le_of_matrix_lem_2 fun _ => (L.em _ ζ).1]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.pm i ζ).1]
  · rw [ArtinGaloisNs80.P', add_mul, mul_add, (sum_iff_lem (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.1).eq, add_sub_add_right_eq_sub, ← neg_sub, matrix_linear_le_of_matrix_lem_2 fun _ => (L.em _ ζ).2.2.2,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← (L.pm i ζ).2.2.2, ← mul_neg, neg_sub]
  · simp only [ArtinGaloisNs80.D, ArtinGaloisNs80.A, map_add, mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · simp only [ArtinGaloisNs80.D', ArtinGaloisNs80.A', map_add, L.add', mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · rw [ArtinGaloisNs80.D, ArtinGaloisNs80.A, sub_mul, mul_sub, ← add_sub_add_comm, matrix_linear_eq_lem_6810 fun _ => (L.em _ _).2.2.1, matrix_linear_eq_lem_6810 fun _ => (L.tensor_liouville_eq_lem _ _).2.2.2]
    simp [M.matrix_linear_le_lem_378.matrix_linear_le_lem_378]
  · rw [ArtinGaloisNs80.D, ArtinGaloisNs80.A, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sub, map_sum, map_sum]
    refine sub_eq_zero.2 ((Finset.sum_eq_zero fun i _ => M.prop_fld_1698 i _).trans (Finset.sum_eq_zero fun i _ => ?_).symm)
    rw [(L.tensor_liouville_eq_lem _ _).2.1.eq]
    simp [ArtinGaloisNs80.p', M.prop_fld_1312]

end SmoothHypersurfaces.CoreArithmeticNs3214
