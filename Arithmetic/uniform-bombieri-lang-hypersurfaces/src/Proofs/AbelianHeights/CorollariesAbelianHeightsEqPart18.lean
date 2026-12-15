module
public import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem abelian_heights_eq_lem_532 (hF : IsAbelianHeightsExistsPred152) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    matrixMatrixDef_236 W L z = matrixMatrixDef_236 W L w := by
  have hzw := core_arithmetic_eq_of_matrix_lem_88 hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (abelian_heights_iff_lem_158 hF hL _).2 h, add_zero] at hzw

theorem abs_eq_zero_lem_276 (hF : IsAbelianHeightsExistsPred152) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun matrixLinearDef_184 : Fin n × Fin n =>
    matrixMatrixDef_236 W L (((matrixLinearDef_184.1 : ℕ) : ℂ) * L.ω₁ / n + ((matrixLinearDef_184.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := surj_prop_lem_78 hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← abelian_heights_iff_lem_158 hF hL, ← nsmul_eq_mul]
    have mvpoly_poly_coeff_eq_lem_106 := map_nsmul (abelianHeightsDef_606 hF hL) n z
    exact mvpoly_poly_coeff_eq_lem_106.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have prop_fld_2238 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have polynomial_rings_eq_lem_496 := Int.emod_nonneg b hn'
  have polynomial_rings_lt_lem_106 := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply abelian_heights_eq_lem_532 hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg polynomial_rings_eq_lem_496]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end Corollaries
