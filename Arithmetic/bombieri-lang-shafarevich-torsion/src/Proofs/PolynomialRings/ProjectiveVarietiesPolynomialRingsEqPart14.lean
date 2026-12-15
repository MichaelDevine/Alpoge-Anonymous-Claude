import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs878Int

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_1034 : CoreArithmeticNs14 → IsArtinGaloisEqPred1440 → IsIdealExistsPred42 → IsFinrankCoeffExistsPred → IsFinrankCoeffValExistsPred := by
  intro o sum_exists_of_lin_indep_lem qs artin_galois_eq_lem_1714 s N n d a b r matrix_linear_eq_lem_4104
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_1714 s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.val_fld_1050 s N n d a b K F).1 hF).1 g
  obtain ⟨D, CoreArithmeticNs646, hD, norm_sum_eq_lem_28⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := CombinatoricsGraphNs878.norm_integral_eq_of_measurable_lem hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, CombinatoricsGraphNs878.size H1 hD hm, fun O hO => ?_⟩
  replace fa := fa O hO
  have finrankDef_12 := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, polyIdealPrimeDef, (o.sat N K _).2.1] at finrankDef_12
  obtain ⟨t, ht⟩ := qs N n d a b K O D (polyIdealPrimeDef d F) g matrix_linear_eq_lem_4104 (natCast_mem O D) finrankDef_12 (sum_exists_of_lin_indep_lem s N n d a b K O F fa) (e ▸ norm_sum_eq_lem_28 O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.matrixSumMatrixDef_20 s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.matrixSumMatrixDef_20 s N K F).2.2.2.1 d hF.matrix_linear_eq_zero_lem_420).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := CombinatoricsGraphNs878.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (CombinatoricsGraphNs878.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.matrixSumMatrixDef_20 s N K (matrixSumMatrixDef_20 g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => CombinatoricsGraphNs878.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.matrixSumMatrixDef_20 s N K _).2.2.2.1 d hF'.matrix_linear_eq_zero_lem_420).2.1, (o.matrixSumMatrixDef_20 s N K F).2.1, g.mul_inv, (o.matrixSumMatrixDef_20 s N K F).1, coeff_C_mul] at h3
  have h4 := CombinatoricsGraphNs878.matrix_linear_exists_of_poly_lem O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end ProjectiveVarieties
