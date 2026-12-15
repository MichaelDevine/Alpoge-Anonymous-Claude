import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.CoreArithmetic.CoreArithmeticNs3470CoreArithmeticNe

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs442.CoreArithmeticNs798

open CoreArithmeticNs442.CoreArithmeticNs3470

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F)

theorem coeff_sum_mem_lem_36 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (δ : Derivation k F F) (h_ne_zero_hyp_66 : δ z = 1) (h_le_hyp_14022 : ∀ w ∈ P.R, δ w ∈ P.R)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    (φ (f * δ g)).coeff (-1) =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have h_step_hyp_21172 : z ≠ 0 := core_arithmetic_ne_zero_lem_646 φ hz
  have h_mem_hyp_2100 : z ∈ P.R := (hR z).2 fun i hi => by
    rw [hz]
    exact HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨w, hw, h_step_hyp_46626⟩ := coeff_sum_exists_lem_6 P φ hz hR hg (2 * n + 1)
  have IsSumExistsPred28 : g = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) • z ^ ((j : ℤ) - n) + z ^ (n + 1) * w := by
    have h1 : g = z ^ (-(n : ℤ)) * (z ^ n * g) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ h_step_hyp_21172, neg_add_cancel, zpow_zero, one_mul]
    conv_lhs => rw [h1]
    rw [h_step_hyp_46626, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_eq_lem_100 φ hz, mul_smul_comm, ← zpow_natCast, ← zpow_add₀ h_step_hyp_21172,
        neg_add_eq_sub]
    · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ h_step_hyp_21172, ← zpow_natCast]
      congr 2
      push_cast
      ring
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℤ, δ (z ^ l) = (l : F) * z ^ (l - 1) := by
    intro l
    rw [Derivation.leibniz_zpow, h_ne_zero_hyp_66, smul_eq_mul, mul_one, zsmul_eq_mul]
  have h_abs_hyp_36 : ∀ (a : k) (l : ℤ), (φ (f * (a • ((l : F) * z ^ (l - 1))))).coeff (-1) =
      a * l * (φ f).coeff (-l) := by
    intro a l
    have h2 : f * (a • ((l : F) * z ^ (l - 1))) = (a * l) • (f * z ^ (l - 1)) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [h2, coeff_eq_lem_772, coeff_eq_lem_470 φ hz]
    congr 2
    ring
  have h_eq_hyp_310 : f * δ (z ^ (n + 1) * w) ∈ P.R := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, h_ne_zero_hyp_66, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    have h3 : f * (z ^ (n + 1) * δ w + w * ((↑(n + 1) : F) * z ^ n)) =
        z * (z ^ n * f) * δ w + (↑(n + 1) : F) * (z ^ n * f) * w := by ring
    rw [h3]
    exact add_mem (mul_mem (mul_mem h_mem_hyp_2100 hf) (h_le_hyp_14022 w hw))
      (mul_mem (mul_mem (natCast_mem _ _) hf) hw)
  have hlhs : (φ (f * δ g)).coeff (-1) = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) * (((j : ℤ) - n : ℤ) : k) * (φ f).coeff (-((j : ℤ) - n)) := by
    conv_lhs => rw [IsSumExistsPred28]
    rw [map_add, map_sum, mul_add, Finset.mul_sum, map_add, HahnSeries.coeff_add, map_sum,
      HahnSeries.coeff_sum, (hR _).1 h_eq_hyp_310 (-1) (by norm_num), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_smul, deriv_coeff_nat_deg_le_lem_6, h_abs_hyp_36]
  rw [hlhs, show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    ← Finset.sum_range_reflect, ← add_assoc, ← Finset.sum_add_distrib]
  have core_arithmetic_le_lem_1142 : (((n + 0 : ℕ) : ℤ) - n : ℤ) = 0 := by push_cast; ring
  rw [core_arithmetic_le_lem_1142, Int.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have core_arithmetic_eq_lem_4152 : t < n := Finset.mem_range.1 ht
  have e1 : (((n - 1 - t : ℕ) : ℤ) - n : ℤ) = -((t : ℤ) + 1) := by omega
  have e2 : (((n + (t + 1) : ℕ) : ℤ) - n : ℤ) = (t : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, neg_neg]
  push_cast
  ring

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs442.CoreArithmeticNs798
