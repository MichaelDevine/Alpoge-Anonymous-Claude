module
public import Proofs.CoreArithmetic.MatrixLinearNs2836ModelArtinGaloisNs38

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24

public theorem matrix_linear_eq_zero_lem_202 : IsMatrixPrimeExistsPred12 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ℓ hℓ
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a (x : K), 𝒟.field a (x ^ p) = 0 := fun a x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have h_step_hyp_48378 : ∀ b c c', 𝒟.red (ℓ b c) ^ p - 𝒟.red (ℓ b c') ^ p ∈ 𝒟.overlap c c' :=
    fun b c c' => by rw [← sub_pow_char]; exact pow_mem (hℓ b c c') p
  choose z hz using fun b => 𝒟.cech (fun c => 𝒟.red (ℓ b c) ^ p) (h_step_hyp_48378 b)
  have hχ : ∀ b, (fun b' => -𝒟.field b' (z b)) ∈ 𝒟.forms := fun b =>
    Submodule.mem_pi.2 fun b' _ c => by
      have h := 𝒟.schemes_curves_mem_lem_346 b' c (hz b c)
      rwa [map_sub, deriv_coeff_nat_deg_le_lem_6, zero_sub] at h
  refine ⟨fun b => ⟨_, hχ b⟩, fun D v d h_step_hyp_38314 hdmem hd => ?_⟩
  set t : Fin g → K := fun a => ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * z b with ht
  have h_eq_hyp_5496 : CoreArithmeticNs1076 p 𝒟.red (algebraMap R K 0) fun u =>
      𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.val_fld_3152 a u) ^ p := by
    have h := (core_arithmetic_eq_of_prime_lem_30 𝒟.red (d 𝒟.origin)).core_arithmetic_prop_lem_12 (CoreArithmeticNs1076.core_arithmetic_prop_lem_8 Finset.univ t
      (fun _ => 0) (fun a u => 𝒟.red (𝒟.val_fld_3152 a u) ^ p)
      fun a _ => core_arithmetic_eq_of_prime_lem_30 𝒟.red (𝒟.val_fld_3152 a))
    rwa [show (0 : K) - ∑ a, t a * 0 = algebraMap R K 0 by simp] at h
  have hrep : ∀ c u, 𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.val_fld_3152 a u) ^ p =
      𝒟.red (d c u) ^ p + ∑ a, ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p *
        (𝒟.red (ℓ b c) ^ p - z b) * 𝒟.red (𝒟.val_fld_3152 a u) ^ p := fun c u => by
    have h1 : 𝒟.red (d 𝒟.origin u) = 𝒟.red (d c u) + ∑ a, ∑ b,
        algebraMap R K (𝒟.base (v a b)) * 𝒟.red (ℓ b c) * 𝒟.red (𝒟.val_fld_3152 a u) := by
      rw [hd c u]
      simp [map_sum, Algebra.smul_def, 𝒟.artin_galois_eq_lem_5758, mul_assoc]
    rw [h1, add_pow_char, sum_pow_char]
    simp only [sum_pow_char, mul_pow, ht, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring_nf
  refine ⟨_, ⟨h_eq_hyp_5496, fun x => ?_, fun c u hu => ?_⟩, fun u b' => ?_⟩
  · simp [h_step_hyp_38314, 𝒟.artin_galois_eq_lem_5758, Fact.out (p := p.Prime) |>.ne_zero]
  · rw [hrep c u, mul_add, Finset.mul_sum]
    have hF : ∀ a, 𝒟.red (𝒟.val_fld_3152 a u) ∈ 𝒟.artin_galois_eq_lem_7100 c := fun a => by
      rw [← 𝒟.prop_fld_162]; exact 𝒟.prop_fld_2400 a c _ (𝒟.prop_fld_2044 c u hu)
    refine add_mem (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) _)
      (pow_mem (𝒟.prop_fld_2044 c _ (hdmem c u hu)) _)) (sum_mem fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [show ∀ w y q : K, 𝒟.pole c ^ n * (w * y * q) = w * (𝒟.pole c ^ n * y) * q by
      intros; ring]
    exact mul_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (hz b c))
      (pow_mem (hF a) _)
  · have h1 : ∀ a, 𝒟.field b' (t a) =
        ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * 𝒟.field b' (z b) := fun a => by
      simp only [ht, map_sum, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6, smul_eq_mul, mul_zero, add_zero]
    clear h_eq_hyp_5496 hrep h_step_hyp_48378 hℓ hz hdmem hd h_step_hyp_38314
    simp only [map_zero, zero_mul, zero_add, map_sub, map_sum, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6,
      smul_eq_mul, mul_zero, h1, 𝒟.prop_fld_162, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_pow, mul_neg,
      Finset.sum_neg_distrib, zero_sub, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
