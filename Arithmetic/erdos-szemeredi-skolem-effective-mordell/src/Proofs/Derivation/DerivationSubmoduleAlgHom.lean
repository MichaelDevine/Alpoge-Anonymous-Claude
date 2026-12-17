module
public import Proofs.Derivation.DerivationMatrixDet6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60

public theorem aux_sym_1687 : derivationMatrixAlgHomDef_6 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ℓ hℓ
  have aux_sym_5406 : ∀ a (x : K), 𝒟.field a (x ^ p) = 0 := fun a x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have h_step_42802 : ∀ b c c', 𝒟.red (ℓ b c) ^ p - 𝒟.red (ℓ b c') ^ p ∈ 𝒟.overlap c c' :=
    fun b c c' => by rw [← sub_pow_char]; exact pow_mem (hℓ b c c') p
  choose z hz using fun b => 𝒟.cech (fun c => 𝒟.red (ℓ b c) ^ p) (h_step_42802 b)
  have hχ : ∀ b, (fun b' => -𝒟.field b' (z b)) ∈ 𝒟.aux_sym_4531 := fun b =>
    Submodule.mem_pi.2 fun b' _ c => by
      have h := 𝒟.aux_mem_lem_2242 b' c (hz b c)
      rwa [map_sub, aux_sym_5406, zero_sub] at h
  refine ⟨fun b => ⟨_, hχ b⟩, fun D v d h_step_33835 hdmem hd => ?_⟩
  set t : Fin g → K := fun a => ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * z b with ht
  have h_step_31635 : AuxNs1965 p 𝒟.red (algebraMap R K 0) fun u =>
      𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.derivation_fld a u) ^ p := by
    have h := (of_derivation_ring_hom_lem_4 𝒟.red (d 𝒟.origin)).aux_sym_60 (AuxNs1965.aux_sym_39 Finset.univ t
      (fun _ => 0) (fun a u => 𝒟.red (𝒟.derivation_fld a u) ^ p)
      fun a _ => of_derivation_ring_hom_lem_4 𝒟.red (𝒟.derivation_fld a))
    rwa [show (0 : K) - ∑ a, t a * 0 = algebraMap R K 0 by simp] at h
  have hrep : ∀ c u, 𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.derivation_fld a u) ^ p =
      𝒟.red (d c u) ^ p + ∑ a, ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p *
        (𝒟.red (ℓ b c) ^ p - z b) * 𝒟.red (𝒟.derivation_fld a u) ^ p := fun c u => by
    have h1 : 𝒟.red (d 𝒟.origin u) = 𝒟.red (d c u) + ∑ a, ∑ b,
        algebraMap R K (𝒟.base (v a b)) * 𝒟.red (ℓ b c) * 𝒟.red (𝒟.derivation_fld a u) := by
      rw [hd c u]
      simp [map_sum, Algebra.smul_def, 𝒟.aux_sym_6228, mul_assoc]
    rw [h1, add_pow_char, sum_pow_char]
    simp only [sum_pow_char, mul_pow, ht, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring_nf
  refine ⟨_, ⟨h_step_31635, fun x => ?_, fun c u hu => ?_⟩, fun u b' => ?_⟩
  · simp [h_step_33835, 𝒟.aux_sym_6228, Fact.out (p := p.Prime) |>.ne_zero]
  · rw [hrep c u, mul_add, Finset.mul_sum]
    have hF : ∀ a, 𝒟.red (𝒟.derivation_fld a u) ∈ 𝒟.aux_sym_7565 c := fun a => by
      rw [← 𝒟.fld_181]; exact 𝒟.fld_2992 a c _ (𝒟.aux_sym_9511 c u hu)
    refine add_mem (mul_mem (pow_mem (𝒟.aux_sym_622 c) _)
      (pow_mem (𝒟.aux_sym_9511 c _ (hdmem c u hu)) _)) (sum_mem fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [show ∀ w y q : K, 𝒟.pole c ^ n * (w * y * q) = w * (𝒟.pole c ^ n * y) * q by
      intros; ring]
    exact mul_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (hz b c))
      (pow_mem (hF a) _)
  · have h1 : ∀ a, 𝒟.field b' (t a) =
        ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * 𝒟.field b' (z b) := fun a => by
      simp only [ht, map_sum, Derivation.leibniz, aux_sym_5406, smul_eq_mul, mul_zero, add_zero]
    clear h_step_31635 hrep h_step_42802 hℓ hz hdmem hd h_step_33835
    simp only [map_zero, zero_mul, zero_add, map_sub, map_sum, Derivation.leibniz, aux_sym_5406,
      smul_eq_mul, mul_zero, h1, 𝒟.fld_181, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_pow, mul_neg,
      Finset.sum_neg_distrib, zero_sub, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply]

end aux_sym_5167.aux_sym_6953.AuxNs6656
