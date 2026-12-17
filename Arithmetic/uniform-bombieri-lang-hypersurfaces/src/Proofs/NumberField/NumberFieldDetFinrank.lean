module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq14
public import Proofs.Weierstrass.WeierstrassGaloisNumberField9
public import Proofs.NumberField.NumberFieldPlaceFinrankIff7
public import Proofs.NumberField.NumberFieldLog9
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module
open scoped Classical

theorem aux_lem_9479 : auxDef_3470 := by
  intro h_step_14446 L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo aux_sym_5944
  obtain ⟨N, A, r, b, β, n, m, R, hR, h_step_46242⟩ := h_step_14446 p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, h_step_13970, hΔ, h_step_24634, h_step_13602, hκ',
    h_step_828, hρ, h_step_22640, hH, h_step_2868, hle, h_step_39651⟩ := weierstrass_galois_ne_zero_of_prime_lem_2 ι hp τ j ξ hτ hR h_step_46242 ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨h_step_9445, hsize⟩ := ring_hom_alg_hom_le_of_weierstrass_lem ι hp τ j ξ hτ hζ h_step_13970 hΔ P h_step_24634 γ₀ h_step_13602 κ' hκ' h_step_828 hR
    ψ rfl e hle H hH h_step_2868 h_step_39651 ρ hρ h_step_22640 Z g aux_sym_5944
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if algHomComapDef_4 w' w then g w * auxDef_3039 (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (aux_sym_5944 w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have h_step_50015 := aux_lem_15430 M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) h_step_22640 hS0 h_step_9445 hsize
  rw [alg_hom_eq_of_number_field_lem_2, alg_hom_eq_of_number_field_lem_2] at h_step_50015
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← finrank_ideal_eq_of_number_field_lem_4 (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact h_step_50015
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end AuxNs3019.AuxNs273
