module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Galois.GaloisIntermediateFieldNumberField34
public import Proofs.NumberField.NumberFieldIdealLocalization
public import Proofs.Galois.GaloisNumberFieldIdeal
public import Proofs.NumberField.NumberFieldIdealRingHom
public import Proofs.NumberField.NumberFieldIdealLt

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField

theorem aux_lem_33426 : galoisNumberFieldRingHomDef_6 := by
  intro F L _ _ _ _ _ l w aux_sym_2575 hl hdisc hw
  obtain ⟨P, h_step_26212, h_step_5122⟩ := lt_of_number_field_prime_lem_2 hl hdisc
  obtain ⟨a, h_step_42067⟩ := ring_hom_iff_of_galois_number_field_lem hl w hw aux_sym_2575 P h_step_26212
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have h_step_26621 : aux_sym_7900 P (π : F) = 1 := by
    simp [aux_sym_7900, hπ]
  have key := of_number_field_ring_hom_lem_16 a w P h_step_42067 (π : F)
  rw [h_step_26621, mul_one] at key
  have h_step_48818 := lt_of_number_field_lem_3 w
  have h_step_22107 : ¬ (auxDef_3039 (F := ℚ) w : ℤ) ∣ aux_sym_7900 w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < auxDef_3039 (F := ℚ) w := by exact_mod_cast h_step_48818
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (auxDef_3039 (F := ℚ) w : ℤ) * 1 =
          (auxDef_3039 (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : AuxNs3019.algHomComapDef_4 w v := rfl
  obtain ⟨σ, hσ, aux_sym_8036⟩ := AuxNs3019.alg_hom_ne_of_galois_lem hwv (a π) h_step_22107
  exact ⟨σ, a, hσ, fun h => aux_sym_8036 (RingHom.congr_fun h π)⟩

end AuxNs3019.AuxNs273
