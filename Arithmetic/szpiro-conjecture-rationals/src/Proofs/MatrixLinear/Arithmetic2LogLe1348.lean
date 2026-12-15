module
public import Proofs.MatrixLinear.Arithmetic2FinrankLogNat

@[expose] public section

noncomputable section
namespace Arithmetic2
open NumberField

theorem log_le_lem_1348 (d : ℕ) (X L : ℝ) (hX : 1 ≤ X) (hL : L ≤ 2 * (d + 1) * X) :
    (d : ℝ) * (Real.log 2 + L) ≤ ((primitiveElementConstant d : ℕ) : ℝ) * X := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc : ((primitiveElementConstant d : ℕ) : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
  rw [hc]
  have e1 : (d : ℝ) * (Real.log 2 + L) ≤ (d : ℝ) * (X + 2 * (d + 1) * X) := by
    apply mul_le_mul_of_nonneg_left _ hd; linarith
  have e2 : (d : ℝ) * (X + 2 * (d + 1) * X) = ((d : ℝ) * (1 + 2 * (d + 1))) * X := by ring
  have matrix_linear_eq_lem_9940 : (d : ℝ) * (1 + 2 * (d + 1)) ≤ 16 * ((d : ℝ) + 1) ^ 3 := by nlinarith
  have matrix_linear_eq_lem_662 : ((d : ℝ) * (1 + 2 * (d + 1))) * X ≤ 16 * ((d : ℝ) + 1) ^ 3 * X :=
    mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (by linarith)
  linarith

theorem log_le_of_abs_lem_18 (c : ℤ) (d : ℕ) (H : ℝ) (hH : 1 ≤ H) (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) :
    artinGaloisDef c ≤ (d : ℝ) * (Real.log 2 + Real.log H) := by
  unfold artinGaloisDef
  have hpos : (0 : ℝ) < 2 * H := by linarith
  have IsSumExistsPred28 : (1 : ℝ) ≤ (2 * H) ^ d := one_le_pow₀ (by linarith)
  have hm : max 1 |(c : ℝ)| ≤ (2 * H) ^ d := by
    rw [mul_pow]; apply max_le _ (by linarith)
    linarith [show (1:ℝ) ≤ 2 ^ d * H ^ d from by rw [← mul_pow]; exact IsSumExistsPred28]
  calc Real.log (max 1 |(c : ℝ)|) ≤ Real.log ((2 * H) ^ d) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hm
    _ = (d : ℝ) * (Real.log 2 + Real.log H) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]

theorem matrix_linear_eq_lem_6068 : PolyFinrankLinIndepStruct4 := by
  intro F _ _ d θ hd IsPolyCoeffNatDegLePred6 hH
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have mvpoly_poly_coeff_eq_lem_106 : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h_nat_deg_eq_hyp_26 : (minpoly ℤ (θ : F)).natDegree = d := by
    rw [← IsPolyCoeffNatDegLePred6, mvpoly_poly_coeff_eq_lem_106, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  refine ⟨minpoly ℤ (θ : F), minpoly.monic hint, h_nat_deg_eq_hyp_26, ?_, ?_, ?_⟩
  · rw [RingOfIntegers.minpoly_coe]; exact minpoly.aeval ℤ θ
  · have h1 := linearIndependent_pow (K := ℚ) (θ : F)
    rw [IsPolyCoeffNatDegLePred6] at h1
    have h2 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).2 h1
    refine LinearIndependent.of_comp ((algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap) ?_
    convert h2 using 1
    funext a
    simp
  · intro i
    have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
      (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
    rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.coeff_map, hd] at hc
    have hc' : |((minpoly ℤ (θ : F)).coeff i : ℝ)| ≤ (max 1 (house (θ : F))) ^ d * 2 ^ d := by
      have e : ‖(algebraMap ℤ ℚ) ((minpoly ℤ (θ : F)).coeff i)‖ = |((minpoly ℤ (θ : F)).coeff i : ℝ)| := by
        simp [Int.norm_eq_abs]
      rw [e, max_comm] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.choose_le_two_pow d (d / 2)
    have h_le_hyp_1782 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    exact (log_le_of_abs_lem_18 _ d _ h_le_hyp_1782 hc').trans
      (log_le_lem_1348 d (discrLogAbsDef_16 F) _ (discr_abs_le_lem_20 F) hH)

end Arithmetic2
