import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.NumberField.NumberFieldPlaceFinrankLe77
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe54

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open NumberField

private theorem aux_le_lem_7352 (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(discr F : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith [Real.log_nonneg (aux_le_lem_7352 F)]

private theorem log_le_of_sqrt_lem (d : ℕ) {A h : ℝ} (hA : 1 ≤ A)
    (hh : h ≤ Real.sqrt A * 2 ^ d + 2) : Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h_step_54948 : Real.sqrt A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hmax : max 1 h ≤ 2 ^ d * 4 * A := max_le (by nlinarith) (by nlinarith)
  have aux_sym_5417 := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at aux_sym_5417
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  push_cast at aux_sym_5417
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private theorem aux_le_lem_1096 (d : ℕ) {c : ℤ} {H X : ℝ} (hH : 1 ≤ H)
    (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) (hX : Real.log H ≤ 2 * (d + 1) * X) (hX1 : 1 ≤ X) :
    aux_sym_5167.aux_sym_17 c ≤ auxDef_2466 d * X := by
  have hmax : max 1 |(c : ℝ)| ≤ (2 * H) ^ d :=
    max_le (one_le_pow₀ (by linarith)) (by rwa [mul_pow, mul_comm])
  have aux_sym_5417 := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at aux_sym_5417
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold aux_sym_5167.aux_sym_17 auxDef_2466
  push_cast
  calc Real.log (max 1 |(c : ℝ)|) ≤ d * (X + 2 * (d + 1) * X) := aux_sym_5417.trans (by gcongr; linarith)
    _ = d * (2 * d + 3) * X := by ring
    _ ≤ 16 * (d + 1) ^ 3 * X := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hd 3, sq_nonneg (d : ℝ)]) (by linarith)

theorem aux_lem_5838 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧
      Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  obtain ⟨θ, hgen, hθ⟩ := AuxNs6657.intermediate_field_finrank_le_of_number_field_lem_5 F
  refine ⟨θ, hd ▸ (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hgen, ?_⟩
  rw [hd] at hθ
  exact log_le_of_sqrt_lem d (aux_le_lem_7352 F) hθ

theorem poly_lin_indep_eq_zero_of_number_field_lem (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (hd : Module.finrank ℚ F = d) (aux_sym_8921 : (minpoly ℚ (θ : F)).natDegree = d)
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧
      ∀ i, aux_sym_5167.aux_sym_17 (f.coeff i) ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have aux_sym_5060 : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h_step_27444 : (minpoly ℤ θ).natDegree = d := by
    rw [← aux_sym_8921, aux_sym_5060, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      RingOfIntegers.minpoly_coe]
  have hli : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) (θ : F)
    rw [aux_sym_8921] at h
    refine LinearIndependent.of_comp (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap ?_
    convert (LinearIndependent.iff_fractionRing ℤ ℚ).2 h using 1
    ext a
    simp
  refine ⟨minpoly ℤ θ, minpoly.monic (RingOfIntegers.isIntegral θ), h_step_27444, minpoly.aeval ℤ θ,
    hli, fun i => ?_⟩
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [aux_sym_5060, Polynomial.coeff_map, hd, RingOfIntegers.minpoly_coe, max_comm] at hc
  refine aux_le_lem_1096 d (le_max_left _ _) ?_ hθ (aux_le_lem_4573 F)
  have hc' : |((minpoly ℤ θ).coeff i : ℝ)| ≤ max 1 (house (θ : F)) ^ d * d.choose (d / 2) := by
    simpa [Int.norm_eq_abs, house] using hc
  refine hc'.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

end aux_sym_4781.AuxNs4956
