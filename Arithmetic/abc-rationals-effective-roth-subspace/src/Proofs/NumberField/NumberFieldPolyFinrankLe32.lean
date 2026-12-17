import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.NumberField.NumberFieldPlaceFinrankLe77
import Proofs.NumberField.NumberFieldPolyMatrixEq13
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe54

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open NumberField aux_sym_4781.AuxNs6657 Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_4899 : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith [Real.log_nonneg h]

private theorem finrank_norm_le_lem_3 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← AuxNs6657.alg_hom_complex_eq_lem_20, ← AuxNs6657.finrank_alg_hom_eq_lem_7,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem coeff_le_lem_30 {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (aux_sym_2099 : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [aux_sym_2099, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem aeval_le_of_poly_coeff_lem (θ : F) (f : ℤ[X]) {d : ℕ} (aux_sym_8921 : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem le_of_log_lem_16 {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (aux_sym_5417 : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    aux_sym_5167.aux_sym_17 N ≤ 4 * (d + 1) ^ 3 * L := by
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le aux_sym_1538 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le aux_sym_1538 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have h_step_47213 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have h_step_42921 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_46102 : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left aux_sym_7560 (by positivity : (0 : ℝ) ≤ d)]
  calc aux_sym_5167.aux_sym_17 N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [h_step_47213]
        exact mul_le_mul_of_nonneg_left h_step_46102 (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem aux_lem_21336 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d)
    (aux_sym_5102 : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * aux_sym_5167.aux_sym_349.aux_sym_7133 F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      aux_sym_5167.aux_sym_17 Δ ≤ 4 * (d + 1) ^ 3 * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have aux_sym_4142 : 0 < d := hd ▸ Module.finrank_pos
  have h_step_36468 := AuxNs6657.lin_indep_lem_3 d θ hind
  have h_step_20863 : aeval (θ : F) f = 0 := by rw [← AuxNs6657.aeval_eq_lem_38, aux_sym_5102]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    AuxNs6657.poly_norm_eq_of_finrank_lem d (θ : F) h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 h_step_20863
  have h_step_5468 : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (AuxNs6657.finrankLinIndepDef d (θ : F) h_step_36468 hd aux_sym_4142).basis := by
    rw [AuxNs6657.norm_aeval_of_poly_lem d (θ : F) h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 h_step_20863, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    AuxNs6657.sum_eq_of_poly_finrank_lem d θ h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 aux_sym_5102 _ h_step_5468⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (AuxNs6657.finrankLinIndepDef d (θ : F) h_step_36468 hd aux_sym_4142).basis
    rw [← h_step_5468] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have h_step_6378 := aeval_le_of_poly_coeff_lem (θ : F) f aux_sym_8921 aux_sym_4142
      (coeff_le_lem_30 hd _ f (AuxNs6657.eq_of_poly_lem_143 d (θ : F) h_step_36468 f h_step_16576 aux_sym_8921 h_step_20863)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, AuxNs6657.aeval_eq_lem_38, hN]
    have hN' := finrank_norm_le_lem_3 (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, AuxNs6657.aeval_eq_lem_38, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) h_step_6378 _)
    have h_step_56076 : aux_sym_5167.aux_sym_17 ((-1) ^ (d * (d - 1) / 2) * N) = aux_sym_5167.aux_sym_17 N := by
      simp only [aux_sym_5167.aux_sym_17, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [h_step_56076]
    exact le_of_log_lem_16 aux_sym_4142 hH aux_le_lem_4899 hθ hN'

end aux_sym_4781.AuxNs4956
