import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212
import Proofs.WittSubspace.WittSubspaceNs1164WittSubspaceLe
import Proofs.ArtinGalois.WittSubspaceNs1164DiscrFinrankSqrt

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open NumberField

private theorem discr_abs_le_lem_36 (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(discr F : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  linarith [Real.log_nonneg (discr_abs_le_lem_36 F)]

private theorem log_le_of_sqrt_lem (d : ℕ) {A h : ℝ} (hA : 1 ≤ A)
    (hh : h ≤ Real.sqrt A * 2 ^ d + 2) : Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h_le_hyp_15132 : Real.sqrt A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hmax : max 1 h ≤ 2 ^ d * 4 * A := max_le (by nlinarith) (by nlinarith)
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at diff_on_diff_exists_lem_8
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  push_cast at diff_on_diff_exists_lem_8
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private theorem log_le_of_abs_lem_2 (d : ℕ) {c : ℤ} {H X : ℝ} (hH : 1 ≤ H)
    (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) (hX : Real.log H ≤ 2 * (d + 1) * X) (hX1 : 1 ≤ X) :
    Arithmetic2.artinGaloisDef c ≤ wittSubspaceDef_212 d * X := by
  have hmax : max 1 |(c : ℝ)| ≤ (2 * H) ^ d :=
    max_le (one_le_pow₀ (by linarith)) (by rwa [mul_pow, mul_comm])
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at diff_on_diff_exists_lem_8
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold Arithmetic2.artinGaloisDef wittSubspaceDef_212
  push_cast
  calc Real.log (max 1 |(c : ℝ)|) ≤ d * (X + 2 * (d + 1) * X) := diff_on_diff_exists_lem_8.trans (by gcongr; linarith)
    _ = d * (2 * d + 3) * X := by ring
    _ ≤ 16 * (d + 1) ^ 3 * X := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hd 3, sq_nonneg (d : ℝ)]) (by linarith)

theorem artin_galois_eq_lem_1814 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧
      Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  obtain ⟨θ, hgen, hθ⟩ := WittSubspaceNs1164.discr_finrank_sqrt_le_lem_10 F
  refine ⟨θ, hd ▸ (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hgen, ?_⟩
  rw [hd] at hθ
  exact log_le_of_sqrt_lem d (discr_abs_le_lem_36 F) hθ

theorem poly_lin_indep_eq_zero_of_finrank_log_lem (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (hd : Module.finrank ℚ F = d) (IsPolyCoeffNatDegLePred6 : (minpoly ℚ (θ : F)).natDegree = d)
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧
      ∀ i, Arithmetic2.artinGaloisDef (f.coeff i) ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have mvpoly_poly_coeff_eq_lem_106 : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h_nat_deg_eq_hyp_26 : (minpoly ℤ θ).natDegree = d := by
    rw [← IsPolyCoeffNatDegLePred6, mvpoly_poly_coeff_eq_lem_106, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      RingOfIntegers.minpoly_coe]
  have hli : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) (θ : F)
    rw [IsPolyCoeffNatDegLePred6] at h
    refine LinearIndependent.of_comp (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap ?_
    convert (LinearIndependent.iff_fractionRing ℤ ℚ).2 h using 1
    ext a
    simp
  refine ⟨minpoly ℤ θ, minpoly.monic (RingOfIntegers.isIntegral θ), h_nat_deg_eq_hyp_26, minpoly.aeval ℤ θ,
    hli, fun i => ?_⟩
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.coeff_map, hd, RingOfIntegers.minpoly_coe, max_comm] at hc
  refine log_le_of_abs_lem_2 d (le_max_left _ _) ?_ hθ (discr_abs_le_lem_18 F)
  have hc' : |((minpoly ℤ θ).coeff i : ℝ)| ≤ max 1 (house (θ : F)) ^ d * d.choose (d / 2) := by
    simpa [Int.norm_eq_abs, house] using hc
  refine hc'.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

end ExplicitBounds.MatrixLinearNs2016
