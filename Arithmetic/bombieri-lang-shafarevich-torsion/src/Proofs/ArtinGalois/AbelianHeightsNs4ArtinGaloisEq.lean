import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.WittSubspace.AbelianHeightsNs252NormInfPlace

namespace CoreArithmeticNs2522.AbelianHeightsNs4

namespace ArtinGaloisNs3184

open CoreArithmeticNs1168.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem artin_galois_eq_lem_6688 : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem poly_finrank_le_lem : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, artin_galois_eq_lem_6688,
      neg_add_cancel]⟩

theorem finrank_le_lem_50 : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank poly_finrank_le_lem]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, artin_galois_eq_lem_6688, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem FinrankStruct98 (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have coreArithmeticDef_1016 : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := coreArithmeticDef_1016.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional poly_finrank_le_lem
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have artinGaloisDef_1418 : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← coreArithmeticDef_1016.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ finrank_le_lem_50
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, artinGaloisDef_1418⟩

theorem log_height_eq_lem_20 {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem log_height_le_of_finrank_lem_12 {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end ArtinGaloisNs3184

open ArtinGaloisNs3184 Module Height

theorem artin_galois_eq_lem_4358 : ArtinGaloisNs3184 := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := FinrankStruct98 i
  obtain ⟨κ, inf_place_fld_8, e⟩ := hy
  let z : WittSubspaceNs800 g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, inf_place_fld_8, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.log_height_exists_lem (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] AbelianSetting.Algebraic2 := IsAlgClosed.lift
  let F : AbelianSetting.Ground := φ.fieldRange
  let IsArtinGaloisLtPred82 : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := IsArtinGaloisLtPred82.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp IsArtinGaloisLtPred82.symm.toRingEquiv.toRingHom, fun c => IsArtinGaloisLtPred82 (y' c), κ', ?_, ?_, ?_⟩
  · change CoreArithmeticNs2522.matrixSumMatrixDef_10 Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← IsArtinGaloisLtPred82.toLinearEquiv.finrank_eq]
    omega
  · rw [log_height_eq_lem_20]
    refine hy'.trans ((log_height_le_of_finrank_lem_12 f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end CoreArithmeticNs2522.AbelianHeightsNs4
