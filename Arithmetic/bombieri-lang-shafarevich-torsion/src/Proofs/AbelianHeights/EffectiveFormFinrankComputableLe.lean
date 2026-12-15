import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs34
import Proofs.AbelianHeights.MatrixLinearNs1474AbelianHeightsEq
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces.EffectiveForm

theorem finrank_computable_le_lem : IsComputableEqPred14 → IsMvpolyPolyEqPred100 → PolynomialRingsNs34 → LogHeightFinrankExpStruct → IsMvpolyPolyPrimeSpectrumExistsPred → IsMvpolyPolyPrimeSpectrumExistsPred2 := by
  classical
  rintro coreArithmeticDef_926 artin_galois_le_lem_2234 ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((coreArithmeticDef_926 _ _).2 ((coreArithmeticDef_926 _ _).2 cG ((coreArithmeticDef_926 (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ cond_2 S := MatrixLinearNs1474.matrix_linear_le_lem_14 S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * cond_2 S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs1474.abelian_heights_eq_lem_8 (fun F => F.IsHomogeneous d ∧ IsSmoothForm F)
    (fun F => MatrixLinearNs1474.sum_eq_lem_20 d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (MatrixLinearNs1474.card_le_of_mvpoly_poly_lem_20 n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at matrix_linear_le_lem_2088
    exact Nat.cast_le.2 matrix_linear_le_lem_2088
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := matrix_linear_lt_lem_352 F ⟨h1, h2⟩
  have e1 := MatrixLinearNs1474.abelian_heights_eq_of_mvpoly_poly_lem_90 ((artin_galois_le_lem_2234 n K _).2.2.1 _ d (h3.map _)) ((artin_galois_le_lem_2234 n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (artin_galois_le_lem_2234 n K _).2.1, e1, (artin_galois_le_lem_2234 n K _).2.1, (g F).mul_inv, (artin_galois_le_lem_2234 n K _).1]
  have tac_step_4 : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), IsSmoothForm P →
        ArtinGaloisNs3078 (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v core_arithmetic_eq_lem_15176 P hP => by
    obtain ⟨f, hf⟩ := MatrixLinearNs1474.mvpolyPolyDef_6 _ v core_arithmetic_eq_lem_15176
    exact ⟨map f P, by rw [map_map, hf], ((artin_galois_le_lem_2234 n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v core_arithmetic_eq_lem_15176 => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (tac_step_4 v core_arithmetic_eq_lem_15176 F₀ h4) (by
    rw [e2]
    exact tac_step_4 v core_arithmetic_eq_lem_15176 F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := MatrixLinearNs1474.abelian_heights_eq_of_inj_lem_8 _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨MatrixLinearNs1474.artin_galois_eq_lem_84 _ _ fun v core_arithmetic_eq_lem_15176 => (en v core_arithmetic_eq_lem_15176 i j).1, MatrixLinearNs1474.artin_galois_eq_lem_84 _ _ fun v core_arithmetic_eq_lem_15176 => (en v core_arithmetic_eq_lem_15176 i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((artin_galois_le_lem_2234 n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end SmoothHypersurfaces.EffectiveForm
