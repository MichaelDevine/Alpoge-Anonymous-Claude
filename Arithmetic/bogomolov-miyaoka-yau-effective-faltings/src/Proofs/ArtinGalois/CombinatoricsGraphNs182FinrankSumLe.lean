module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.ArtinGalois.PolynomialRingsNs1982FinrankProdExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs182CoreArithmetic1096
public import Proofs.PolynomialRings.CombinatoricsGraphNs182MvpolyPolyCoeff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs182ArtinGaloisLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs182IdealDerivMem

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CombinatoricsGraphNs182
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm

theorem finrank_sum_le_of_prime_spectrum_ideal_lem_2 {g : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E)
    (hV : PolynomialRingsNs2214 g V) :
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)),
      finrank F (IntermediateField.adjoin F (V : Set E)) ≤ (g + 1) ^ g ∧
      ∃ c : ℕ, c ≤ ((g + 1) ^ g) ^ 2 * g ∧
        Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
          ((finrank ℚ (IntermediateField.adjoin F (V : Set E)) *
            coreArithmeticDef_1096 (finrank ℚ (IntermediateField.adjoin F (V : Set E))) c g : ℕ) : ℝ) +
          finrank F (IntermediateField.adjoin F (V : Set E)) * Real.log |(discr F : ℝ)| := by
  classical
  set K := IntermediateField.adjoin F (V : Set E) with hK
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ t ∈ V, ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ i, |p.coeff i| ≤ 2 ^ g) ∧
      aeval t p = 0 := by
    intro t ht
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := hV.2 t ht
    obtain ⟨p, hp0, hpd, hpc, hpe⟩ := mvpoly_poly_coeff_ne_zero_lem_38 h_ne_zero_hyp_280 h_step_hyp_60686
    exact ⟨p, hp0, hpd, hpc, by rw [← hpe E t]; exact h_step_hyp_24646⟩
  have hint : ∀ t ∈ V, IsIntegral F t := fun t ht => by
    obtain ⟨p, hp0, -, -, hpz⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 t ht
    exact IsAlgebraic.isIntegral ⟨p.map (algebraMap ℤ F),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 hp0, by rw [aeval_map_algebraMap]; exact hpz⟩
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin fun t ht => hint t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have h_step_hyp_60782 : NumberField K := ⟨⟩
  set k := V.card with hk
  let e : Fin k ≃ V := V.equivFin.symm
  choose p hp0 hpd hpc hpz using fun i : Fin k => matrix_linear_eq_of_mvpoly_poly_lem_444 (e i) (e i).2
  have h_step_hyp_43114 : ∀ i, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval (e i : E) q = 0 := fun i =>
    ⟨(p i).map (algebraMap ℤ F), (Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 (hp0 i),
      natDegree_map_le.trans (hpd i), by rw [aeval_map_algebraMap]; exact hpz i⟩
  obtain ⟨F', hF', h_step_hyp_53798, h_step_hyp_29088⟩ :=
    PolynomialRingsNs1982.finrank_prod_exists_of_poly_nat_deg_lem_2 (F := F) (E := E) (fun i => (e i : E)) (fun _ => g) h_step_hyp_43114
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  have hle : K ≤ F' := IntermediateField.adjoin_le_iff.2 fun t ht => by
    simpa using h_step_hyp_53798 (e.symm ⟨t, ht⟩)
  have hm : finrank F K ≤ (g + 1) ^ g := by
    refine (IntermediateField.finrank_le_of_le_right hle).trans (h_step_hyp_29088.trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ g) k).trans (Nat.pow_le_pow_right (Nat.succ_pos g) hV.1)
  refine ⟨h_step_hyp_60782, hm, ?_⟩
  let schemesCurvesDef_850 : Fin k → K := fun i => ⟨e i, IntermediateField.subset_adjoin F _ (Finset.mem_coe.2 (e i).2)⟩
  have h_step_hyp_55116 : ∀ i, aeval (schemesCurvesDef_850 i) (p i) = 0 := fun i => by
    have h := aeval_algHom_apply (K.val.restrictScalars ℤ) (schemesCurvesDef_850 i) (p i)
    rw [AlgHom.coe_restrictScalars', show K.val (schemesCurvesDef_850 i) = e i from rfl, hpz i] at h
    simpa using h.symm
  let u : Fin k → K := fun i => ((p i).leadingCoeff : K) * schemesCurvesDef_850 i
  have hui : ∀ i, IsIntegral ℤ (u i) := fun i => by
    have h := isIntegral_leadingCoeff_smul (p i) (schemesCurvesDef_850 i) (h_step_hyp_55116 i)
    rwa [zsmul_eq_mul] at h
  have hu : ∀ (A : Type) [Field A] [Algebra F A] (φ ψ : K →ₐ[F] A),
      (∀ i, φ (u i) = ψ (u i)) → φ = ψ := by
    intro A _ _ φ ψ h
    have : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
    refine IntermediateField.adjoin_algHom_ext F fun t ht => ?_
    set i := e.symm ⟨t, Finset.mem_coe.1 ht⟩
    have hti : schemesCurvesDef_850 i = ⟨t, IntermediateField.subset_adjoin F _ ht⟩ := Subtype.ext (by simp [schemesCurvesDef_850, i])
    have h1 := h i
    simp only [u, map_mul, map_intCast] at h1
    have hA : (((p i).leadingCoeff : ℤ) : A) ≠ 0 := Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (hp0 i))
    rw [← hti]
    exact mul_left_cancel₀ hA h1
  obtain ⟨c, hc, hprim⟩ := artin_galois_eq_lem_1814 u hu
  refine ⟨c, hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hV.1), ?_⟩
  set x : K := ∑ i : Fin k, (c : K) ^ (i : ℕ) * u i with hx
  have h_step_hyp_49822 : IsIntegral ℤ (c : K) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (c : ℤ))
  have h_step_hyp_19872 : IsIntegral ℤ x := IsIntegral.sum _ fun i _ => (h_step_hyp_49822.pow _).mul (hui i)
  set ArtinGaloisNs2372 : ℕ := (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) with h_le_hyp_1628
  have hB1 : (1 : ℝ) ≤ ArtinGaloisNs2372 := by
    have : 1 ≤ ArtinGaloisNs2372 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ ArtinGaloisNs2372 := by
    intro σ
    have h_step_hyp_52930 : ∀ i, ‖σ (u i)‖ ≤ 2 * 2 ^ g := fun i => by
      have hz : aeval (σ (schemesCurvesDef_850 i)) (p i) = 0 := by
        have h := (aeval_algHom_apply (σ.restrictScalars ℤ) (schemesCurvesDef_850 i) (p i)).symm
        rw [AlgHom.coe_restrictScalars', h_step_hyp_55116 i, map_zero] at h
        exact h.symm
      have h := norm_le_of_coeff_abs_lem_2 (hp0 i) (C := 2 ^ g) (fun j => by exact_mod_cast hpc i j) hz
      simpa [u, map_mul, map_intCast] using h
    have h_abs_hyp_36 : ∀ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ ≤ (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := by
      intro i
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : (c : ℝ) ^ (i : ℕ) ≤ (c + 1 : ℝ) ^ g :=
        (pow_le_pow_left₀ (Nat.cast_nonneg c) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)])
            (by have := i.2; have := hV.1; omega))
      exact mul_le_mul h1 (h_step_hyp_52930 i) (norm_nonneg _) (by positivity)
    calc ‖σ x‖ = ‖∑ i : Fin k, (c : ℂ) ^ (i : ℕ) * σ (u i)‖ := by
          simp [x, map_sum, map_mul, map_pow, map_natCast]
      _ ≤ ∑ i : Fin k, ‖(c : ℂ) ^ (i : ℕ) * σ (u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (c + 1 : ℝ) ^ g * (2 * 2 ^ g) := Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
      _ = k * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ ≤ (g + 1) * ((c + 1 : ℝ) ^ g * (2 * 2 ^ g)) := by
          gcongr
          have : (k : ℝ) ≤ g := by exact_mod_cast hV.1
          linarith
      _ = ArtinGaloisNs2372 := by rw [h_le_hyp_1628]; push_cast; ring
  have hdisc := discr_sum_le_lem (F := F) (⟨x, h_step_hyp_19872⟩ : 𝓞 K) hprim hB1 hB
  set N := finrank ℚ K
  have hDF : (1 : ℝ) ≤ (discr F).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have h_ne_zero_hyp_1494 : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero K)
  have h_le_hyp_1950 : 0 < N := Module.finrank_pos
  have zmodDef_48 : ((coreArithmeticDef_1096 N c g : ℕ) : ℝ) = (N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N := by
    simp only [coreArithmeticDef_1096, h_le_hyp_1628]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N := by
    have : 1 ≤ coreArithmeticDef_1096 N c g := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_hyp_1950.ne') (by positivity)) (pow_ne_zero _ (by positivity)))
    rw [← zmodDef_48]; exact_mod_cast this
  have h_abs_hyp_138 : |(discr K : ℝ)| = ((discr K).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h_abs_hyp_18 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h_log_hyp_282 : Real.log ((discr K).natAbs : ℝ) ≤
      N * Real.log ((N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N) + finrank F K * Real.log ((discr F).natAbs : ℝ) := by
    calc Real.log ((discr K).natAbs : ℝ)
        ≤ Real.log (((N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N) ^ N * ((discr F).natAbs : ℝ) ^ finrank F K) :=
          Real.log_le_log h_ne_zero_hyp_1494 hdisc
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_le_hyp_3986 : Real.log ((N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N) ≤ (N : ℝ) ^ 2 * 2 ^ N * (ArtinGaloisNs2372 : ℝ) ^ N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [h_abs_hyp_138, h_abs_hyp_18]
  push_cast
  rw [zmodDef_48]
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end Corollaries.LogCotangent.CombinatoricsGraphNs182
