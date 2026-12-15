import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs628

theorem sum_le_lem_172 {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem card_sum_le_of_abs_prod_lem {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sum_le_lem_172 _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem artin_galois_eq_lem_7170 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) :
    Transcendental ArtinGaloisStruct462 X.x := by
  show ¬IsAlgebraic ArtinGaloisStruct462 X.x
  intro halg
  have hint : IsIntegral ArtinGaloisStruct462 X.x := halg.isIntegral
  have IsPolyCoeffNatDegLePred6 := IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462 (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ArtinGaloisStruct462 X.x IsPolyCoeffNatDegLePred6
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem poly_inj_prop_lem (σ : ArtinGaloisStruct462 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra ArtinGaloisStruct462 ℂ := σ.toAlgebra
  have : IsScalarTower ℚ ArtinGaloisStruct462 ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap ArtinGaloisStruct462 ℂ).comp (algebraMap ℚ ArtinGaloisStruct462))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := ArtinGaloisStruct462) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem convex_measure_nonempty_lem_6 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (x : K) (hx : Transcendental ArtinGaloisStruct462 x)
    (σ : ArtinGaloisStruct462 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : ArtinGaloisStruct462⟮x⟯ →+* ℂ,
      ∀ p : Polynomial ArtinGaloisStruct462, τ (Polynomial.aeval (AdjoinSimple.gen ArtinGaloisStruct462 x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (poly_inj_prop_lem σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : ArtinGaloisStruct462⟮x⟯ →+* RatFunc ArtinGaloisStruct462), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem norm_sum_le_lem_2 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F ArtinGaloisStruct462]
    [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F ArtinGaloisStruct462 K]
    (X : Frame ArtinGaloisStruct462 K) (hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : ArtinGaloisStruct462 →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial ArtinGaloisStruct462) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) p =
      Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : AbelianHeightsNs2 K₀ (σ.comp (algebraMap F ArtinGaloisStruct462)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := artin_galois_eq_lem_7170 X
  obtain ⟨τ, hτ⟩ := convex_measure_nonempty_lem_6 X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional ArtinGaloisStruct462⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra ArtinGaloisStruct462⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero ArtinGaloisStruct462⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 ArtinGaloisStruct462⟮X.x⟯).injective
  have : Algebra.IsIntegral ArtinGaloisStruct462⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable ArtinGaloisStruct462⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have h_eq_hyp_2194 : ∀ (ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ) (r : Polynomial ArtinGaloisStruct462),
      ψ (algebraMap ArtinGaloisStruct462⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have h_step_hyp_13780 : ∀ (ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ) (r : Polynomial ArtinGaloisStruct462),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ArtinGaloisStruct462 ArtinGaloisStruct462⟮X.x⟯ K)
      (AdjoinSimple.gen ArtinGaloisStruct462 X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, h_eq_hyp_2194]
  have h_step_hyp_23174 : ∀ (ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ) (c : ArtinGaloisStruct462), ψ (algebraMap ArtinGaloisStruct462 K c) = σ c := by
    intro ψ c
    have h := h_step_hyp_13780 ψ (Polynomial.C c)
    simpa using h
  have h_step_hyp_46412 : ∀ ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := h_step_hyp_13780 ψ Polynomial.X
    simpa using h
  have matrix_linear_mem_lem_1702 := trace_eq_sum_embeddings ℂ (K := ArtinGaloisStruct462⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at matrix_linear_mem_lem_1702
  simp only [map_pow, map_mul, h_step_hyp_13780] at matrix_linear_mem_lem_1702
  have h_step_hyp_45388 : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [matrix_linear_mem_lem_1702, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have h_eq_hyp_322 : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [h_step_hyp_45388, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ) → {χ : AbelianHeightsNs2 K₀ (σ.comp (algebraMap F ArtinGaloisStruct462)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F ArtinGaloisStruct462 K]
      exact h_step_hyp_23174 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact h_step_hyp_46412 ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : AbelianHeightsNs2 K₀ (σ.comp (algebraMap F ArtinGaloisStruct462)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField ArtinGaloisStruct462 K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (h_step_hyp_23174 ψ₁ c).trans (h_step_hyp_23174 ψ₂ c).symm
    have hle : adjoin ArtinGaloisStruct462 (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [h_eq_hyp_322]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        card_sum_le_of_abs_prod_lem (fun ψ : K →ₐ[ArtinGaloisStruct462⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end SchemesCurvesNs628

theorem SchemesCurvesNs628 : IsSchemesCurvesEqPred362 := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold IsNormSumIntegralEqPred
  refine MeasureTheory.lintegral_mono_ae ?_
  have h_step_hyp_34084 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using h_step_hyp_34084)
  filter_upwards [hae] with T hT
  exact SchemesCurvesNs628.norm_sum_le_lem_2 X hadj σ m i φ t q p hm hi ht hp T hT

end Arithmetic2.Parshin.Scheme
