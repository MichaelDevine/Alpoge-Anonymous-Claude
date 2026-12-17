import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs4476

theorem sum_le_of_ennreal_finset_lem {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem sum_le_lem_466 {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have aux_sym_3668 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have aux_sym_8999 : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sum_le_of_ennreal_finset_lem _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem aux_lem_22938 {K : Type} [Field K] [Algebra aux_sym_7787 K] (X : Frame aux_sym_7787 K) :
    Transcendental aux_sym_7787 X.x := by
  show ¬IsAlgebraic aux_sym_7787 X.x
  intro halg
  have hint : IsIntegral aux_sym_7787 X.x := halg.isIntegral
  have aux_sym_8921 := IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one aux_sym_7787 X.x aux_sym_8921
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem poly_ring_hom_injective_of_complex_lem (σ : aux_sym_7787 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra aux_sym_7787 ℂ := σ.toAlgebra
  have : IsScalarTower ℚ aux_sym_7787 ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap aux_sym_7787 ℂ).comp (algebraMap ℚ aux_sym_7787))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := aux_sym_7787) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem aux_lem_13775 {K : Type} [Field K] [Algebra aux_sym_7787 K] (x : K) (hx : Transcendental aux_sym_7787 x)
    (σ : aux_sym_7787 →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : aux_sym_7787⟮x⟯ →+* ℂ,
      ∀ p : Polynomial aux_sym_7787, τ (Polynomial.aeval (AdjoinSimple.gen aux_sym_7787 x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (poly_ring_hom_injective_of_complex_lem σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : aux_sym_7787⟮x⟯ →+* RatFunc aux_sym_7787), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem sum_lem_9 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F aux_sym_7787]
    [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F aux_sym_7787 K]
    (X : Frame aux_sym_7787 K) (hadj : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : aux_sym_7787 →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial aux_sym_7787) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen aux_sym_7787 X.x) p =
      Algebra.trace aux_sym_7787⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : AuxNs43 K₀ (σ.comp (algebraMap F aux_sym_7787)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := aux_lem_22938 X
  obtain ⟨τ, hτ⟩ := aux_lem_13775 X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have aux_sym_8999 : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional aux_sym_7787⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace aux_sym_7787⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra aux_sym_7787⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero aux_sym_7787⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap aux_sym_7787 aux_sym_7787⟮X.x⟯).injective
  have : Algebra.IsIntegral aux_sym_7787⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable aux_sym_7787⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have h_step_12703 : ∀ (ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ) (r : Polynomial aux_sym_7787),
      ψ (algebraMap aux_sym_7787⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen aux_sym_7787 X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have h_step_12147 : ∀ (ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ) (r : Polynomial aux_sym_7787),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom aux_sym_7787 aux_sym_7787⟮X.x⟯ K)
      (AdjoinSimple.gen aux_sym_7787 X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, h_step_12703]
  have h_step_20513 : ∀ (ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ) (c : aux_sym_7787), ψ (algebraMap aux_sym_7787 K c) = σ c := by
    intro ψ c
    have h := h_step_12147 ψ (Polynomial.C c)
    simpa using h
  have h_step_40989 : ∀ ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := h_step_12147 ψ Polynomial.X
    simpa using h
  have aux_sym_6778 := trace_eq_sum_embeddings ℂ (K := aux_sym_7787⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at aux_sym_6778
  simp only [map_pow, map_mul, h_step_12147] at aux_sym_6778
  have h_step_40064 : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [aux_sym_6778, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have h_step_2030 : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [h_step_40064, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[aux_sym_7787⟮X.x⟯] ℂ) → {χ : AuxNs43 K₀ (σ.comp (algebraMap F aux_sym_7787)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F aux_sym_7787 K]
      exact h_step_20513 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact h_step_40989 ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : AuxNs43 K₀ (σ.comp (algebraMap F aux_sym_7787)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField aux_sym_7787 K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (h_step_20513 ψ₁ c).trans (h_step_20513 ψ₂ c).symm
    have hle : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [h_step_2030]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        sum_le_lem_466 (fun ψ : K →ₐ[aux_sym_7787⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end AuxNs4476

theorem AuxNs4476 : auxDef_13003 := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold integralRingHomComplexDef
  refine MeasureTheory.lintegral_mono_ae ?_
  have h_step_30039 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using h_step_30039)
  filter_upwards [hae] with T hT
  exact AuxNs4476.sum_lem_9 X hadj σ m i φ t q p hm hi ht hp T hT

end aux_sym_5167.AuxNs6225.Scheme
