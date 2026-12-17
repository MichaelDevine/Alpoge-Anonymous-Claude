module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem7

@[expose] public section

namespace AuxNs3019

open Module Polynomial IntermediateField

private lemma intermediate_field_poly_le_of_aeval_lem (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    {x : ℂ} {p : E[X]} (hp : p.Monic) (hx : aeval x p = 0) :
    ∃ E' : IntermediateField ℚ ℂ, E ≤ E' ∧ x ∈ E' ∧ FiniteDimensional ℚ E' ∧
      finrank ℚ E' ≤ p.natDegree * finrank ℚ E := by
  have hint : IsIntegral E x := ⟨p, hp, by rwa [← aeval_def]⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E⟮x⟯ := Module.Finite.trans E E⟮x⟯
  refine ⟨E⟮x⟯.restrictScalars ℚ, fun y hy ↦ ?_, ?_, hfin, ?_⟩
  · rw [mem_restrictScalars]
    exact IntermediateField.algebraMap_mem E⟮x⟯ (⟨y, hy⟩ : E)
  · rw [mem_restrictScalars]
    exact mem_adjoin_simple_self E x
  · change finrank ℚ E⟮x⟯ ≤ _
    have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing E E⟮x⟯
    rw [← Module.finrank_mul_finrank ℚ E E⟮x⟯, adjoin.finrank hint, mul_comm]
    gcongr
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp.ne_zero hx)

theorem intermediate_field_lem_22 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) {ω β₀ : ℂ}
    {t n : ℤ} (h_step_17356 : ω ^ 2 = t * ω - n) (hβ₀ : IsAlgebraic ℚ β₀)
    (h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (β₀ ^ 12) = β₀ ^ 12) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 24 * finrank ℚ F ∧
      (∀ x, σ x ∈ K) ∧ ω ∈ K ∧ β₀ ∈ K := by
  let φ := σ.toRatAlgHom
  let e := (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  let K₀ : IntermediateField ℚ ℂ := φ.fieldRange
  have hσ : ∀ x, σ x ∈ K₀ := fun x ↦ ⟨x, rfl⟩
  have : FiniteDimensional ℚ K₀ := LinearEquiv.finiteDimensional e
  have hK₀ : finrank ℚ K₀ = finrank ℚ F := e.finrank_eq.symm
  obtain ⟨K₁, aux_sym_3145, h_step_36926, h_step_5916, hK₁⟩ := intermediate_field_poly_le_of_aeval_lem K₀
    (p := X ^ 2 - C (t : K₀) * X + C (n : K₀)) (x := ω) (by monicity!)
    (by simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
        push_cast [IntermediateField.algebraMap_apply]
        linear_combination h_step_17356)
  have h_step_23302 : (X ^ 2 - C (t : K₀) * X + C (n : K₀)).natDegree = 2 := by compute_degree!
  rw [h_step_23302] at hK₁
  have : NumberField K₁ := ⟨⟩
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (mem_of_number_field_ring_hom_lem_3 (algebraMap K₁ ℂ)
    (hβ₀.pow 12) fun τ hτ ↦ by
      have hfix : ∀ y ∈ K₁, τ y = y := fun y hy ↦ by
        simpa using congrArg (fun g : K₁ →+* ℂ ↦ g ⟨y, hy⟩) hτ
      refine h12 τ (RingHom.ext fun x ↦ hfix _ (aux_sym_3145 (hσ x))) (hfix ω h_step_36926))
  obtain ⟨K, h1, h_step_23312, h_step_30404, hK⟩ := intermediate_field_poly_le_of_aeval_lem K₁
    (p := X ^ 12 - C c) (x := β₀) (monic_X_pow_sub_C c (by norm_num))
    (by simp [← hc])
  rw [natDegree_X_pow_sub_C] at hK
  refine ⟨K, h_step_30404, by omega, fun x ↦ h1 (aux_sym_3145 (hσ x)), h1 h_step_36926, h_step_23312⟩

end AuxNs3019
