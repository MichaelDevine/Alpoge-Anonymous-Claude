module

public import Proofs.ArtinGalois.QuantitativeCombinatoricsGraphNs232

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2984

theorem mvpoly_poly_nat_deg_iff_lem_4 : ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {((θ : 𝓞 L) : L)} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) α
    (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  refine ⟨⟨m • α, hm⟩, ?_⟩
  have hy : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  have hq : (((m : ℤ) : ℚ)⁻¹ : ℚ) • (m • α) = α := by
    rw [Submonoid.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hy, one_smul]
  have h0 : m • α ∈ IntermediateField.adjoin ℚ {((⟨m • α, hm⟩ : 𝓞 L) : L)} :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have hmem : (((m : ℤ) : ℚ)⁻¹ : ℚ) • (m • α) ∈ IntermediateField.adjoin ℚ {((⟨m • α, hm⟩ : 𝓞 L) : L)} :=
    IntermediateField.smul_mem _ h0
  rw [hq] at hmem
  refine eq_top_iff.mpr ?_
  rw [← hα, IntermediateField.adjoin_simple_le_iff]
  exact hmem

theorem artin_galois_eq_lem_1996 {θ : L} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {τ τ' : L ≃ₐ[ℚ] L}
    (h : τ θ = τ' θ) : τ = τ' := by
  have hφ : ((τ : L →ₐ[ℚ] L).comp (IntermediateField.adjoin ℚ {θ}).val) =
      ((τ' : L →ₐ[ℚ] L).comp (IntermediateField.adjoin ℚ {θ}).val) := by
    refine IntermediateField.adjoin_algHom_ext ℚ ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
  simpa using congrArg (fun φ : IntermediateField.adjoin ℚ {θ} →ₐ[ℚ] L => φ ⟨x, hx⟩) hφ

theorem artin_galois_ne_lem_30 {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (core_arithmetic_eq_lem_15176 : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → ϖ ≠ (v : 𝓞 L)) :
    (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
    ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) := by
  refine ⟨fun τ τ' coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem (artin_galois_eq_lem_1996 hgen ?_), fun τ v h1 h3 heq => core_arithmetic_eq_lem_15176 v h1 h3 ?_⟩
  · exact congrArg (fun x : 𝓞 L => (x : L)) heq
  · calc ϖ = τ⁻¹ • (τ • ϖ) := (inv_smul_smul τ ϖ).symm
      _ = τ⁻¹ • (v : 𝓞 L) := by rw [heq]
      _ = (v : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) τ⁻¹) v

end ArtinGaloisNs2984

theorem prod_eq_zero_of_coeff_lem : ∃ ϖ : 𝓞 L, IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧
    (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
    ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) := by
  obtain ⟨θ, hθ⟩ := ArtinGaloisNs2984.mvpoly_poly_nat_deg_iff_lem_4 (L := L)
  by_cases h : ∃ v : ℤ, 1 ≤ v ∧ v ≤ 3 ∧ θ = (v : 𝓞 L)
  · obtain ⟨v₀, h1, h3, rfl⟩ := h
    have hc : (((v₀ + 3 : ℤ) : 𝓞 L) : L) = (((v₀ : ℤ) : 𝓞 L) : L) + algebraMap ℚ L 3 := by
      push_cast
      simp <;> first | rfl | exact map_ofNat (algebraMap (𝓞 L) L) 3 | norm_cast
    have hg : IntermediateField.adjoin ℚ {(((v₀ + 3 : ℤ) : 𝓞 L) : L)} = ⊤ := by
      rw [hc, IntermediateField.adjoin_simple_add_algebraMap]
      exact hθ
    refine ⟨((v₀ + 3 : ℤ) : 𝓞 L), hg, ArtinGaloisNs2984.artin_galois_ne_lem_30 hg ?_⟩
    intro v _ core_arithmetic_eq_lem_15176 heq
    have h' : ((v₀ + 3 : ℤ) : 𝓞 L) = ((v : ℤ) : 𝓞 L) := heq
    have := Int.cast_injective (α := 𝓞 L) h'
    omega
  · push_neg at h
    exact ⟨θ, hθ, ArtinGaloisNs2984.artin_galois_ne_lem_30 hθ (fun v h1 h3 heq => h v h1 h3 heq)⟩

end ArtinDedekindLSeries.ArtinGaloisNs38
