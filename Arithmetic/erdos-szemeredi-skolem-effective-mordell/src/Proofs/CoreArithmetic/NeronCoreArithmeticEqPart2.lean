module
public import Proofs.ArtinGalois.NeronArtinGalois180
public import Proofs.CoreArithmetic.NeronCoreArithmeticStruct82

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open NumberField Module

public theorem core_arithmetic_eq_lem_23268 : CoreArithmeticNs2758 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have sumDef_264 : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.primeSpectrumCoeffDef L'' E'' = m.primeSpectrumCoeffDef L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      IsCompositum (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          IsCompositum (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact CoreArithmeticNs2758.schemes_curves_le_lem_68 (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have h_step_hyp_8128 : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      Eventually2 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m'.primeSpectrumCoeffDef L'' E''))) →
      Eventually2 K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (smoothMultipliers L'' (𝓞 L'') (m.primeSpectrumCoeffDef L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, h_step_hyp_33618, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [sumDef_264 L'' E'' h_step_hyp_33618] at this
    exact hPQ _ _ this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      Eventually2 K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m.primeSpectrumCoeffDef L'' E''))) →
      Eventually2 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers L'' (𝓞 L'') (m'.primeSpectrumCoeffDef L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := CoreArithmeticNs2758.CoreArithmeticStruct82 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : IsCompositum ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := CoreArithmeticNs2758.artin_galois_prop_lem_988 hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← sumDef_264 L'' E'' rfl] at this
    exact this
  have IsPolyCoeffNatDegLePred6 : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      IsSchemesCurvesPropPred32 m' s H ↔ IsSchemesCurvesPropPred32 m s H := by
    intro L'' _ _ s H
    have h_mem_hyp_368 : (∑ t : L →+* ℂ, Real.log (m'.IsCoeffNormSumEqPred t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.IsCoeffNormSumEqPred t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact CoreArithmeticNs2758.finrank_sum_eq_lem_12 fun t => Real.log (m.IsCoeffNormSumEqPred t).toReal / 2
    unfold IsSchemesCurvesPropPred32
    rw [h_mem_hyp_368]
  exact ⟨⟨fun h => h_step_hyp_8128 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => mvpoly_poly_ideal_exists_lem_42 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => h_step_hyp_8128 (fun _ _ _ s => IsSchemesCurvesPropPred32 m' s H) (fun _ _ _ s => IsSchemesCurvesPropPred32 m s H)
      (fun L'' _ _ s h => (IsPolyCoeffNatDegLePred6 L'' s H).1 h) h⟩

end Arithmetic2.AbelianHeights.Neron
