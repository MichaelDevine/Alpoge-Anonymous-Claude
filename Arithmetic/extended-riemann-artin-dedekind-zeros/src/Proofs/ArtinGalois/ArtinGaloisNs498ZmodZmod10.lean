module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.CombinatoricsGraphNs94BlockCardAbsLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmodZmodDef_10 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (∀ (p : R.supp) (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin ArtinGaloisNs846.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b),
          R.S k ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ ArtinGaloisNs846.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro ArtinGaloisNs846 R hx
  exact ⟨fun p b τ u => CombinatoricsGraphNs94.log_sum_le_of_exp_abs_lem R hx p b τ u,
    fun p hp b τ u => CombinatoricsGraphNs94.log_sum_le_of_exp_abs_lem_2 R hx p hp b τ u⟩

end ArtinDedekindLSeries.ArtinGaloisNs498
