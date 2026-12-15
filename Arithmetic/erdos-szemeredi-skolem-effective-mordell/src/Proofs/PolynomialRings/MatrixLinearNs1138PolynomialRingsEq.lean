module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable [NumberField k]

theorem polynomial_rings_eq_lem_5910 (hD : AbelianHeightsStruct226) {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) : IsTranscendenceBasis k 𝒜.τ := by
  have h1 : AlgebraicIndependent ℚ 𝒜.τ := 𝒜.independent
  have hQ : IsTranscendenceBasis ℚ 𝒜.τ := by
    refine h1.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun f => ?_⟩
    by_contra hf
    have hind := (h1.option_iff_transcendental f).mpr hf
    obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := ((hD k V 𝒜.τ h1).1 f).choose_spec
    apply h_ne_zero_hyp_280
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [map_zero]
    apply hind
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact hH
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mp hQ

theorem inf_place_fin_place_eq_zero_lem {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) : (⊤ : IntermediateField k V.K).FG := by
  have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
      (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)
  have htop : IntermediateField.adjoin k (Set.range (𝒜.t 0)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      rw [show IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) = ⊤ from 𝒜.schemes_curves_ne_zero_lem_170]
      trivial
    exact hle hx
  exact IntermediateField.fg_def.mpr ⟨_, Set.finite_range _, htop⟩

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
