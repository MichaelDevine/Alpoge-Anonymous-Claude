module

public import Proofs.ArtinGalois.ArtinGaloisNs2904AbsEq14
public import Proofs.ArtinGalois.ArtinGaloisNs2904ArtinGalois2670
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2112 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : towerBound → Γ} {b : towerBound → Δ}
    {c : towerBound → Θ} (h : MatrixLinearNs1134 fun ω => (a ω, b ω, c ω)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 b a) c) := ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 h e.bijective
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem mono_lt_lem_2 {E : SchemesCurvesNs564 L} {m r : ℕ} {δ δ' : ℝ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1166 m r δ a) (hδ : δ ≤ δ') :
    E.ArtinGaloisNs1166 m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem artin_galois_le_lem_840 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b (F.IsCoreArithmeticPropPred2 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 F.polyMatrixProdDef) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinGaloisNs2904.abs_eq_lem_14 hH k
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs2904.matrix_linear_mem_lem hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_16092 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have hR₁ : E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k₁)⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) :=
    mono_lt_lem_2 hR (inv_anti₀ (pow_pos h_step_hyp_16092 _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 (le_max_left _ _)))
  have hR₂ : E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k₂)⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) :=
    mono_lt_lem_2 hR (inv_anti₀ (pow_pos h_step_hyp_16092 _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 (le_max_right _ _)))
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.V F.X.IsAbsLePred26) := artin_galois_prop_lem_2112 F.X.deriv_norm_eventually_lem
  obtain ⟨u', hp, h_eq_hyp_3362, hfix, h_witt_le_hyp⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) hU 1
  rw [one_smul] at h_eq_hyp_3362 hfix h_witt_le_hyp
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp h_eq_hyp_3362 hfix h_witt_le_hyp
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp h_eq_hyp_3362 hfix h_witt_le_hyp
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986

end
