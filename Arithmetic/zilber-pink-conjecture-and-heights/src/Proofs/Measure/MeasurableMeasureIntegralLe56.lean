module
public import Proofs.Measure.MeasurableMeasureMatrixEq10
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasureZmodPrime180
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasureIntegralLe52
public import Proofs.Measure.MeasurableMeasureIntegrable178
public import Proofs.Measure.MeasurableMeasureIntegralLe48

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem integral_zmod_le_of_measurable_lem_2 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) :
    ∃ η : aux_sym_3096 p W.M, η.AuxNs1207 ∧
      (∀ s : OnePoint (aux_sym_7932 p), aux_sym_34 (aux_sym_352 E₁ E₂) (η.aux_sym_347 s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) (zmodNnrealDef_14 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → AuxNs5949 n c → ∀ (v : OnePoint (ZMod p)) (L L' : aux_sym_1797 → ZMod (p ^ n)),
        AuxNs6901 E₁ E₂ v L L' →
        aux_decl_156 p n (a + c) C + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
            δ * (√(aux_decl_156 p n a a) + √(aux_decl_156 p n c c)) ≤
          aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L')) η) ∧
      (∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η) ∧
      (∀ B : aux_sym_788, -aux_sym_127 p n A - aux_sym_127 p n C - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) η) ∧
      η.aux_sym_92 ≤ ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (aux_sym_10603 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n)), (∀ v ∈ N, AuxNs6901 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) C +
            ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 (aux_sym_10603 v) m + ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p - N.card * δ ≤
        AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
          (fun v => zmodPrimeNnrealDef_6 S n (aux_sym_3718 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
            zmodPrimeNnrealDef_6 S n (aux_sym_2291 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := AuxNs2527.zmod_dist_le_of_measurable_lem S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := AuxNs2527.zmod_nnreal_le_of_measurable_lem S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hδ
  obtain ⟨δ₃, h_step_36189, H₃⟩ := AuxNs2527.le_of_measurable_zmod_lem_5 S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hδ
  obtain ⟨h_step_3025, h_step_45436, H₄⟩ := AuxNs2527.integral_zmod_le_of_measurable_lem S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hδ
  have aux_sym_5513 : 0 < min (min δ₁ δ₂) (min δ₃ h_step_3025) := lt_min (lt_min hδ₁ hδ₂) (lt_min h_step_36189 h_step_45436)
  obtain ⟨ι, hι, U, hU⟩ := AuxNs2527.exists_of_measurable_lem (p := p) hW aux_sym_5513 (AuxNs2527.nnrealIndicatorDef_7 p n A C ρ) (AuxNs2527.measurable_le_of_nnreal_lem hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ h_step_3025) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ h_step_3025) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ h_step_3025) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ h_step_3025) ≤ h_step_3025 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨AuxNs2527.zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂,
    AuxNs2527.of_measurable_zmod_lem_2 S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hU,
    AuxNs2527.of_measurable_zmod_lem_3 S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hU,
    H₁ _ aux_sym_5513 h1 ι U hU, H₂ _ aux_sym_5513 h2 ι U hU,
    AuxNs2527.le_of_measurable_zmod_lem_3 S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hU,
    H₃ _ aux_sym_5513 h3 ι U hU,
    AuxNs2527.integral_finset_le_of_measurable_lem S hW hN' hA hC hAC hE aux_sym_3718 aux_sym_2291 ρ haJ h_step_15598 hρ h_step_43467 h_step_49295 hU,
    H₄ _ aux_sym_5513 h4 ι U hU⟩

end aux_sym_9833.Cone
