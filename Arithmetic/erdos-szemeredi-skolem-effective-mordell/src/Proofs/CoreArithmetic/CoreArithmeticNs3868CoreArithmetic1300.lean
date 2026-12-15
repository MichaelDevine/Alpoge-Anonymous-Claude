module
public import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLt
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open NumberField Module

theorem core_arithmetic_prop_lem_1300 {C C' : ℕ → ℕ → ℕ → ℕ} (h : IsPrimeSpectrumIdealNormIdealLePred6 C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : IsPrimeSpectrumIdealNormIdealLePred6 C' := by
  intro g n d K _ A hd hg mvpoly_poly_log_height_exists_lem_14 S hS m hm
  refine (h g n d K A hd hg mvpoly_poly_log_height_exists_lem_14 S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def coreArithmeticDef_2796 (r x : ℕ) : ℕ := ack r (x + 5)

def IsCoreArithmeticLePred474 : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ coreArithmeticDef_2796 r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ coreArithmeticDef_2796 r (g + n + M + d)) → (∀ g, L₁ g ≤ coreArithmeticDef_2796 r g) →
    (∀ g, L₂ g ≤ coreArithmeticDef_2796 r g) → (∀ g, R g ≤ coreArithmeticDef_2796 r g) →
    (∀ g M, N g M ≤ coreArithmeticDef_2796 r (g + M)) → (∀ g M, δ g M ≤ coreArithmeticDef_2796 r (g + M)) →
    (∀ g M, 1 ≤ b g M * coreArithmeticDef_2796 r (g + M)) → ∀ g n d,
      artinGaloisDef_528 (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 N δ b g M d⌉₊) artinGaloisDef_1314
        logDef_76 g n d ≤ ack 40 (g + n + d + 5)

theorem core_arithmetic_prop_lem_1574 (hA : IsCoreArithmeticLePred474) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁) (hP : IsArtinGaloisLtPred34 L₁ N) (hT : IsCoreArithmeticLtPred30 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred18 g M hM)
    (hD : IsArtinGaloisEqPred686) (hb : IsMatrixLtPred26) (hgen : IsMatrixLtPred40)
    (h_step_hyp_10650 : MatrixDetStruct26) (hr : r ≤ 26) (h_le_hyp_14996 : ∀ g n, M₁ g n ≤ coreArithmeticDef_2796 r (g + n))
    (h_le_hyp_1272 : ∀ g n M d, C₁ g n M d ≤ coreArithmeticDef_2796 r (g + n + M + d))
    (h_le_hyp_8898 : ∀ g, L₁ g ≤ coreArithmeticDef_2796 r g) (h_le_hyp_11996 : ∀ g, L₂ g ≤ coreArithmeticDef_2796 r g)
    (h_le_hyp_9428 : ∀ g, R g ≤ coreArithmeticDef_2796 r g) (bN : ∀ g M, N g M ≤ coreArithmeticDef_2796 r (g + M))
    (abs_le_lem_890 : ∀ g M, δ g M ≤ coreArithmeticDef_2796 r (g + M)) (matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ g M, 1 ≤ b g M * coreArithmeticDef_2796 r (g + M)) :
    IsPrimeSpectrumIdealNormIdealLePred6 fun g n d => ack 40 (g + n + d + 5) :=
  core_arithmetic_prop_lem_1300 (core_arithmetic_eq_lem_352 hθ hP hT hR hC hD hb hgen h_step_hyp_10650)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr h_le_hyp_14996 h_le_hyp_1272 h_le_hyp_8898 h_le_hyp_11996 h_le_hyp_9428 bN abs_le_lem_890 matrix_det_ne_zero_of_lin_indep_lem_4)

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
