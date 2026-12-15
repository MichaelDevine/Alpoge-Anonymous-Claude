module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1986
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart58
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois3112
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart16
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmetic2478

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_3058 {Y κ' υ d A MatrixLinearNs1132 CoreArithmeticNs1252 h_eq_hyp_7248 e h_eq_hyp_6526 val_fld_3224 WittSubspaceNs282 : ℝ} (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * h_eq_hyp_7248 + 2 * (50 * e) * (MatrixLinearNs1132 + CoreArithmeticNs1252)) (hcap : Y ≤ κ' - υ + 0 + d * A + h_eq_hyp_6526 * MatrixLinearNs1132)
    (he0 : 0 ≤ e) (h_eq_hyp_6392 : MatrixLinearNs1132 + CoreArithmeticNs1252 ≤ 3 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) (hP : MatrixLinearNs1132 ≤ 2 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2)
    (hA : A ≤ val_fld_3224) (h_ne_zero_hyp_1368 : 0 ≤ A) (he : 100 * e * (3 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) ≤ WittSubspaceNs282)
    (h_eq_hyp_1866 : h_eq_hyp_6526 * (2 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) ≤ WittSubspaceNs282) (h_le_hyp_12042 : 0 ≤ h_eq_hyp_6526) :
    Y ≤ κ' - υ + val_fld_3224 * √(2 * h_eq_hyp_7248 + WittSubspaceNs282) + WittSubspaceNs282 := by
  have h1 : 2 * (50 * e) * (MatrixLinearNs1132 + CoreArithmeticNs1252) ≤ 100 * e * (3 * val_fld_3224 ^ 3 + val_fld_3224 ^ 2) := by
    have := mul_le_mul_of_nonneg_left h_eq_hyp_6392 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * h_eq_hyp_7248 + WittSubspaceNs282) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ val_fld_3224 * √(2 * h_eq_hyp_7248 + WittSubspaceNs282) := by
    calc d * A ≤ √(2 * h_eq_hyp_7248 + WittSubspaceNs282) * val_fld_3224 := mul_le_mul hds hA h_ne_zero_hyp_1368 (Real.sqrt_nonneg _)
      _ = val_fld_3224 * √(2 * h_eq_hyp_7248 + WittSubspaceNs282) := mul_comm _ _
  have h3 : h_eq_hyp_6526 * MatrixLinearNs1132 ≤ WittSubspaceNs282 := le_trans (mul_le_mul_of_nonneg_left hP h_le_hyp_12042) h_eq_hyp_1866
  linarith

theorem core_arithmetic_exists_of_log_surj_lem (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      K.IsArtinGaloisPropPred120 AlgebraicNumbers a → (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o))) → artinGaloisDef_310 p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbers (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ h_eq_hyp_7248 υ : ℝ, 0 ≤ h_eq_hyp_7248 →
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) u ≤ tensorLiouvilleDef_126 u (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W))) + h_eq_hyp_7248 →
      υ ≤ tensorLiouvilleDef_126 u (artinGaloisDef_440 w p X pos t) →
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (artinGaloisDef_440 w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          val_fld_3224 * √(2 * h_eq_hyp_7248 + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs760.artin_galois_le_lem_3338 hH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs760.artin_galois_le_lem_372 hH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs760.artin_galois_le_lem_2888 (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_step_hyp_7150 hν X hX hΦ pos hinj hpos ω _ W h_le_hyp_4652 h_step_hyp_49400
    h_ne_hyp_346 u hu t ht h_eq_hyp_7248 υ h_step_hyp_55278 h_step_hyp_306 h_mem_hyp_920
  have hG : ArtinGaloisNs760.ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W := ⟨h_le_hyp_9256, h_step_hyp_7150, hν, hX, hΦ, hinj, h_le_hyp_4652, h_step_hyp_49400, h_ne_hyp_346⟩
  obtain ⟨k, IsFinrankSubmoduleExistsPred4, IsExpNormExistsPred16, hk, h_eq_hyp_678, hBX, h_mem_hyp_3230, h_step_hyp_3994, h_step_hyp_39344⟩ := ArtinGaloisNs760.artin_galois_prop_lem_1986 hG
  obtain ⟨polynomial_rings_eq_lem_5492, h_ne_zero_hyp_1032, hdy, h_mvpoly_poly_hyp_4, h_step_hyp_50516, h_step_hyp_36306⟩ :=
    h₁ c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344
  obtain ⟨huF, h_step_hyp_26220, hdu, huX, h_mem_hyp_2970, h_nat_deg_hyp_74⟩ :=
    h₂ c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 hpos u hu
  obtain ⟨hFn, han, he, h_step_hyp_30140⟩ :=
    h₃ c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG IsExpNormExistsPred16 h_mem_hyp_3230 t ht
  obtain ⟨constantH, convexMeasureDef_756, C, prop_fld_2190, hC, hκ, h_step_hyp_37678, h_step_hyp_10318, h_eq_hyp_7690, hFa⟩ := ArtinGaloisNs760.artin_galois_prop_lem_3112 hG hk h_eq_hyp_678 hBX h_mem_hyp_3230 h_step_hyp_3994 h_step_hyp_39344 t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have prod_prop_lem : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact ConvexMeasureNs210.convex_measure_eq_lem_4974 _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact ConvexMeasureNs210.convex_measure_eq_zero_lem_490 _ k
  have h_eq_hyp_9760 := ArtinGaloisNs760.artin_galois_eq_zero_lem_114 (w.A.res p.1.P) IsExpNormExistsPred16
  have h_eq_hyp_7086 := ArtinGaloisNs760.artin_galois_eq_zero_lem_114 (w.A.res p.1.P) IsFinrankSubmoduleExistsPred4
  have h_step_hyp_47076 : FilteredRingGrading.WittSubspacePointsNs4 (IsExpNormExistsPred16.top (w.A.res p.1.P)) (IsExpNormExistsPred16.mvpoly_poly_eq_lem_14 (w.A.res p.1.P)) 0 := by
    rw [h_eq_hyp_9760.polynomial_rings_iff_lem_330]; simp
  have h_step_hyp_12886 : FilteredRingGrading.ConvexMeasureShiftNs (0 : (w.A.res p.1.P).M.F) 0 := by unfold FilteredRingGrading.ConvexMeasureShiftNs; simp
  have h_eq_hyp_5396 : tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) u ≤ tensorLiouvilleDef_126 u (k • w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) + h_eq_hyp_7248 := by rw [h_mvpoly_poly_hyp_4]; exact h_step_hyp_306
  have hdist := PolynomialRingsNs2332.core_arithmetic_prop_lem_2478 (fun z => k • z) hg prod_prop_lem h0 h_eq_hyp_9760 polynomial_rings_eq_lem_5492 huF constantH h_ne_zero_hyp_1032 h_step_hyp_26220 hdy hdu h_eq_hyp_5396
  have h_eq_hyp_4020 := ArtinGaloisNs760.artin_galois_prop_lem_1298 _ IsFinrankSubmoduleExistsPred4 (ArtinGaloisNs760.artin_galois_prop_lem_1298 _ IsFinrankSubmoduleExistsPred4 h_step_hyp_50516 huX) h_step_hyp_10318
  have hC' : convexMeasureDef_756 ⊞₂ C = 0 ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P) := by rw [convex_measure_eq_lem_2438]; exact hC
  have hcap := PolynomialRingsNs2332.core_arithmetic_prop_lem_538 (fun z => k • z) hg prod_prop_lem h0 (H := 0) (υ := υ) h_eq_hyp_9760 polynomial_rings_eq_lem_5492 huF constantH h_eq_hyp_7086 h_eq_hyp_4020 h_step_hyp_37678
    h_eq_hyp_7690 hC' h_step_hyp_47076 h_step_hyp_12886 hFa (h_step_hyp_36306 C prop_fld_2190) (h_mem_hyp_2970 C prop_fld_2190) (by simp) (by simp) h_ne_zero_hyp_1032.le h_step_hyp_26220.le hκ (by simp) h_mem_hyp_920
  have h_le_hyp_8404 : (0 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have h_eq_hyp_7082 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) ≤ val_fld_3224 ^ 3 := by
    rw [(w.convex_measure_eq_lem_1674 p (Λ.IsConvexMeasureExistsPred2 X)).2]
    have h_deriv_hyp_28 : 0 ≤ norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) := by simp [norm_integral_eq_of_measurable_lem]
    exact (pow_le_pow_iff_left₀ h_deriv_hyp_28 (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, convex_measure_le_lem_3588] at h
    have e1 : norm_integral_eq_of_measurable_lem (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : norm_integral_eq_of_measurable_lem x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ⊞₂ u) (IsExpNormExistsPred16.top (w.A.res p.1.P))
  have hP2 := nb (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have h_le_hyp_12042 : 0 ≤ (Fintype.card κ : ℝ) * (2 * coreArithmeticDef_620 (sc.τ / 4) sc.T) := by unfold coreArithmeticDef_620; positivity
  have h_le_hyp_11414 : 0 ≤ norm_integral_eq_of_measurable_lem u := by simp [norm_integral_eq_of_measurable_lem]
  exact artin_galois_prop_lem_3058 dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [norm_integral_eq_of_measurable_lem]) he h_step_hyp_30140 h_le_hyp_12042

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
