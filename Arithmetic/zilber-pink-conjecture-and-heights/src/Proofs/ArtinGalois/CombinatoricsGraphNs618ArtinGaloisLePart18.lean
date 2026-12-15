module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart60
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticInj
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart98

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3330 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ (k : convexMeasureDef_312) (IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122), (∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) → (∀ α, convex_measure_eq_lem_1760 k (W α) = W α) →
      IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o) → IsExpNormExistsPred16.Is (fun o α => W α o) → IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o) →
      IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      dist (k • (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P))) (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ⊞₂ IsExpNormExistsPred16.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := ArtinGaloisNs548.artin_galois_le_lem_3160 (L := L)
  obtain ⟨c2, h2⟩ := ArtinGaloisNs548.core_arithmetic_prop_of_inj_lem_2 (L := L)
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinGaloisNs548.IsIdealCardAbsExistsPred (L := L)
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG k IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 h_step_hyp_880 h_eq_hyp_678 hBX h_mem_hyp_3230 _ _
  have hE := h1 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG
  obtain ⟨core_arithmetic_prop_lem_2620, h_card_hyp_30, hlo, h_step_hyp_45868, h_step_hyp_21332, hcard⟩ := h2 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG
  obtain ⟨hXs, h_det_hyp_82, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X pos ω W hG
  have h_step_hyp_48446 : convex_measure_eq_lem_1760 k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (h_eq_hyp_678 α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.val_fld_4476
  have hc0 : (Λ.IsConvexMeasureExistsPred2 X).integrable_integral_eq_of_tendsto_lem = 0 := (Λ.artin_galois_eq_lem_7010 h_det_hyp_82).1
  have h_step_hyp_26672 := ArtinGaloisNs548.combinatorics_graph_eq_of_prime_lem_90 w p hfix hc0 hindep h_step_hyp_45868
  have hF : IsExpNormExistsPred16.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => W α o) := h_mem_hyp_3230.top
  rw [hF, ← h_step_hyp_26672]
  have hk : ∀ y : w.W.M.F, k • w.primeDef_126 p y = w.primeDef_126 p (k • y) := fun y => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact (ConvexMeasureReductionNs.convex_measure_eq_lem_7158 (h := w.toConvexMeasureReductionNs) p k y).symm
  rw [hk]
  refine (ConvexMeasureReductionNs.convex_measure_le_lem_2554 (h := w.toConvexMeasureReductionNs) p _ _).trans ?_
  rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 k h_step_hyp_45868, h_step_hyp_48446, ArtinGaloisNs2788.matrix_linear_exists_lem_1284 Λ X (IsArtinGaloisPropPred70 w X pos W) h_det_hyp_82 k h_step_hyp_880]
  refine w.artin_galois_prop_of_log_card_lem_22 core_arithmetic_prop_lem_2620 h_card_hyp_30 (fun i => (hG.prop_fld_76.1 i).1) (fun i m μ => (hG.prop_fld_76.1 i).2.2 m μ)
    (Λ.artin_galois_eq_lem_7010 h_det_hyp_82) (Λ.artin_galois_eq_lem_7010 hXs) h_step_hyp_45868 h_step_hyp_21332 hcard (fun γ z => ArtinGaloisNs548.IsArtinGaloisExistsPred432 w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1792
