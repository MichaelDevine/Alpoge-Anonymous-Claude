module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ConvexMeasureNs772ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem core_arithmetic_eq_lem_8050 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨cN, hN⟩ := ConvexMeasureNs772.card_le_lem_60 (L := L) κ
  refine ⟨cN, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ
    hS0 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 h_le_hyp_10292 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have h_le_hyp_14916 : ∀ n ≤ r₁, ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (hF.2.2 n hn), h_step_hyp_14174 z⟩
  have h_le_hyp_10716 : ∀ n ≤ r₂, ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (hF'.2.2 n hn), h_step_hyp_14174 z⟩
  exact ⟨hN E hE m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X hcard (fun z => h_le_hyp_14916 _ (hle z).1 z) h_le_hyp_10292,
    hN E hE m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X hcard (fun z => h_le_hyp_10716 _ (hle z).2 z) h_le_hyp_10292⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616

end
