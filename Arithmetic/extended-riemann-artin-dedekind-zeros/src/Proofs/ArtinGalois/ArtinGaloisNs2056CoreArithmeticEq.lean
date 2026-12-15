module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ConvexMeasureNs772ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs946CardLe120

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem core_arithmetic_eq_lem_8050 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) ^ 2 - norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_566 m (E.IsSubmoduleIffPred (F (i + 1))) + ∑ z : ArtinGaloisStruct138 x y, sumDef_566 m (E.IsSubmoduleIffPred (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_566 m (E.IsSubmoduleIffPred (F' (j + 1))) + ∑ z : ArtinGaloisStruct138 x y, sumDef_566 m (E.IsSubmoduleIffPred (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_566 m (E.IsSubmoduleIffPred (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ sumDef_566 m (E.IsSubmoduleIffPred (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_566 m (E.IsSubmoduleIffPred (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ sumDef_566 m (E.IsSubmoduleIffPred (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := ConvexMeasureNs772.card_le_lem_60 (L := L) κ
  obtain ⟨cS, hS⟩ := ArtinGaloisNs946.card_le_lem_120 hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ
    hS0 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 h_le_hyp_10292 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have h_le_hyp_8370 : E.ConvexMeasureSitesNs2 cN := hE.mono (le_max_left _ _)
  have h_log_sum_mem_hyp_16 : E.ConvexMeasureSitesNs2 cS := hE.mono (le_max_right _ _)
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_le_hyp_4810 : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_ne_zero_hyp_1418 : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_le_hyp_14916 : ∀ n ≤ r₁, ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (hF.2.2 n hn), h_step_hyp_14174 z⟩
  have h_le_hyp_10716 : ∀ n ≤ r₂, ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_mem_hyp_2948, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (hF'.2.2 n hn), h_step_hyp_14174 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [h_step_hyp_46168] at hy
  have hNF := hN E h_le_hyp_8370 m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X hcard (fun z => h_le_hyp_14916 _ (hle z).1 z) h_le_hyp_10292
  have h_le_hyp_8294 := hN E h_le_hyp_8370 m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X hcard (fun z => h_le_hyp_10716 _ (hle z).2 z) h_le_hyp_10292
  have h_eq_hyp_3652 := hN E h_le_hyp_8370 m (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [IsArtinGaloisExistsPred22]
    split_ifs
    · exact h_le_hyp_10716 _ (hle y).2 z
    · exact h_le_hyp_10716 _ (hle x).2 z
    · exact h_le_hyp_10716 _ (hle z).2 z) h_le_hyp_10292
  have h_step_hyp_38428 : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have h_step_hyp_36924 : norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (ConvexMeasureNs772.convex_measure_le_lem_3260 E (X x) (ConvexMeasureNs772.artin_galois_prop_lem_1626 E h_le_hyp_10292 x) ?_) h_ne_zero_hyp_1418
    rw [h_ideal_hyp_46]
    exact h_step_hyp_38428 _ hS2.2.2
  have h_step_hyp_6294 : norm_integral_eq_of_measurable_lem (E.S.CoreArithmeticNs2796 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (ConvexMeasureNs772.convex_measure_le_lem_3260 E (X y) (ConvexMeasureNs772.artin_galois_prop_lem_1626 E h_le_hyp_10292 y) ?_) h_ne_zero_hyp_1418
    rw [hqz y (Ne.symm hxy)]
    exact h_step_hyp_38428 _ hS0.2.2
  have hM : ∀ n ≤ r₁, sumDef_566 m (E.IsSubmoduleIffPred (F n)) ≤ E.Z ^ 4 := fun n hn =>
    ConvexMeasureNs772.convex_measure_le_lem_4138 E (hF.2.2 n hn) h_mem_hyp_2948
  have hM' : ∀ n ≤ r₂, sumDef_566 m (E.IsSubmoduleIffPred (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    ConvexMeasureNs772.convex_measure_le_lem_4138 E (hF'.2.2 n hn) h_mem_hyp_2948
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : ArtinGaloisStruct138 x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (ArtinGaloisStruct138 x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ val_fld_588
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : ArtinGaloisStruct138 x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : ArtinGaloisStruct138 x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (ArtinGaloisStruct138 x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ val_fld_588 (by omega)
  refine ⟨hS E h_log_sum_mem_hyp_16 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ
      hS0 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 h_le_hyp_10292 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30, hNF, h_le_hyp_8294, h_eq_hyp_3652, h_step_hyp_36924, h_step_hyp_6294,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans h_le_hyp_4810, (hM _ hy.1).trans h_le_hyp_4810, (hM' _ hx.2).trans h_le_hyp_4810, (hM' _ hy.2).trans h_le_hyp_4810⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056

end
