module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs946
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem card_le_lem_120 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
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
    |norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) ^ 2 - norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨IsSumEqPred54, h_step_hyp_39136⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (κ + k + 1)
  refine ⟨IsSumEqPred54 + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hch h_eq_hyp_3726 hap hxy htx h_step_hyp_46168 hle hQ
    hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz hadm hX hj₁ hj₂ hF hF' det_exists_lem_30
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := (hE.mono (by omega)).1
  have h_ideal_eq_hyp_18 := h_step_hyp_39136 E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.Chain2 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_eq_hyp_3726.1, fun i' hi' => h_eq_hyp_3726.2.1 i' (by omega), fun i' hi' => h_eq_hyp_3726.2.2 i' (by omega)⟩, rfl⟩
  have h_eq_hyp_8498 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 hX).1 z
  have key : ∀ b : ι → ConvexMeasureNs884 L, (∀ z, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (b z)) →
      |norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) ^ 2 - ∑ z, ArtinDedekindLSeries.sumDef_634 m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hb z⟩
    have hN : ∀ z, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z)) := fun z => E.ℛ.coreArithmeticDef_824 _ (hT z) (hadm z) (h_eq_hyp_8498 z)
    have h_ne_zero_hyp_1302 : ∀ z, ConvexMeasureConeNs2 (X z) (E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (h_eq_hyp_8498 z)
    have h1 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) ^ 2 =
        ∑ z, tensorLiouvilleDef_126 (E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z)) (E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z)) := by
      rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
      exact ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 hX (fun z => E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z)) (fun z => E.ℛ.matrix_linear_exists_lem_470 (b z) (q z) (X z))
        hN hN h_ne_zero_hyp_1302 h_ne_zero_hyp_1302
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) norm_le_lem_26 (hT z) (hT z) (hadm z) (h_eq_hyp_8498 z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred (F' (t z).2)) := fun z =>
    ArtinDedekindLSeries.ConvexMeasureNs288.convex_measure_eq_lem_7096 E (hchain _ (hle z).2)
  have hswap : IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y =
      fun z => E.IsSubmoduleIffPred (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [IsArtinGaloisExistsPred22, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, ArtinDedekindLSeries.sumDef_634 m (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y z)
      (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y z) =
      ∑ z, ArtinDedekindLSeries.sumDef_634 m (E.IsSubmoduleIffPred (F' (t z).2)) (E.IsSubmoduleIffPred (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => ArtinDedekindLSeries.sumDef_634 m (E.IsSubmoduleIffPred (F' (t z).2)) (E.IsSubmoduleIffPred (F' (t z).2)))
  rw [hsum] at hB
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h_eq_hyp_1090 : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 hcard0).trans (mul_le_mul_of_nonneg_right hcard h_eq_hyp_1090)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have h_mem_hyp_4052 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_eq_hyp_8490 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs946

end
