module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs560ArtinGalois1920
public import Proofs.CoreArithmetic.ArtinGaloisNs560CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs560AbsAbs
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_1240 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := card_le_lem_912 (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb h_step_hyp_14068 hR1 hRb hS0 val_fld_1558 hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) := ArtinGaloisNs560.artin_galois_prop_lem_1920 hS0 val_fld_1558
  have h_step_hyp_57416 : E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 4) := ArtinGaloisNs560.artin_galois_prop_lem_870 core_arithmetic_eq_zero_lem_46 h_le_hyp_1408
  have hres : E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) =
      E.tensor_liouville_le_lem_2 r Y := ArtinGaloisNs560.artin_galois_eq_lem_9778 E core_arithmetic_eq_of_has_deriv_lem_2 (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  let a : Option (Option ι) → ConvexMeasureNs884 L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := ArtinGaloisNs560.absAbsDef (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := ArtinGaloisNs560.absAbsDef (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let absDef_552 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i) := ArtinGaloisNs560.absDef_176 (E.mvpoly_poly_deriv_exists_lem_52 X Y) Y T
  let h_step_hyp_19430 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i) := ArtinGaloisNs560.absDef_176 (E.mvpoly_poly_deriv_exists_lem_52 X Y)
    (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) T
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 absDef_552 :=
    ArtinGaloisNs560.artin_galois_eq_lem_7410 _ _ _ (ArtinGaloisNs560.artin_galois_eq_lem_7548 E X Y H H' T hU)
  have hJ' : E.IsArtinGaloisPropPred54 h_step_hyp_19430 :=
    ArtinGaloisNs560.artin_galois_eq_lem_7410 _ _ _ (ArtinGaloisNs560.artin_galois_eq_lem_3750 E r e core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU)
  have h_eq_hyp_5914 : ∀ i, E.ArtinGaloisNs1154 m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, core_arithmetic_eq_zero_lem_46, hfb z]
  have h_step_hyp_10744 : ∀ i, E.ArtinGaloisNs1154 m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_step_hyp_57416, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (matrixDef_688 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (qq i)),
      E.IsArtinGaloisPropPred54 matrixDef_688 → (∀ i, E.ArtinGaloisNs1154 m (a i) (qq i)) →
      E.artinGaloisDef_332 a qq matrixDef_688 = E.ℛ.matrix_linear_exists_lem_470 (a none) (qq none) (matrixDef_688 none) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 (a (some none)) (qq (some none)) (matrixDef_688 (some none)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ fun z => E.ℛ.matrix_linear_exists_lem_470 (a (some (some z))) (qq (some (some z))) (matrixDef_688 (some (some z))) := by
    intro qq _ matrixDef_688 hX hF
    have hX' := convex_measure_iff_lem_316.1 hX
    have hx : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a i) (qq i) (matrixDef_688 i)) ∧ ConvexMeasureConeNs2 (matrixDef_688 i) (E.ℛ.matrix_linear_exists_lem_470 (a i) (qq i) (matrixDef_688 i)) := by
      intro i
      have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.coreArithmeticDef_824 (matrixDef_688 i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (matrixDef_688 i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hX'.2 hx
    exact ArtinGaloisNs560.core_arithmetic_eq_lem_22348 h_step_hyp_13302 _ hmem
  have e1 := reg absDef_552 matrix_eq_zero_lem_168 h_eq_hyp_5914
  have e2 := reg h_step_hyp_19430 hJ' h_step_hyp_10744
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (absDef_552 i) o ≠ E.tensor_liouville_le_lem_2 r (h_step_hyp_19430 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (absDef_552 i) o ≠ E.tensor_liouville_le_lem_2 r (h_step_hyp_19430 i) o) = 0 := by
      rcases i with _ | _ | z
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 X Y) o ≠ E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 X Y) o) = 0
        simp [card_abs_prod_le_lem]
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠
          E.tensor_liouville_le_lem_2 r (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) o) = 0
        rw [hres]
        simp [card_abs_prod_le_lem]
      · show card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (T z) o ≠ E.tensor_liouville_le_lem_2 r (T z) o) = 0
        simp [card_abs_prod_le_lem]
    rw [h0]
    have := E.sc.core_arithmetic_lt_lem_244
    linarith
  have h_step_hyp_57970 : ∀ i, E.SchemesCurvesNs40 m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_step_hyp_47326 : ∀ i, E.SchemesCurvesNs40 m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, val_fld_1558, hS0]
  have h_mem_hyp_2456 : ∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, h_step_hyp_14068, hRb z]
  have key := hM E hE m r a q q' absDef_552 h_step_hyp_19430 hcard h_eq_hyp_5914 h_step_hyp_10744 h_mem_hyp_2456 h_step_hyp_57970 h_step_hyp_47326 matrix_eq_zero_lem_168 hJ' hpr
  rw [e1, e2] at key
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764

end
