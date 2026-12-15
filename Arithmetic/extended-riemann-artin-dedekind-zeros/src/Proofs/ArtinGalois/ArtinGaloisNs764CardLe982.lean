module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs1098ArtinGalois1956

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_982 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, h_step_hyp_16080⟩ := SchemesCurvesNs564.card_le_lem_912 (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ core_arithmetic_eq_of_has_deriv_lem_2 _ hF0 _ val_fld_1424 h_eq_hyp_2802 h_step_hyp_11026 h_step_hyp_14068 hR1 hRb hS hS'
    hU => ?_⟩
  have h_ne_zero_hyp_744 : E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_eq_hyp_2802.2.2.2.2⟩
  have hS2 : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) := ArtinGaloisNs1098.artin_galois_prop_lem_1920 E hS hS'
  have hJ1 := ArtinGaloisNs1098.artin_galois_prop_lem_2924 E core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have hJ2 := ArtinGaloisNs1098.artin_galois_prop_lem_1752 E core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have h_step_hyp_22070 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 s₁ s₀ b i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact val_fld_1424
    · exact h_ne_zero_hyp_744
    · exact h_step_hyp_11026 z
  have h_step_hyp_58886 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 s₁ s₀ b i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_eq_hyp_2802
    · exact h_ne_zero_hyp_744
    · exact h_step_hyp_11026 z
  rw [ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m s₁ s₀ b _ _ _ _ _ T h_step_hyp_22070 hJ1, ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m s₁ s₀ b _ _ _ _ _ T h_step_hyp_58886 hJ2]
  refine h_step_hyp_16080 E hE m r _ _ _ _ _ (ArtinGaloisNs1098.card_le_of_matrix_lem_2 E hcard) h_step_hyp_22070 h_step_hyp_58886 ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact h_step_hyp_14068
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 X Y)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [ArtinGaloisNs1098.artin_galois_prop_lem_640 E core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.core_arithmetic_lt_lem_244
    simp only [card_abs_prod_le_lem, Set.ofPred_false, measureReal_empty]
    linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764

end
