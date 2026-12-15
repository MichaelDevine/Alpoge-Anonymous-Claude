module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNePart3
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixCardLe
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe254

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_height_le_lem : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (G : Matrix ι ι ℤ)
      (q q' q'' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)) (W' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q'' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m s (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i, E.ArtinGaloisNs1154 m (c i) (q'' i)) → (∀ i τ j μ, a i τ j μ ≤ s τ j μ) →
      (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → (∀ i, E.SchemesCurvesNs40 m r (q'' i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W → E.IsArtinGaloisPropPred54 W' →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W' i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q'' W')) + (E.Z ^ k)⁻¹ :=
  ArtinGaloisNs286.matrix_card_eq_zero_lem_4

theorem matrix_card_le_lem_24 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : ConvexMeasureNs884 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i))
      (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), G = 1 ∨ G = IsMatrixNePred2 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m s (q i)) → (∀ i, E.ArtinGaloisNs1154 m s (q' i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := card_le_lem_912 (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs286.matrix_card_le_lem_22 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX h_mem_hyp_3396 h_mem_hyp_2456 h_le_hyp_5052 h_step_hyp_13802 h_step_hyp_38690 h_le_hyp_6852
    hres => ?_⟩
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_le_hyp_10788 : ∀ k₀ ≤ max k₁ k₂, E.ArtinGaloisNs1166 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    ArtinGaloisNs1166.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_588 hk)) h_mem_hyp_2456
  rcases hG with rfl | rfl
  · refine h₁ E (hE.mono (le_max_left _ _)) m r (fun _ => s) q' q W X hcard (fun i => h_mem_hyp_3396 i) (fun i => hfX i)
      (fun _ => h_le_hyp_10788 k₁ (le_max_left _ _)) h_step_hyp_13802 h_le_hyp_5052 h_le_hyp_6852 h_step_hyp_38690 fun i => ?_
    have h1 : E.matrixDef_884 1 r X i = E.tensor_liouville_le_lem_2 r (X i) := by
      funext ω
      simp [matrixDef_884, Matrix.one_apply]
    have hτ := E.sc.core_arithmetic_lt_lem_244
    have hi := hres i
    rw [h1] at hi
    linarith
  · exact h₂ E (hE.mono (le_max_right _ _)) m r s _ q q' X W rfl hcard hr hfX h_mem_hyp_3396 (h_le_hyp_10788 k₂ (le_max_right _ _))
      h_le_hyp_5052 h_step_hyp_13802 h_step_hyp_38690 h_le_hyp_6852 hres

theorem card_le_lem_710 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.IsArtinGaloisPropPred54 X →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) ≤ ∑ i, sumDef_566 m (c i) + (E.Z ^ k)⁻¹ :=
  ArtinGaloisNs286.card_le_lem_254

end ArtinDedekindLSeries.SchemesCurvesNs564

end
