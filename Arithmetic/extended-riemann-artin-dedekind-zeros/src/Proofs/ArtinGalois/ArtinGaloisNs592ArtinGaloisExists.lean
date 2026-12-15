module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisExistsPred250 (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem card_le_lem_576 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, ∀ j : Fin F.M,
    ∃ Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (2 * F.r)),
      MatrixLinearNs1134 (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω))) ∧
      card_abs_prod_le_lem (fun ω => Ê ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, h_step_hyp_53930⟩ := artin_galois_ne_lem_10 (L := L)
  obtain ⟨c₂, h_log_le_hyp_870⟩ := artin_galois_ne_lem_130 (L := L)
  obtain ⟨c₃, h_step_hyp_23190⟩ := artin_galois_le_lem_2484 (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, h_step_hyp_57970, -, -⟩ := h_step_hyp_23190 E (ConvexMeasureSitesNs2.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (h_step_hyp_57970 F.q₁ (by simp)).2.1
  let e : convexMeasureDef_696 E.w.D F.q × (Fin F.M → convexMeasureDef_696 E.w.D F.q₁) ≃
      convexMeasureDef_696 E.w.D F.q₁ × (convexMeasureDef_696 E.w.D F.q × ({i : Fin F.M // i ≠ j} → convexMeasureDef_696 E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => convexMeasureDef_696 E.w.D F.q₁)).trans
      (IsArtinGaloisExistsPred250 _ _ _)
  have h_le_hyp_210 : MatrixLinearNs1134 (fun ω => (F.CombinatoricsGraphNs270 j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω))) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 F.deriv_norm_eventually_lem e
  obtain ⟨h_step_hyp_41600, h_step_hyp_25246, h_step_hyp_42662⟩ := h_step_hyp_53930 E (ConvexMeasureSitesNs2.mono (by simp) hE) (2 * F.r) F.q₁ (F.CombinatoricsGraphNs270 j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω)) h_le_hyp_210 hs₁
  let e₂ : convexMeasureDef_696 E.w.D F.q₁ × (convexMeasureDef_696 E.w.D F.q × ({i : Fin F.M // i ≠ j} → convexMeasureDef_696 E.w.D F.q₁)) ≃
      (convexMeasureDef_696 E.w.D F.q × convexMeasureDef_696 E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → convexMeasureDef_696 E.w.D F.q₁) :=
    (IsArtinGaloisExistsPred250 _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have h_step_hyp_11396 : MatrixLinearNs1134 (fun ω => (F.X ω, F.CombinatoricsGraphNs270 j ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω => (F.X ω, F.CombinatoricsGraphNs270 j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_210 e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_eq_hyp_6436 := (h_log_le_hyp_870 E (ConvexMeasureSitesNs2.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.CombinatoricsGraphNs270 j) h_step_hyp_11396 hq).2
  let κ : convexMeasureDef_696 E.w.D F.q × ({i : Fin F.M // i ≠ j} → convexMeasureDef_696 E.w.D F.q₁) → convexMeasureDef_696 E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => h_step_hyp_41600 ω + E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω) = fun ω => h_step_hyp_41600 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact ArtinGaloisNs2036.artin_galois_eq_lem_202 E (2 * F.r) F.X ω d
  refine ⟨fun ω => h_step_hyp_41600 ω + E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := MatrixLinearNs1134.matrix_linear_eq_lem_2346 (E := h_step_hyp_41600) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω)) h_step_hyp_25246 κ
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => h_step_hyp_41600 ω + E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.CombinatoricsGraphNs270 i.1 ω))) := by
      rw [hres]
      exact h1
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.core_arithmetic_lt_lem_244.le
    refine (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => h_step_hyp_41600 ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω)
      (C := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) ω ≠
        E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω + E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [h_step_hyp_42662, h_eq_hyp_6436]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592

end
