module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs1624ZmodEq282
import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2516

theorem artin_galois_eq_lem_5786 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (ω : towerBound) :
    E.matrixDef_884 (IsMatrixNePred2 μ) r X none ω = E.tensor_liouville_le_lem_2 r (X none) ω := by
  simp [SchemesCurvesNs564.matrixDef_884, IsMatrixNePred2, Fintype.sum_option]

theorem artin_galois_eq_lem_1774 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (k : μ) (ω : towerBound) :
    E.matrixDef_884 (IsMatrixNePred2 μ) r X (some k) ω = E.tensor_liouville_le_lem_2 r (X none) ω + E.tensor_liouville_le_lem_2 r (X (some k)) ω := by
  simp [SchemesCurvesNs564.matrixDef_884, IsMatrixNePred2, Fintype.sum_option]

end ArtinGaloisNs2516

open ArtinGaloisNs2516

theorem top : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    ∃ W : Option (Fin F.M) → towerBound → convexMeasureDef_696 E.w.D E.top, E.IsArtinGaloisPropPred54 W ∧
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (W i) ω ≠ E.matrixDef_884 (IsMatrixNePred2 (Fin F.M)) (2 * F.r) F.IsAbsLePred26 i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1624.matrix_linear_eq_lem_76 (L := L)
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨c₃, h₃⟩ := artin_galois_ne_lem_130 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  obtain ⟨-, h_step_hyp_57970, -, -⟩ := h₂ E h_step_hyp_29610 F
  have h_step_hyp_8032 : ∀ i, E.SchemesCurvesNs40 F.m (2 * F.r) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none => exact h_step_hyp_57970 F.q (by simp)
    | some _ => exact h_step_hyp_57970 F.q₁ (by simp)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.prop_fld_72
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, h_step_hyp_126⟩ := artin_galois_prop_lem_638 F
  obtain ⟨CombinatoricsGraphNs270, hXs, h_step_hyp_27224⟩ := h₁ E h_step_hyp_23638 F.m (2 * F.r) F.artinGaloisDef_686 F.IsAbsLePred26 hr h_step_hyp_8032 h_step_hyp_126
  obtain ⟨hW, hWr⟩ := ArtinGaloisNs1624.sum_le_of_matrix_lem_4 E (IsMatrixNePred2 (Fin F.M)) CombinatoricsGraphNs270 (Or.inr rfl) hXs
  have key : ∀ i ω, E.tensor_liouville_le_lem_2 (2 * F.r) (fun ω => ∑ j, IsMatrixNePred2 (Fin F.M) i j • CombinatoricsGraphNs270 j ω) ω =
      E.matrixDef_884 (IsMatrixNePred2 (Fin F.M)) (2 * F.r) CombinatoricsGraphNs270 i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (ConvexMeasureNs72.convex_measure_le_lem_3616 _).trans (h_step_hyp_27224 none)
  refine ⟨fun i ω => ∑ j, IsMatrixNePred2 (Fin F.M) i j • CombinatoricsGraphNs270 j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [artin_galois_eq_lem_5786]
      linarith [h_step_hyp_27224 none]
    | some k =>
      simp only [artin_galois_eq_lem_1774]
      refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 none) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.IsAbsLePred26 none) ω)
        (C := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 (some k)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.IsAbsLePred26 (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [h_step_hyp_27224 none, h_step_hyp_27224 (some k)]
  · beta_reduce
    simp only [key, artin_galois_eq_lem_1774]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : MatrixLinearNs1134 (fun o => (F.X o, F.CombinatoricsGraphNs270 j o)) := by
      let f : (convexMeasureDef_696 E.w.D F.q × (Fin F.M → convexMeasureDef_696 E.w.D F.q₁)) →+ (convexMeasureDef_696 E.w.D F.q × convexMeasureDef_696 E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => convexMeasureDef_696 E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact MatrixLinearNs1134.comp F.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hs)
    have h_eq_hyp_636 := (h₃ E h_eq_hyp_5152 (2 * F.r) F.q F.q₁ F.X (F.CombinatoricsGraphNs270 j) hU hq₁).2
    have val_fld_2436 : card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 none) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := h_step_hyp_27224 none
    have val_fld_5392 : card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 (some j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω) ≤ E.sc.τ / 32 :=
      h_step_hyp_27224 (some j)
    have hC : card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 none) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω ∨
        E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 (some j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 none) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω)
        (C := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 (some j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 j)) ω ≠
        E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω + E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω)
        (C := fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 none) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) F.X ω ∨
          E.tensor_liouville_le_lem_2 (2 * F.r) (CombinatoricsGraphNs270 (some j)) ω ≠ E.tensor_liouville_le_lem_2 (2 * F.r) (F.CombinatoricsGraphNs270 j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106

end
