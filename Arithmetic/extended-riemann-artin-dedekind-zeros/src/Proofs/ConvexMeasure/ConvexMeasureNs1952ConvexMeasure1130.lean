module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem convex_measure_prop_lem_1130 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = val_fld_48.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act val_fld_48 y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_log_hyp_334

private theorem zmod_eq_of_inj_lem_8 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => IsZmodZmodEqPred20 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [IsZmodZmodEqPred20] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem zmod_eq_of_bij_lem_14 (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (zmod_eq_of_inj_lem_8 d.1 h.1) (zmod_eq_of_inj_lem_8 d.2 h.2)

private theorem zmod_eq_lem_204 (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
      (convex_measure_prop_lem_130 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => IsZmodZmodLePred6 i a.2) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w _))
      (convex_measure_prop_lem_130 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodLePred6 i d.2) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w _)) 0 :=
  convex_measure_prop_of_inj_bij_lem zmod_eq_of_bij_lem_14 1 _ _ (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_8 e)
    (fun _ _ => rfl)

private theorem zmod_eq_lem_1168 (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
      (convex_measure_prop_lem_130 ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w _))
      (convex_measure_prop_lem_130 ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w _)) 0 :=
  convex_measure_prop_of_inj_bij_lem zmod_eq_of_bij_lem_14 ρ₀ _ _ (fun e x => IsZmodZmodEqPred20 x e) (fun e => zmod_eq_of_inj_lem_8 e)
    (fun _ _ => rfl)

private theorem zmod_exists_lem_16 (L : List ℕ) :
    ∃ (ξ : ConvexMeasureNs1988 w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : ConvexMeasureNs1988 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨mvpoly_poly_eq_lem_20, mvpoly_poly_eq_lem_20, fun _ => rfl, fun _ => rfl, zmod_eq_of_bij_lem_14, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (convex_measure_prop_lem_130 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => IsZmodZmodLePred6 i a.2) mvpoly_poly_eq_lem_20) ξ,
      add (convex_measure_prop_lem_130 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodLePred6 i d.2) mvpoly_poly_eq_lem_20) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, convex_measure_eq_lem_2438, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, convex_measure_eq_lem_2438, one_smul]
      rfl
    · have h := core_arithmetic_le_lem_86 (zmod_eq_lem_204 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem zmod_eq_lem_954 (v : Node2) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (IsZmodZmodEqPred20 p.1 d.1, IsZmodZmodEqPred20 p.2 d.2))
      (IsZmodZmodPropPred44 (q' := Q') v ρ₀ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))))
      (IsZmodZmodPropPred44 (q' := q') v ρ₀ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := zmod_exists_lem_16 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := core_arithmetic_le_lem_86 hle (zmod_eq_lem_1168 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine convex_measure_prop_lem_1130 h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, convex_measure_eq_lem_2438, convex_measure_eq_lem_2438]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, convex_measure_eq_lem_2438, convex_measure_eq_lem_2438]
    rfl

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1952
