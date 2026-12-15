module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2976
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_eq_lem_10434 {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a)
    (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q}
    {Y : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hY : MatrixLinearNs1134 Y) :
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.artinGaloisDef_1058 1 X, w.artinGaloisDef_1058 1 Y] (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q' Y) := by
  haveI norm_le_lem_540 : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let absDef_552 : ∀ i : Fin 2, towerBound → convexMeasureDef_696 w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => towerBound → convexMeasureDef_696 w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => towerBound → convexMeasureDef_696 w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.artin_galois_le_lem_1846
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.prop_fld_2346 (ν := Fin 2) m ![a, a'] ![q, q'] absDef_552 (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have h_step_hyp_3440 : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_step_hyp_20834 : (fun i => w.artinGaloisDef_1058 1 (absDef_552 i)) = ![w.artinGaloisDef_1058 1 X, w.artinGaloisDef_1058 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have prod_prop_lem : core_arithmetic_prop_lem_1546 Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.matrix_linear_exists_lem_470 (![a, a'] i) (![q, q'] i) (absDef_552 i)) =
      R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q' Y := by
    rw [ConvexMeasureNs878.convex_measure_eq_lem_4176]
    simp only [one_smul]
    rfl
  rw [h_step_hyp_3440, h_step_hyp_20834, prod_prop_lem] at h
  exact h

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2976
