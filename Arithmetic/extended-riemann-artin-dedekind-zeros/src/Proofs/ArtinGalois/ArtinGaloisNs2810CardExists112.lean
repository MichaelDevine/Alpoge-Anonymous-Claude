module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2810
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_exists_lem_112 (w : CombinatoricsGraphNs232 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (h_dvd_hyp_224 : N ≤ q) (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    ∃ h_step_hyp_56156 : κ → towerBound → convexMeasureDef_696 w.D (N * (q / N)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_step_hyp_56156 k o) ∧
      card_abs_prod_le_lem (fun o => ∃ k j, ((h_step_hyp_56156 k o j).val : ℕ) ≠ (h_eq_hyp_9606 k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have val_fld_4070 : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have polynomial_rings_eq_lem_774 : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, coeff_ne_zero_of_val_lem, f, hf⟩ := ArtinGaloisNs36.CardStruct44 (D := κ × w.D) polynomial_rings_eq_lem_774
  let Y : towerBound → convexMeasureDef_696 (κ × w.D) q := fun o p => h_eq_hyp_9606 p.1 o p.2
  let CoreArithmeticNs3124 : towerBound → convexMeasureDef_696 w.D q' × convexMeasureDef_696 (κ × w.D) q := fun o => (X o, Y o)
  have h_diff_hyp : MatrixLinearNs1134 CoreArithmeticNs3124 :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, h_integrable_hyp_114⟩ := ArtinGaloisNs36.artin_galois_eq_lem_1820 (σ := Unit) (fun _ => CoreArithmeticNs3124) (fun _ => h_diff_hyp.1) Θ
  have hE : MatrixLinearNs1134 (fun o (_ : Unit) => CoreArithmeticNs3124 o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_diff_hyp (Equiv.funUnique Unit (convexMeasureDef_696 w.D q' × convexMeasureDef_696 (κ × w.D) q)).symm
  have h_step_hyp_36184 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hW h_integrable_hyp_114
  let e2 : (Unit → convexMeasureDef_696 w.D q' × convexMeasureDef_696 (κ × w.D) q) × Θ ≃ (convexMeasureDef_696 (κ × w.D) q × Θ) × convexMeasureDef_696 w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Y W) X) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_36184 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (h_eq_hyp_9606 k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have absDef_164 : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero val_fld_4070)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ h_mem_hyp_2086.le
    exact mul_le_mul_of_nonneg_left absDef_164 (by positivity)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2810
