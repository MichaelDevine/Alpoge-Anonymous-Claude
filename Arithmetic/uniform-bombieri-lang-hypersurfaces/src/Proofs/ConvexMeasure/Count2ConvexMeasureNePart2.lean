import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs424

theorem convex_measure_ne_zero_lem_140 {m : ℕ} (v : Space2 m) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem cont_le_lem_18 {m : ℕ} : Continuous (matrixNormSumDef : Space2 m → ℝ) := by
  unfold matrixNormSumDef
  fun_prop

theorem convex_measure_le_lem_190 {n : ℕ} (w : Space2 (n + 1)) :
    matrixNormSumDef (fun _ : Fin 1 => w (Fin.last n)) ≤ matrixNormSumDef w := by
  unfold matrixNormSumDef
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem convex_measure_le_lem_3896 {X : Type} {n : ℕ} (V : MatrixLinearNs626 X (n + 1))
    (L : Space2 (n + 1) × Space2 (n + 1)) (x : X) : (V.poly_eq_lem_2 L).α x ≤ V.α x := by
  show Real.log (1 + matrixNormSumDef (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + matrixNormSumDef (V.p x))
  have h0 := convex_measure_ne_zero_lem_140 (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := convex_measure_le_lem_190 (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem fin_place_log_sum_exists_lem_2 {X : Type} {n : ℕ} (V : MatrixLinearNs626 X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.mass_2 g ≤ V.mass_2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end ConvexMeasureNs424

theorem ConvexMeasureNs424 : IsMatrixLinearEqPred1912 := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [polynomial_rings_exists_of_prime_lem, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have polynomial_rings_eq_lem_5442 := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.deriv_sum_eq_of_analytic_lem (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := hS (n + 1) X U _ hU hg hm
    rw [polynomial_rings_exists_of_prime_lem, Filter.eventually_bind]
    filter_upwards [polynomial_rings_eq_lem_5442.1, polynomial_rings_eq_of_mvpoly_poly_lem_560] with a ha matrix_linear_mem_lem_2736
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : Space2 (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have matrix_linear_exists_lem_288 : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + matrixNormSumDef (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (ConvexMeasureNs424.cont_le_lem_18.comp_continuousOn matrix_linear_exists_lem_288)
      refine (hn.log fun x _ => ?_).mono hsub
      have := ConvexMeasureNs424.convex_measure_ne_zero_lem_140 (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have h_sum_hyp_258 : (U.slice a).mass_2
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have h_eq_hyp_9734 : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + matrixNormSumDef ((U.slice a).p x) := by
          have := ConvexMeasureNs424.convex_measure_ne_zero_lem_140 ((U.slice a).p x)
          linarith
        rw [Real.exp_add, MatrixLinearNs626.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [h_eq_hyp_9734]
      exact matrix_linear_mem_lem_2736
    have key := ih X (U.slice a) _ (polynomial_rings_eq_lem_5442.2 a ha).1 hcont h_sum_hyp_258
    filter_upwards [key] with L h_log_supp_eq_hyp
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (ConvexMeasureNs424.fin_place_log_sum_exists_lem_2 _ fun x => ?_) h_log_supp_eq_hyp
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := ConvexMeasureNs424.convex_measure_le_lem_3896 (U.slice a) L x
    push_cast
    linarith

end Arithmetic2.MilnorWood.Count2
