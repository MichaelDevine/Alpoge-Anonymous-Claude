import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1491

theorem aux_sym_7220 {m : ℕ} (v : AuxStruct22 m) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem continuous_lem_180 {m : ℕ} : Continuous (aux_sym_1914 : AuxStruct22 m → ℝ) := by
  unfold aux_sym_1914
  fun_prop

theorem aux_le_lem_417 {n : ℕ} (w : AuxStruct22 (n + 1)) :
    aux_sym_1914 (fun _ : Fin 1 => w (Fin.last n)) ≤ aux_sym_1914 w := by
  unfold aux_sym_1914
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem aux_le_lem_9547 {X : Type} {n : ℕ} (V : aux_sym_2191 X (n + 1))
    (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1)) (x : X) : (V.aux_sym_215 L).α x ≤ V.α x := by
  show Real.log (1 + aux_sym_1914 (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + aux_sym_1914 (V.p x))
  have h0 := aux_sym_7220 (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := aux_le_lem_417 (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem aux_sym_6856 {X : Type} {n : ℕ} (V : aux_sym_2191 X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.aux_sym_127 g ≤ V.aux_sym_127 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end AuxNs1491

theorem AuxNs1491 : auxDef_13478 := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [aux_sym_51, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have aux_sym_8119 := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.aux_sym_8886 (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have aux_sym_4595 := hS (n + 1) X U _ hU hg hm
    rw [aux_sym_51, Filter.eventually_bind]
    filter_upwards [aux_sym_8119.1, aux_sym_4595] with a ha aux_sym_10627
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : AuxStruct22 (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have aux_sym_2202 : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + aux_sym_1914 (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (AuxNs1491.continuous_lem_180.comp_continuousOn aux_sym_2202)
      refine (hn.log fun x _ => ?_).mono hsub
      have := AuxNs1491.aux_sym_7220 (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have h_step_42243 : (U.slice a).aux_sym_127
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have h_step_55675 : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + aux_sym_1914 ((U.slice a).p x) := by
          have := AuxNs1491.aux_sym_7220 ((U.slice a).p x)
          linarith
        rw [Real.exp_add, aux_sym_2191.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [h_step_55675]
      exact aux_sym_10627
    have key := ih X (U.slice a) _ (aux_sym_8119.2 a ha).1 hcont h_step_42243
    filter_upwards [key] with L h_step_9496
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (AuxNs1491.aux_sym_6856 _ fun x => ?_) h_step_9496
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := AuxNs1491.aux_le_lem_9547 (U.slice a) L x
    push_cast
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs20
