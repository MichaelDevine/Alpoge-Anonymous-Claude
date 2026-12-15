module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1090

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem sqrt_sum_eq_lem {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {G : ∀ α, ConvexMeasureNs1988 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X h_log_hyp_334 => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, towerBound → Γ α × Δ α := fun α o => (A o α, X o α) with h_step_hyp_32496
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h_step_hyp_21332 : MatrixLinearNs1134 fun o α => Z α o :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) _ h_log_hyp_334
    obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 h_step_hyp_21332
    have hA : ∀ α, MatrixLinearNs1134 fun o => A o α := fun α =>
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Γ α) (Φ := Δ α)) _ (IsConvexMeasureExistsPred82 α)
    have hX : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α =>
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := Γ α) (Γ := Δ α)) _ (IsConvexMeasureExistsPred82 α)
    have hM : ∀ α, MatrixLinearNs1134 fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : MatrixLinearNs1134 fun o => (act α (A o α) (X o α), X o α) :=
        PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg)) _ (IsConvexMeasureExistsPred82 α)
      exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Γ α) (Φ := Δ α)) _ hp
    have h_step_hyp_16352 : ∀ α, IsConvexMeasureEqPred184 (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have h_sum_eq_hyp_30 : ∀ α, IsConvexMeasureEqPred184 (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have h_step_hyp_32542 : ∀ α, IsConvexMeasureEqPred184 (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [h_step_hyp_32496] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ absDef_476 w.A (Z α) := fun α =>
      ⟨ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 (h_step_hyp_16352 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have core_arithmetic_eq_lem_15176 : ∀ α, (G α).Y (fun o => X o α) ∈ absDef_476 w.A (Z α) := fun α =>
      ⟨ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 (h_sum_eq_hyp_30 α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ absDef_476 w.A (Z α) := fun α =>
      ⟨ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 (h_step_hyp_32542 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ absDef_476 w.A (Z α), ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z α) y := fun α y hy =>
      ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : towerBound => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 h_step_hyp_26658.1)
    have hC : ∀ α, ConvexMeasureConeNs22 (absDef_476 w.A (Z α)) := fun α => core_arithmetic_mem_lem_642 w.A (Z α)
    have hr1 := (sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658 hI hC hN hu core_arithmetic_eq_lem_15176 (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)
      (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)).2.2.2
    have norm_le_lem_480 := (sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658 hI hC hN hu' core_arithmetic_eq_lem_15176 (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)
      (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)).2.2.2
    have hd := (sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658 hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (core_arithmetic_eq_lem_15176 α)) (fun α => (hC α).box _ (hu' α) _ (core_arithmetic_eq_lem_15176 α))
      (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _) (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 (w := w) _)).2.1
    simp only [convex_measure_eq_lem_2852, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => (G α).Y fun o => X o α))
      ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, norm_le_lem_480]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (IsConvexMeasureExistsPred82 α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1090
