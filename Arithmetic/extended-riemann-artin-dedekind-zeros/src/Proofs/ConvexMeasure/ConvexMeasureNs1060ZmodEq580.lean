module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_eq_lem_580 {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, ConvexMeasureNs1988 w (ZMod (Q s)))
    (X : towerBound → ∀ s, ZMod (Q s)) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X := by
  have hZ' := (convex_measure_iff_lem_316 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨convex_measure_mem_lem_406 w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := convex_measure_eq_lem_4132 hK hmem
  have hL : (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inl i)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X = core_arithmetic_prop_lem_1546 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem zmod_eq_lem_418 {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    CoreArithmeticNs118 (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => IsZmodZmodEqPred20 z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // IsZmodZmodEqPred20 z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [IsZmodZmodEqPred20]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [IsZmodZmodEqPred20]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance h_step_hyp_27012 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem convex_measure_prop_of_zmod_lem_68 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, ConvexMeasureNs1988 w (ZMod (Q s))) (y : ConvexMeasureNs1988 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (IsZmodZmodEqPred20 b.1 d.1, IsZmodZmodEqPred20 b.2 d.2))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inl α)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => F (Sum.inr α))) y δ) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 F)
      (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X h_log_hyp_334 => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => IsZmodZmodEqPred20 a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : MatrixLinearNs1134 (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ h_log_hyp_334
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h_log_hyp_334
    have hA' : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (A o) (X o)) :=
      convex_measure_eq_lem_5558 (zmod_eq_lem_418 (Q := Q) (q := Sum.elim q q')) _ h_log_hyp_334
    rw [← zmod_eq_lem_580 F A hA, ← zmod_eq_lem_580 F (fun o => IsZmodZmodEqPred20 (A o) (X o)) hA']
    exact key

end ArtinDedekindLSeries.ConvexMeasureNs1060
