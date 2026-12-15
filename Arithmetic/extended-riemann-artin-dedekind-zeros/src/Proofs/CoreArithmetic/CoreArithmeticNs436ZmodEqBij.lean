module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.ConvexMeasure.CoreArithmeticNs2200FlatConvexMeasureMem
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem zmod_eq_of_bij_lem_22 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => IsZmodZmodEqPred20 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [IsZmodZmodEqPred20] using this
  · funext i
    simp [IsZmodZmodEqPred20]

theorem core_arithmetic_prop_of_log_zmod_lem {sc : CoreArithmeticNs3364} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : ConvexMeasureNs1988 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (h_step_hyp_43780 : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_log_le_hyp_734 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.ConvexMeasureNs1206 sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.ConvexMeasureNs1206 sc (Q k) (p (Sum.inl k.1))) :
    Le CutOutInWeight.CoreArithmeticNs162.IsZmodZmodPropPred14 (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let CoreArithmeticNs2378 : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (CoreArithmeticNs2378 k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let matrixLinearDef_602 : ∀ k, w.ConvexMeasureNs1206 sc (CoreArithmeticNs2378 k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.ConvexMeasureNs1206 sc (CoreArithmeticNs2378 k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.ConvexMeasureNs1206 sc (CoreArithmeticNs2378 (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have h_step_hyp_45434 : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ CoreArithmeticNs2378 k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact h_step_hyp_43780 j
  have h_log_le_hyp_120 : ∀ k, lo ≤ Real.log (CoreArithmeticNs2378 k) ∧ Real.log (CoreArithmeticNs2378 k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact h_log_le_hyp_734 j
  have h_step_hyp_41426 := h CoreArithmeticNs2378 h_step_hyp_45434 h_log_le_hyp_120 matrixLinearDef_602
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (ConvexMeasureNs1482.IsZmodPropPred4 d.symm CoreArithmeticNs2378).symm
  have h3 := convex_measure_eq_lem_4032 h_step_hyp_41426 e
  have hfst : ∀ (pr : (∀ a, ZMod (CoreArithmeticNs2378 (d (Sum.inl a)))) × (∀ b, ZMod (CoreArithmeticNs2378 (d (Sum.inr b)))))
      (mvpoly_poly_det_exists_lem_2 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (IsZmodZmodEqPred20 (e pr) mvpoly_poly_det_exists_lem_2)).1 = CutOutInWeight.CoreArithmeticNs162.IsZmodZmodPropPred14 (Q := Q) pr.1 mvpoly_poly_det_exists_lem_2 := by
    intro pr mvpoly_poly_det_exists_lem_2
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((ConvexMeasureNs1482.IsZmodPropPred4 d.symm CoreArithmeticNs2378).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((mvpoly_poly_det_exists_lem_2 (d (Sum.inl a))).val : ZMod (CoreArithmeticNs2378 (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun (B : ∀ a, ZMod (Q a)) (mvpoly_poly_det_exists_lem_2 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      CutOutInWeight.CoreArithmeticNs162.IsZmodZmodPropPred14 (Q := Q) B mvpoly_poly_det_exists_lem_2)
    (fun mvpoly_poly_det_exists_lem_2 => zmod_eq_of_bij_lem_22 (fun a : σ₁ × Fin N => mvpoly_poly_det_exists_lem_2 (Sum.inl a.1, a.2))) hfst h3
  have hn : PolynomialRingsNs52.MatrixLinearExpansionNs (push (tensorLiouvilleDef_10 e (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (matrixLinearDef_602 k).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) 0 := by
    intro X hX
    have h_step_hyp_31246 : push (tensorLiouvilleDef_10 e (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (matrixLinearDef_602 k).toArtinGaloisNs814.toConvexMeasureNs1988)) =
        CoreArithmeticNs2200.IsZmodZmodPropPred18 d (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (matrixLinearDef_602 k).toArtinGaloisNs814.toConvexMeasureNs1988) := by
      unfold CoreArithmeticNs2200.IsZmodZmodPropPred18
      congr 1
      exact CoreArithmeticNs2200.convex_measure_eq_lem_5442 (CoreArithmeticNs2200.convex_measure_eq_lem_1668 d).symm _ _ _
    rw [h_step_hyp_31246, CoreArithmeticNs2200.convex_measure_eq_of_zmod_lem_182 d (fun k => (matrixLinearDef_602 k).toArtinGaloisNs814.toConvexMeasureNs1988) X hX]
    exact le_of_eq (dist_self _)
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_472 h4 hn
  exact polynomial_rings_prop_lem_1776 core_arithmetic_eq_lem_23628 (le_of_eq (by ring))

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
