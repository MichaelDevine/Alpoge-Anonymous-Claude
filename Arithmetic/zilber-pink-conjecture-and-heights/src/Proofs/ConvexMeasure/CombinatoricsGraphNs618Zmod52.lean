module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEqZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart22
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1126
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
open AnalyticZeroFree.Cone.ConvexMeasureNs1348 AnalyticZeroFree.Cone.ConvexMeasureNs794 AnalyticZeroFree.ConvexMeasureNs1962

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : towerBound → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : towerBound → ZMod (p ^ n)}

def zmodDef_52 (S : WittSubspaceNs1120 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : towerBound → ZMod (p ^ n)) : CurveReduction p W.M :=
  zmodDef_324 N fun w => zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def IsCardSumPrimeEqZeroPred (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m))

theorem sum_mem_of_card_lem_16 (hW : IsConvexMeasureIffPred8) (ha : ∀ w, ConvexMeasureNs1910 n (a w)) (hc : ∀ w, ConvexMeasureNs1910 n (c w))
    (hac : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (h_step_hyp_43784 : primeZmodDef_24 p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) (hy₀ : ConvexMeasureConeNs14 y₀ ∧ ConvexMeasureConeNs2 Z y₀) (core_arithmetic_eq_lem_15176 : v ∉ N) (hF : ConvexMeasureNs2250 E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : towerBound → Δ'} (hZ' : Indep L Z') :
    t * mass_2 p n (primeSumZmodDef_8 N a c) +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) +
        N.card * t * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) y₀ - 3 * t * IsCardSumPrimeEqZeroPred p n N a c / (N.card - 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (zmodDef_52 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨CoreArithmeticNs2718, h_eq_hyp_3408⟩ := zmod_le_of_card_lem S (y₀ := y₀) hW ha hc hac hk hE core_arithmetic_eq_lem_15176 hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * mass_2 p n (primeSumZmodDef_8 N a c) +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N (a - c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) +
        N.card * t * tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) y₀ - 3 * t * IsCardSumPrimeEqZeroPred p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := convex_measure_prop_of_zmod_lem_242 N fun w => zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : zmodDef_52 S n N a c y₀ E₁ E₂ = zmodDef_324 N fun w => zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := zmodDef_324 N fun w => zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with h_step_hyp_46598
  set x := t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z') with h_step_hyp_6264
  have hs : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v ∉ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := (Finset.mem_map' _).not.mpr core_arithmetic_eq_lem_15176
  have hfh : h.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        zmodDef_6 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [h_step_hyp_46598, convex_measure_prop_of_zmod_lem_106]
    have hw := convex_measure_eq_of_card_zmod_lem_2 S hW ha hc hac hk hE IsConvexMeasureExistsPred82 (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [h_step_hyp_43784] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ zmodDef_6 p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, h_step_hyp_14068⟩ : ∃ R, R = √(2 * n * (zmodDef_38 p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (CoreArithmeticNs2718 * δ + (norm_integral_eq_of_measurable_lem h + cc * δ) * (cc * δ) +
      norm_integral_eq_of_measurable_lem x * (√(cc * δ * (2 * norm_integral_eq_of_measurable_lem h + cc * δ)) + cc * δ)) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_step_hyp_16730, prop_fld_1338, hUc, hlo, hst, hint, polynomial_rings_eq_lem_148, -, hconst, -⟩ :=
      MeasurableDisjointZmodStruct hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, ConvexMeasureNs1910 n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, ConvexMeasureNs1910 n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, val_fld_2332, hfin, h_step_hyp_26934, h_step_hyp_16176⟩ := convex_measure_prop_of_measurable_disjoint_lem S hW ha' hc' hint hk hE h_step_hyp_16730 prop_fld_1338 hUc
      (fun v _ m i => hconst v m i) IsConvexMeasureExistsPred82 (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_deg_hyp_4⟩ := zmod_prop_of_measurable_disjoint_lem S hW hk hE h_step_hyp_16730 prop_fld_1338 hUI γ hγ hφ
    have core_arithmetic_le_lem_6836 := h_eq_hyp_3408 δ hδ hδ1 ι U a' c' γ φ h_step_hyp_16730 prop_fld_1338 hUc hlo hst hint polynomial_rings_eq_lem_148 hγ hφ val_fld_2332
    have H' := convex_measure_prop_of_zmod_lem_242 N fun w => zmodDef_164 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' h_step_hyp_16176
    set h' := zmodDef_324 N fun w => zmodDef_164 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with h_step_hyp_24626
    set η := zmodDef_332 S n N U γ φ E₁ E₂ ⊞₂ zmodDef_324 N fun _ => y₀ with h_step_hyp_62146
    have hA : norm_integral_eq_of_measurable_lem η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x (zmodDef_20 S n N (U q.2) q.1 E₁ E₂) +
          tensorLiouvilleDef_126 x (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + tensorLiouvilleDef_126 x ((N.card : ℝ≥0) • y₀)) ≤
        ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v =>
          zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
            (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) η + ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x η := by
      have h1 := h_step_hyp_16176 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_deg_hyp_4 (insert (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))) (Function.update (fun v =>
        zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x)
      have h3 := ConvexMeasureNs1422.convex_measure_le_lem_2942 (insert (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))) (Function.update (fun v =>
        zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x) hsfin (convex_measure_prop_of_zmod_lem_242 N fun _ => y₀).fin
      simp only [convex_measure_eq_lem_722 hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [card_eq_lem_232, ConvexMeasureNs1422.convex_measure_eq_zero_lem_108] at h3
      rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_108] at h2
      rw [card_eq_lem_232] at h1
      rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_step_hyp_62146,
        h_step_hyp_26934 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [card_eq_lem_232]
      linarith
    have hD : norm_integral_eq_of_measurable_lem η ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v =>
        zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) η := by
      have h1 := h_step_hyp_16176 ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_deg_hyp_4 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v =>
        zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀)
      have h3 := ConvexMeasureNs1422.convex_measure_le_lem_2942 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v =>
        zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) hsfin (convex_measure_prop_of_zmod_lem_242 N fun _ => y₀).fin
      rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))), h_step_hyp_62146,
        h_step_hyp_26934 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p),
        dist (zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀)
          (zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
      have := card_sum_le_of_abs_zmod_lem S (N := N) ha hc ha' hc' hE hδ.le polynomial_rings_eq_lem_148 y₀
      rw [h_step_hyp_14068]
      exact this
    have hρ : dist (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, h_step_hyp_62146, h_step_hyp_26934 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero, h_step_hyp_14068]
      exact convex_measure_prop_of_abs_zmod_lem S hW ha hc hac ha' hc' hint hE hδ.le polynomial_rings_eq_lem_148 _
    have hcon := convex_measure_le_lem_3702 (h := h) H' hfin (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) x hA
    have hdi := sum_le_lem_1126 H H' hfin hD
    have h_step_hyp_32114 := H.integral_le_lem H'
    beta_reduce at hdi h_step_hyp_32114
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have h_le_hyp_3060 : 0 ≤ R := h_step_hyp_14068 ▸ Real.sqrt_nonneg _
    have h_le_hyp_11494 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have h_lt_hyp_894 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have h_step_hyp_42596 : 0 ≤ cc * δ := by rw [he]; positivity
    have h_le_hyp_8626 : norm_integral_eq_of_measurable_lem η ≤ norm_integral_eq_of_measurable_lem h + R * (2 * N.card * δ) ∧ norm_integral_eq_of_measurable_lem h ≤ norm_integral_eq_of_measurable_lem η + R * (2 * N.card * δ) := by
      rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← ConvexMeasureNs1422.convex_measure_eq_lem_4080 h (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have matrix_linear_le_lem_2088 := dist_comm (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
      constructor <;> linarith
    have h_card_le_hyp_116 : norm_integral_eq_of_measurable_lem h' ≤ norm_integral_eq_of_measurable_lem h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have matrix_linear_le_lem_2088 := dist_comm h h'
      unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
      linarith
    have d1 : norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem η ≤ cc * δ := by rw [he]; linarith [h_le_hyp_8626.2]
    have witt_subspace_eq_lem_2272 : norm_integral_eq_of_measurable_lem h' ^ 2 - norm_integral_eq_of_measurable_lem η ^ 2 ≤ cc * δ * (2 * norm_integral_eq_of_measurable_lem h + cc * δ) := by
      have d2 : 0 ≤ norm_integral_eq_of_measurable_lem h' + norm_integral_eq_of_measurable_lem η := add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
      have d3 : norm_integral_eq_of_measurable_lem h' + norm_integral_eq_of_measurable_lem η ≤ 2 * norm_integral_eq_of_measurable_lem h + cc * δ := by rw [he]; linarith [h_le_hyp_8626.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 h_step_hyp_42596]
    have witt_subspace_eq_lem_3180 := Real.sqrt_le_sqrt witt_subspace_eq_lem_2272
    have witt_subspace_le_lem_560 : dist η h ≤ √(cc * δ * (2 * norm_integral_eq_of_measurable_lem h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_left witt_subspace_le_lem_560 (convex_measure_eq_zero_lem_728 x)
    have val_mem_lem_44 : norm_integral_eq_of_measurable_lem η * (norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem η) ≤ (norm_integral_eq_of_measurable_lem h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (convex_measure_eq_zero_lem_728 η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [h_le_hyp_8626.1]) h_step_hyp_42596)
    have hgs : sumIntegralDef_4 p n N a c = IsCardSumPrimeEqZeroPred p n N a c := rfl
    rw [hgs] at core_arithmetic_le_lem_6836
    linarith only [hcon, core_arithmetic_le_lem_6836, core_arithmetic_eq_lem_5898, val_mem_lem_44, hT]
  have hc : Continuous fun δ : ℝ => T - (CoreArithmeticNs2718 * δ + (norm_integral_eq_of_measurable_lem h + cc * δ) * (cc * δ) +
      norm_integral_eq_of_measurable_lem x * (√(cc * δ * (2 * norm_integral_eq_of_measurable_lem h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (CoreArithmeticNs2718 * δ + (norm_integral_eq_of_measurable_lem h + cc * δ) * (cc * δ) +
      norm_integral_eq_of_measurable_lem x * (√(cc * δ * (2 * norm_integral_eq_of_measurable_lem h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end AnalyticZeroFree.Cone
