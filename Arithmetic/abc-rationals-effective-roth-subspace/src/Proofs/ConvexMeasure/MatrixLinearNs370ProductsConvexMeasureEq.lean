module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmodLe
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Products
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, towerBound → Γ α} {x y V : σ → W.M.F}
theorem convex_measure_eq_lem_5348 (h : CombinatoricsGraphNs454 Z) (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) (hV : ∀ α, ConvexMeasureConeNs14 (V α) ∧ ConvexMeasureConeNs2 (Z α) (V α))
    (hs : ∀ α, ConvexMeasureConeNs14 (x α ⊞₂ V α)) (t : ℝ≥0) :
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ t • core_arithmetic_prop_lem_1546 Finset.univ V = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit (Loc.coreArithmeticDef_34 h.1)
  rw [convex_measure_eq_lem_336]
  refine (sum_eq_lem_2354 h ind.symm (fun α => (abs_exists_lem_396 (x α) (V α)).abs_mem_lem_326) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (closed_abs_eq_lem_2 Z').1.zero (closed_abs_eq_lem_2 Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨convex_measure_prop_lem_88 (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.convex_measure_eq_zero_lem_634 ((hx α).2.convex_measure_eq_lem_4508 (h.1 α)) hu,
      (hV α).1.convex_measure_eq_zero_lem_634 ((hV α).2.convex_measure_eq_lem_4508 (h.1 α)) hu⟩) a b,
    (closed_abs_eq_lem_2 _).1.box _ ((closed_abs_eq_lem_2 _).1.smul a _ (hx α).2) _ ((closed_abs_eq_lem_2 _).1.smul b _ (hV α).2)⟩

theorem convex_measure_prop_lem_1748 (h : CombinatoricsGraphNs454 Z) (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) (hy : ∀ α, ConvexMeasureConeNs14 (y α) ∧ ConvexMeasureConeNs2 (Z α) (y α))
    (hV : ∀ α, ConvexMeasureConeNs14 (V α) ∧ ConvexMeasureConeNs2 (Z α) (V α)) (matrixLinearDef_1608 : ∀ α, ConvexMeasureConeNs14 (x α ⊞₂ V α)) (IsMatrixSumEqPred2 : ∀ α, ConvexMeasureConeNs14 (y α ⊞₂ V α))
    (sum_ne_zero_of_abs_lem : ∀ α, MatrixLinearExpansionNs (V α) (x α) (y α)) : MatrixLinearExpansionNs (core_arithmetic_prop_lem_1546 Finset.univ V) (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ y) := by
  refine tendsto_iff_lem.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => tendsto_iff_lem.1 (sum_ne_zero_of_abs_lem α)))
  rw [convex_measure_eq_lem_5348 h hx hV matrixLinearDef_1608, convex_measure_eq_lem_5348 h hy hV IsMatrixSumEqPred2]
  exact sum_le_lem_206 _ _ _

theorem convex_measure_eq_lem_7576 {Δ Θ : Type} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : ConvexMeasureConeNs14 V)
    (hV : ConvexMeasureConeNs2 Y V) (h_step_hyp_60028 : ConvexMeasureConeNs2 Y' Ξ) (hx : ConvexMeasureConeNs2 Y' x) (hy : ConvexMeasureConeNs2 Y' y) : convexMeasureDef_746 (V ⊞₂ Ξ) x y = convexMeasureDef_746 Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (closed_abs_eq_lem_2 Y).1.smul t _ hV
  have h_step_hyp_60028 := (closed_abs_eq_lem_2 Y').1.smul t _ h_step_hyp_60028
  have split : ∀ z : W.M.F, ConvexMeasureConeNs2 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 z, convex_measure_eq_lem_5090 z, (convex_measure_eq_lem_3186 h hN hV h_step_hyp_60028 hz).2]
  rw [split x hx, split y hy, (convex_measure_eq_lem_3186 h hN hV ((closed_abs_eq_lem_2 Y').1.box _ hx _ h_step_hyp_60028) ((closed_abs_eq_lem_2 Y').1.box _ hy _ h_step_hyp_60028)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem convex_measure_eq_of_zmod_lem_14 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (matrixDerivDef_4 W n E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W n E) := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  exact (convex_measure_prop_of_zmod_lem_252 (D := D) hE hB).2.1

theorem convex_measure_eq_of_zmod_lem_624 {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) x) (hy : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) y) :
    convexMeasureDef_746 (zmodDef_30 W n E) x y = convexMeasureDef_746 (zmodDef_30 W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D hE
  have IsMvpolyPolyMvpolyLePred2 := fun α => convex_measure_eq_of_zmod_lem_14 (W := W) ((convex_measure_iff_lem_316.1 hE).1 α)
  have split : zmodDef_30 W n E = (core_arithmetic_prop_lem_1546 (Finset.univ.map i)ᶜ fun α => matrixDerivDef_4 W n (E α)) ⊞₂ zmodDef_30 W n (E ∘ i) := by
    rw [zmodDef_30, zmodDef_30, ← Finset.union_compl (Finset.univ.map i), h.flat.core_arithmetic_eq_of_disjoint_lem_6 disjoint_compl_right fun α _ => h.IsMvpolyPolyMvpolyLePred2 α,
      h.flat.core_arithmetic_eq_lem_5520 i fun β _ => h.IsMvpolyPolyMvpolyLePred2 _, convex_measure_eq_lem_5090]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    core_arithmetic_eq_of_zmod_lem_44 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact convex_measure_eq_lem_7576 ind (h.coreArithmeticDef_824 _ (h.flat.core_arithmetic_mem_lem_430 fun α _ => h.IsMvpolyPolyMvpolyLePred2 α))
    ((closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α hα => (IsMvpolyPolyMvpolyLePred2 α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun β _ => (IsMvpolyPolyMvpolyLePred2 (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem IsMvpolyPolyEqPred34 {E L : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) (hL : ConvexMeasureFramesNs2 E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i)) (t : ℝ≥0) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • zmodDef_30 W n E =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 (Finset.range n) fun i =>
        D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_58 p i ∘ L α) ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := by
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D (hL.deriv_norm_eventually_lem hE)
  have low : ∀ i ∈ Finset.range n, t • IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.convex_measure_eq_lem_4638 (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← card_eq_lem_654, convex_measure_eq_lem_4892 hE, convex_measure_eq_lem_336,
    ← h.flat.convex_measure_eq_lem_5844 (fun α _ => h.convexMeasureDef_818 (hγ α) α) fun _ _ => h.flat.core_arithmetic_mem_lem_430 low]
  exact convex_measure_eq_lem_5068 fun α _ => (h.flat.convex_measure_eq_lem_5844 (fun i hi => h.zmod_eq_of_measurable_lem_2 (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem convex_measure_eq_of_matrix_zmod_lem_14 {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i)) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (IsBijZmodZmodLtPred (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have statement_type_bridge := convex_measure_eq_of_matrix_zmod_lem_2 E hg
  refine convex_measure_iff_lem_332 (t := Fintype.card σ * t) ?_
  rw [IsMvpolyPolyEqPred34 hE (convex_measure_eq_of_matrix_zmod_lem E hg) hγ, IsMvpolyPolyEqPred34 hE statement_type_bridge hγ]
  refine convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_lem_5068 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := sum_zmod_eq_lem_44 hi (g α)
  have ind : Indep (zmodZmodDef_58 p i ∘ IsBijZmodZmodLtPred (g α) E) (IsZmodZmodLePred i E) := (convex_measure_le_lem_2128 (statement_type_bridge.deriv_norm_eventually_lem hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((statement_type_bridge i hi.le ω ω').2 (congrFun e))
  rw [← convex_measure_eq_lem_4232 (D.eqv _ (hγ α i)) (D.abs_eq_lem_1510 (hγ α i) (ht α i hi))
    ((convex_measure_iff_lem_316.1 (combinatorics_graph_lt_lem_636 (statement_type_bridge.deriv_norm_eventually_lem hE))).1 (α, ⟨i, hi⟩)) ind κ, convex_measure_eq_of_zmod_lem_206 _ _ hi]
  exact congrArg (fun e => D.zmod_eq_of_measurable_lem_2 (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem convex_measure_eq_of_matrix_zmod_lem_12 {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (x α))
    (h : ∀ α, MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (x α) (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))) (hp : 3 ≤ p) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ x)
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (IsBijZmodZmodLtPred (g α) E)) := by
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := convex_measure_iff_lem_316.1 ((convex_measure_eq_of_matrix_zmod_lem E hg).deriv_norm_eventually_lem hE)
  have IsCombinatoricsGraphLePred60 := fun α => ((h α).zmodZmodDef_58 (deriv_norm_eventually_lem α) hp (hγ α)).1
  have ny := fun α => ((MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))).zmodZmodDef_58 (deriv_norm_eventually_lem α) hp (hγ α)).1
  have := convex_measure_prop_lem_1748 ind (fun α => ⟨by simpa using IsCombinatoricsGraphLePred60 α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (convex_measure_eq_lem_2480 (hγ α)).eqv.polynomial_rings_exists_lem (deriv_norm_eventually_lem α)⟩) (fun α => convex_measure_eq_of_zmod_lem_14 (deriv_norm_eventually_lem α))
    (fun α => by simpa using IsCombinatoricsGraphLePred60 α 1) (fun α => by simpa using ny α 1) h
  refine MatrixLinearExpansionNs.trans ?_ (convex_measure_eq_of_matrix_zmod_lem_14 hE hg hγ)
  rwa [← (convex_measure_eq_of_matrix_zmod_lem E hg).mvpolyPolyDef_418 hE]

end PlacedTensorLiouville.MatrixLinearNs370
