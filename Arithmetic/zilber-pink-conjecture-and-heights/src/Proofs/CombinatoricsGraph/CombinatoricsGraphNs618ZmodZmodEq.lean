module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod194
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumEq394
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticAbs
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.CombinatoricsGraphNs152
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree

def IsZmodZmodEqPred8 {σ : Type} {P n : ℕ} (ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P) (α : σ) : towerBound → Fin n → ZMod P :=
  fun ω k => ConvexMeasureNs1494 ω k α

def zmodDef_326 (w : CombinatoricsGraphNs232) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, towerBound → ZMod (q α)) (ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ⊞₂
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)


theorem combinatorics_graph_prop_lem_1208 {Y : Type} [MulAction (↥convexMeasureDef_312) Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
    [IsIsometricSMul (↥convexMeasureDef_312) Y] [SMulCommClass (↥convexMeasureDef_312) ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x y : Y}
    (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x) (hy : MatrixLinearNs370.ConvexMeasureConeNs2 Z y) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (x ⊞₂ y) := by
  intro g hg
  rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem combinatorics_graph_prop_lem_1272 {Y : Type} [MulAction (↥convexMeasureDef_312) Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
    [IsIsometricSMul (↥convexMeasureDef_312) Y] [SMulCommClass (↥convexMeasureDef_312) ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x : Y} (c : ℝ≥0)
    (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem combinatorics_graph_eq_lem_1940 {Γ Δ : Type} (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem combinatorics_graph_eq_lem_5056 {Γ Δ : Type} (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem combinatorics_graph_eq_lem_5274 {Γ Δ : Type} (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem combinatorics_graph_eq_lem_2018 {σ : Type} {Γ : σ → Type} (Z : ∀ α, towerBound → Γ α) (α : σ) :
    IsConvexMeasureEqPred184 (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem combinatorics_graph_eq_lem_4266 {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => c • u i := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5054, ih]

theorem combinatorics_graph_eq_of_zmod_lem_100 {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (hW : MatrixLinearNs1134 ConvexMeasureNs1494) : MatrixLinearNs1134 fun ω α => IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω := by
  have := hW.comp (convex_measure_eq_lem_4216 (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem combinatorics_graph_eq_zero_lem_178 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) :
    (IsMvpolyPolyIdealEqZeroPred12 W Z).integrable_integral_eq_of_tendsto_lem = 0 := (W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h)).1

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem IsMvpolyPolyEqPred34 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P]
    {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) :
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 ConvexMeasureNs1494 =
      core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494) := by
  classical
  obtain ⟨h_step_hyp_11428, h_prod_eq_hyp_8, hI⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  obtain ⟨h_step_hyp_7040, hXI⟩ := convex_measure_iff_lem_316.mp h_step_hyp_11428
  have hB := combinatorics_graph_eq_of_zmod_lem_54 h_le_hyp_4652
  have h_le_hyp_13994 : ∀ α, Loc (X α) := hXI.1
  have h_cont_hyp_40 : ∀ α, IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (X α) := fun α =>
    combinatorics_graph_eq_lem_1940 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_hyp_53104 : ∀ α, Loc (zmodZmodDef_194 (Ω α) (v α) (X α)) := fun α =>
    (h_le_hyp_13994 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_hyp_58730 : CombinatoricsGraphNs454 fun α => zmodZmodDef_194 (Ω α) (v α) (X α) :=
    core_arithmetic_eq_lem_23552 hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_hyp_53648, h_step_hyp_44304⟩ := convex_measure_iff_lem_316.mp (combinatorics_graph_eq_of_zmod_lem_100 h_prod_eq_hyp_8)
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)) := by
    rw [← zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_58730 h_step_hyp_53104]
    simp only [coreArithmeticDef_1216, Pi.one_apply, one_smul]
  have h_le_hyp_1532 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 ConvexMeasureNs1494 = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) := by
    have h := zmod_exists_lem_20 w.A.toConvexMeasureNs210 h_step_hyp_44304 h_step_hyp_44304.1
    simp only [coreArithmeticDef_1216, Pi.one_apply, one_smul] at h
    rw [h]
    refine convex_measure_eq_lem_5488 ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [h_step_hyp_47076, h_le_hyp_1532, combinatorics_graph_eq_lem_4266]
  have h_step_hyp_49276 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) (S α (X α)) := fun α => (hS α).polynomial_rings_exists_lem (h_step_hyp_7040 α)
  have h_mem_hyp_2876 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) :=
    fun α => combinatorics_graph_prop_lem_1272 _ ((convex_measure_eq_lem_6708 (h_step_hyp_53104 α)).mono (h_cont_hyp_40 α))
  have h1 := (sum_eq_lem_394 w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
    (fun α => ⟨h_step_hyp_49276 α, hS0 α _ (h_step_hyp_7040 α)⟩)
    (fun α => ⟨h_mem_hyp_2876 α, by rw [FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_53104 α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (sum_eq_lem_394 w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
    (x' := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))
    (fun α => ⟨(combinatorics_graph_prop_lem_1208 (h_step_hyp_49276 α) (h_mem_hyp_2876 α)).mono (combinatorics_graph_eq_lem_5056 _ _), by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hS0 α _ (h_step_hyp_7040 α), FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_53104 α)]; simp⟩)
    (fun α => ⟨(convex_measure_eq_lem_6708 (h_step_hyp_44304.1 α)).mono (combinatorics_graph_eq_lem_5274 _ _), combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_44304.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem log_sum_eq_of_zmod_lem_2 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P]
    {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) ^ 2 = ∑ α, (norm_integral_eq_of_measurable_lem (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨h_step_hyp_11428, h_prod_eq_hyp_8, hI⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  obtain ⟨h_step_hyp_7040, hXI⟩ := convex_measure_iff_lem_316.mp h_step_hyp_11428
  have hB := combinatorics_graph_eq_of_zmod_lem_54 h_le_hyp_4652
  have h_le_hyp_13994 : ∀ α, Loc (X α) := hXI.1
  have h_cont_hyp_40 : ∀ α, IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (X α) := fun α =>
    combinatorics_graph_eq_lem_1940 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_hyp_53104 : ∀ α, Loc (zmodZmodDef_194 (Ω α) (v α) (X α)) := fun α =>
    (h_le_hyp_13994 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_hyp_53648, h_step_hyp_44304⟩ := convex_measure_iff_lem_316.mp (combinatorics_graph_eq_of_zmod_lem_100 h_prod_eq_hyp_8)
  have h_mem_hyp_3396 : ∀ α, IsConvexMeasureEqPred184 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) ConvexMeasureNs1494 := fun α ω ω' h => by
    funext k
    simp only [IsZmodZmodEqPred8, h]
  have h_integrable_hyp_174 : ∀ α, Indep (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) := fun α => hI.mono (combinatorics_graph_eq_lem_2018 X α) (h_mem_hyp_3396 α)
  have h_step_hyp_49276 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) (S α (X α)) := fun α => (hS α).polynomial_rings_exists_lem (h_step_hyp_7040 α)
  have h_mem_hyp_2876 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) :=
    fun α => combinatorics_graph_prop_lem_1272 _ ((convex_measure_eq_lem_6708 (h_step_hyp_53104 α)).mono (h_cont_hyp_40 α))
  have h_eq_hyp_4536 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ∧
      (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨combinatorics_graph_prop_lem_1208 ((combinatorics_graph_prop_lem_1208 (h_step_hyp_49276 α) (h_mem_hyp_2876 α)).mono (combinatorics_graph_eq_lem_5056 _ _))
      ((convex_measure_eq_lem_6708 (h_step_hyp_44304.1 α)).mono (combinatorics_graph_eq_lem_5274 _ _)), by
      unfold zmodDef_326
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_1062, hS0 α _ (h_step_hyp_7040 α), FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_53104 α),
        combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_44304.1 α)]
      simp⟩
  have h := (sum_eq_lem_394 w.A hB h_eq_hyp_4536 h_eq_hyp_4536).2.1
  rw [← convex_measure_eq_zero_lem_266, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [convex_measure_eq_zero_lem_266]
  unfold zmodDef_326
  have h0 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) (h_integrable_hyp_174 α) (combinatorics_graph_prop_lem_1208 (h_step_hyp_49276 α) (h_mem_hyp_2876 α))).2
  have e1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [convex_measure_eq_lem_5852 (h_step_hyp_53104 α), MatrixLinearNs1134.H (combinatorics_graph_prop_of_zmod_lem_44 (hq α) (h_step_hyp_7040 α)), ZMod.card]
  have e2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) ^ 2 = n * Real.log P := by
    rw [convex_measure_eq_lem_5852 (h_step_hyp_44304.1 α), MatrixLinearNs1134.H (h_step_hyp_53648 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, h0, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem combinatorics_graph_prop_of_log_prime_lem_6 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod (P : ℕ)} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_le_hyp_10768 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvpolyPolyDef_12 (X α) (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ σ₀)
    (k : Fin n) (g : ↥convexMeasureDef_312) (hg : (∀ α, convex_measure_eq_lem_1760 g (X α) = mvpolyPolyDef_12 (X α) fun ω => ((ConvexMeasureNs1494 ω k α).val : ℤ)) ∧ convex_measure_eq_lem_1760 g ConvexMeasureNs1494 = ConvexMeasureNs1494) :
    dist (g • core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * coreArithmeticDef_620 (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨h_step_hyp_11428, h_prod_eq_hyp_8, hI⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  obtain ⟨h_step_hyp_7040, hXI⟩ := convex_measure_iff_lem_316.mp h_step_hyp_11428
  have hB := combinatorics_graph_eq_of_zmod_lem_54 h_le_hyp_4652
  have h_le_hyp_13994 : ∀ α, Loc (X α) := hXI.1
  have h_cont_hyp_40 : ∀ α, IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (X α) := fun α =>
    combinatorics_graph_eq_lem_1940 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_hyp_53104 : ∀ α, Loc (zmodZmodDef_194 (Ω α) (v α) (X α)) := fun α =>
    (h_le_hyp_13994 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_step_hyp_53648, h_step_hyp_44304⟩ := convex_measure_iff_lem_316.mp (combinatorics_graph_eq_of_zmod_lem_100 h_prod_eq_hyp_8)
  have h_mem_hyp_3396 : ∀ α, IsConvexMeasureEqPred184 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) ConvexMeasureNs1494 := fun α ω ω' h => by
    funext k
    simp only [IsZmodZmodEqPred8, h]
  have h_integrable_hyp_174 : ∀ α, Indep (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) := fun α => hI.mono (combinatorics_graph_eq_lem_2018 X α) (h_mem_hyp_3396 α)
  have h_step_hyp_49276 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) (S α (X α)) := fun α => (hS α).polynomial_rings_exists_lem (h_step_hyp_7040 α)
  have h_mem_hyp_2876 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) :=
    fun α => combinatorics_graph_prop_lem_1272 _ ((convex_measure_eq_lem_6708 (h_step_hyp_53104 α)).mono (h_cont_hyp_40 α))
  have h_eq_hyp_4536 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ∧
      (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α).integrable_integral_eq_of_tendsto_lem = 0 := fun α =>
    ⟨combinatorics_graph_prop_lem_1208 ((combinatorics_graph_prop_lem_1208 (h_step_hyp_49276 α) (h_mem_hyp_2876 α)).mono (combinatorics_graph_eq_lem_5056 _ _))
      ((convex_measure_eq_lem_6708 (h_step_hyp_44304.1 α)).mono (combinatorics_graph_eq_lem_5274 _ _)), by
      unfold zmodDef_326
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_1062, hS0 α _ (h_step_hyp_7040 α), FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_53104 α),
        combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_44304.1 α)]
      simp⟩
  set MatrixLinearNs2518 : σ → towerBound → ℤ := fun α ω => ((ConvexMeasureNs1494 ω k α).val : ℤ) with h_step_hyp_8462
  set c : ℝ := σ₀ + n * (2 * coreArithmeticDef_620 (2 * τ) T) with hc
  have h_mem_hyp_906 : ∀ α, convex_measure_eq_lem_1760 g (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) = IsZmodZmodEqPred8 ConvexMeasureNs1494 α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [convex_measure_eq_lem_1760, IsZmodZmodEqPred8, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have h_eq_hyp_6924 : ∀ α, Indep (X α) (MatrixLinearNs2518 α) := fun α =>
    (h_integrable_hyp_174 α).mono (fun _ _ h => h) (combinatorics_graph_eq_lem_1940 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) fun c => ((c k).val : ℤ))
  have h_eq_hyp_3438 : ∀ α, MatrixLinearNs1134 (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) := fun α =>
    (Indep.wittSubspaceDef_454 (h_step_hyp_7040 α) (h_integrable_hyp_174 α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have h_step_hyp_34912 : ∀ α, IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [mvpolyPolyDef_12, MatrixLinearNs2518] at h1 h2 ⊢
    rw [h1, show ConvexMeasureNs1494 ω k α = ConvexMeasureNs1494 ω' k α from congrFun h2 k]
  have h_step_hyp_8180 : ∀ α, IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) := fun α =>
    combinatorics_graph_eq_lem_1940 _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_step_hyp_38830 : ∀ α, Loc (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have h_step_hyp_21950 : ∀ α, Loc (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))) := fun α =>
    (h_step_hyp_38830 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, zmodDef_326 w Ω v S X ConvexMeasureNs1494 α = (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) ⊞₂
      (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)) := fun α => by
    unfold zmodDef_326
    have h := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) (h_integrable_hyp_174 α).symm (convex_measure_eq_lem_3042 (h_step_hyp_44304.1 α)) (convex_measure_eq_lem_6708 (h_step_hyp_44304.1 α))
      (h_step_hyp_49276 α) (h_mem_hyp_2876 α)).2
    rw [convex_measure_eq_lem_5090, h, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 _ _)]
  have h_step_hyp_6256 : ∀ α, g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α = (S α (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) ⊞₂
      (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))) := fun α => by
    have h_eq_hyp_6104 : convex_measure_eq_lem_1760 g (zmodZmodDef_194 (Ω α) (v α) (X α)) = zmodZmodDef_194 (Ω α) (v α) (convex_measure_eq_lem_1760 g (X α)) := rfl
    rw [hswap, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g (h_step_hyp_44304.1 α), convex_measure_eq_lem_5350 g (h_step_hyp_53104 α), h_mem_hyp_906, hS α g (X α) (h_step_hyp_7040 α), h_eq_hyp_6104,
      hg.1 α]
  have h_step_hyp_45760 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) (g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ∧
      (g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α).integrable_integral_eq_of_tendsto_lem = 0 := fun α => by
    rw [h_step_hyp_6256]
    refine ⟨combinatorics_graph_prop_lem_1208 (combinatorics_graph_prop_lem_1208 (((hS α).polynomial_rings_exists_lem (h_eq_hyp_3438 α)).mono (h_step_hyp_34912 α))
      ((convex_measure_eq_lem_6708 (h_step_hyp_44304.1 α)).mono (combinatorics_graph_eq_lem_5274 _ _))) (combinatorics_graph_prop_lem_1272 _ (((convex_measure_eq_lem_6708 (h_step_hyp_21950 α)).mono (h_step_hyp_8180 α)).mono
      (h_step_hyp_34912 α))), ?_⟩
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_1062, hS0 α _ (h_eq_hyp_3438 α), FilteredRingGrading.integral_le_lem_12, combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_21950 α),
      combinatorics_graph_eq_zero_lem_178 _ (h_step_hyp_44304.1 α)]
    simp
  have matrix_linear_le_lem_796 : ∀ α, dist (g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ≤ c := fun α => by
    rw [h_step_hyp_6256, hswap]
    have h1 : dist (S α (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))
        (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) (fun c => ((c k).val : ℤ)) (h_integrable_hyp_174 α) (h_step_hyp_44304.1 α)
        (le_of_eq (by rw [MatrixLinearNs1134.H (h_step_hyp_53648 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : card_abs_prod_le_lem (fun ω => zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) ω ≠ zmodZmodDef_194 (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (zmod_ne_lem_26 (hq α) (h_step_hyp_7040 α) (h_eq_hyp_6924 α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [MatrixLinearNs2518, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have h_step_hyp_61992 : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have h_le_hyp_120 : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_step_hyp_61992
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have abs_sum_le_lem_246 : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have h_le_hyp_8702 : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have val_fld_2864 : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have h_step_hyp_10502 : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log abs_sum_le_lem_246 h_le_hyp_120) (hT α)
    have h2 : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))))
        (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ 2 * coreArithmeticDef_620 τ T :=
      convex_measure_le_of_log_card_lem_4 w.A.toConvexMeasureNs210 (h_step_hyp_21950 α) (h_step_hyp_53104 α) hpr (by linarith) h_step_hyp_10502
    have hmono : coreArithmeticDef_620 τ T ≤ coreArithmeticDef_620 (2 * τ) T := by
      unfold coreArithmeticDef_620
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_hyp_8702, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))
          (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) +
          dist ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (mvpolyPolyDef_12 (X α) (MatrixLinearNs2518 α))))
            ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) := convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ c := by
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
        have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * coreArithmeticDef_620 τ T ≤ 2 * coreArithmeticDef_620 (2 * τ) T)) core_arithmetic_le_lem_1142
        linarith
  have hd := (sum_eq_lem_394 w.A hB h_step_hyp_45760 h_eq_hyp_4536).1
  rw [abs_eq_lem_178]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (matrix_linear_le_lem_796 α₀)
    have hsq : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (matrix_linear_le_lem_796 α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end AnalyticZeroFree.CombinatoricsGraphNs152
