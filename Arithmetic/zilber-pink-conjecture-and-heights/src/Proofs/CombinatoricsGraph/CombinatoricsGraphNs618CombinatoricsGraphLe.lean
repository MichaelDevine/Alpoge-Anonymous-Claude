module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod194
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumEq394
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticAbs
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart3
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ZmodZmodEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.CombinatoricsGraphNs152
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree

theorem combinatorics_graph_le_of_prime_lem_58 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (a b : w.A.M.F) :
    tensorLiouvilleDef_126 a b ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b) := by
  have h1 := abs_le_lem_16 a b
  have h2 := abs_le_lem_16 (w.A.primeDef_126 P a) (w.A.primeDef_126 P b)
  rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
  have h3 := w.core_arithmetic_le_of_prime_lem_46 P a b
  have h4 := dist_nonneg (x := w.A.primeDef_126 P a) (y := w.A.primeDef_126 P b)
  nlinarith

theorem combinatorics_graph_eq_of_prime_lem_78 (w : CombinatoricsGraphNs232) (P : Nat.Primes) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) :
    w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z :=
  w.A.witt_subspace_eq_of_prime_lem_82 P (convex_measure_eq_lem_3392 h)

theorem combinatorics_graph_prop_lem_76 {Y : Type} [MulAction (↥convexMeasureDef_312) Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
    [IsIsometricSMul (↥convexMeasureDef_312) Y] [SMulCommClass (↥convexMeasureDef_312) ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x y : Y}
    (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x) (hy : MatrixLinearNs370.ConvexMeasureConeNs2 Z y) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (x ⊞₂ y) := by
  intro g hg
  rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem combinatorics_graph_prop_lem_286 {Y : Type} [MulAction (↥convexMeasureDef_312) Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
    [IsIsometricSMul (↥convexMeasureDef_312) Y] [SMulCommClass (↥convexMeasureDef_312) ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x : Y}
    (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x) (c : ℝ≥0) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem core_arithmetic_eq_lem_12090 {Γ : Type} (g : ↥convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  funext ω
  simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]

theorem combinatorics_graph_prop_lem_1590 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j} (h : CombinatoricsGraphNs454 Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.disjoint_exists_lem_48
  have h1 := (convex_measure_prop_of_disjoint_lem_2 (hI a) (hI b) (hd hab)).convex_measure_eq_lem_1760 g⁻¹
  rwa [core_arithmetic_eq_lem_12090, core_arithmetic_eq_lem_12090] at h1

theorem combinatorics_graph_prop_of_zmod_lem_40 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (α : σ) :
    MatrixLinearNs1134 (X α) ∧ MatrixLinearNs1134 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) ∧ Indep (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α) := by
  obtain ⟨hX, hW, hi⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  have h_cont_hyp_88 : MatrixLinearNs1134 fun ω β => IsZmodZmodEqPred8 ConvexMeasureNs1494 β ω :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(convex_measure_iff_lem_316.mp hX).1 α, (convex_measure_iff_lem_316.mp h_cont_hyp_88).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [IsZmodZmodEqPred8, h]

theorem combinatorics_graph_eq_of_zmod_lem_128 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (α : σ) :
    MatrixLinearNs1134 (fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) ∧
      Indep (X α) (fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) := by
  obtain ⟨_, h_analytic_hyp_30, hi⟩ := combinatorics_graph_prop_of_zmod_lem_40 h_le_hyp_4652 α
  have h := Indep.wittSubspaceDef_454 h_analytic_hyp_30 hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem combinatorics_graph_prop_of_zmod_lem_6 (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, towerBound → ZMod (q α)}
    {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (β : σ) :
    MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X β) (IsZmodZmodEqPred8 ConvexMeasureNs1494 β)) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 β) := by
  obtain ⟨h_le_hyp_11880, h_step_hyp_44912, _⟩ := combinatorics_graph_prop_of_zmod_lem_40 h_le_hyp_4652 β
  have hB1 : IsConvexMeasureEqPred184 (X β) (mvpoly_poly_eq_lem_28 (X β) (IsZmodZmodEqPred8 ConvexMeasureNs1494 β)) := fun ω ω' h => congrArg Prod.fst h
  have val_fld_2436 : IsConvexMeasureEqPred184 (IsZmodZmodEqPred8 ConvexMeasureNs1494 β) (mvpoly_poly_eq_lem_28 (X β) (IsZmodZmodEqPred8 ConvexMeasureNs1494 β)) := fun ω ω' h => congrArg Prod.snd h
  have val_fld_5392 : IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω β) (v β) (X β)) (mvpoly_poly_eq_lem_28 (X β) (IsZmodZmodEqPred8 ConvexMeasureNs1494 β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [zmodZmodDef_194, h1]
  refine combinatorics_graph_prop_lem_76 (combinatorics_graph_prop_lem_76 (((hS β).polynomial_rings_exists_lem h_le_hyp_11880).mono hB1) (combinatorics_graph_prop_lem_286 ((convex_measure_eq_lem_6708 ?_).mono val_fld_5392) _))
    ((convex_measure_eq_lem_6708 h_step_hyp_44912.1).mono val_fld_2436)
  exact h_le_hyp_11880.1.convex_measure_eq_lem_7476 fun ω ω' h => by simp only [zmodZmodDef_194, h]

omit [∀ α, NeZero (v α)] in
theorem combinatorics_graph_le_of_zmod_lem_4 (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (α : σ) {Γ : Type} {Z : towerBound → Γ}
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) ≤
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
  rw [convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ _)]
  refine le_trans (le_of_eq ?_) (abs_sum_le_lem_160 _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (mvpoly_poly_eq_lem_28 (X β) (IsZmodZmodEqPred8 ConvexMeasureNs1494 β)) Z :=
      (combinatorics_graph_prop_lem_1590 (combinatorics_graph_eq_of_zmod_lem_54 h_le_hyp_4652) hβ).mono (fun _ _ h => h) IsConvexMeasureExistsPred82
    rw [convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_lem_106 hind (combinatorics_graph_prop_of_zmod_lem_6 w S hS h_le_hyp_4652 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem log_le_of_zmod_lem_18 (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, towerBound → ZMod (q α)}
    {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) := by
  obtain ⟨h_step_hyp_5936, h_analytic_hyp_30, h_step_hyp_3058⟩ := combinatorics_graph_prop_of_zmod_lem_40 h_le_hyp_4652 α
  obtain ⟨_, hTi⟩ := combinatorics_graph_eq_of_zmod_lem_128 h_le_hyp_4652 α
  have h_le_hyp_10942 : IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [zmodZmodDef_194, h]
  have h_step_hyp_42726 : IsConvexMeasureEqPred184 (matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α))) (X α) := fun ω ω' h => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, h]
  have h1 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) (S α (X α)) = 0 := by
    rw [convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_lem_106 hTi ((hS α).polynomial_rings_exists_lem h_step_hyp_5936)).2
  have h2 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k)
      ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) = 0 := by
    rw [convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_1022 (hTi.symm.mono (fun _ _ h => h) h_le_hyp_10942)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k)
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) := by
    rw [convex_measure_eq_lem_500]
    exact log_le_of_zmod_lem_6 _ h_analytic_hyp_30 (h_step_hyp_5936.1.convex_measure_eq_lem_7476 h_step_hyp_42726) (h_step_hyp_3058.symm.mono (fun _ _ h => h) h_step_hyp_42726)
  have h4 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) (S α (X α))
    ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
  have h5 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))
  unfold zmodDef_326
  linarith

theorem log_le_of_zmod_lem_2 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P] {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P}
    (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (zmodDef_326 w Ω v S X ConvexMeasureNs1494 α) := by
  obtain ⟨h_step_hyp_5936, h_analytic_hyp_30, h_step_hyp_3058⟩ := combinatorics_graph_prop_of_zmod_lem_40 h_le_hyp_4652 α
  have h_le_hyp_10942 : IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [zmodZmodDef_194, h]
  have h_le_hyp_6386 := combinatorics_graph_prop_of_zmod_lem_44 (hq α) h_step_hyp_5936
  have hH : H (zmodZmodDef_194 (Ω α) (v α) (X α)) = Real.log (v α) := by rw [h_le_hyp_6386.H, ZMod.card]
  have h1 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (S α (X α))
  have h2 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 h_le_hyp_6386.1, hH]
    simp
  have h3 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) = 0 :=
    (convex_measure_eq_zero_lem_1022 (h_step_hyp_3058.mono h_le_hyp_10942 (fun _ _ h => h))).2
  have h4 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
  have h5 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodZmodEqPred8 ConvexMeasureNs1494 α))
  unfold zmodDef_326
  linarith

omit [∀ α, NeZero (q α)] in
theorem combinatorics_graph_eq_of_zmod_lem_160 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)} {P n : ℕ} [NeZero P]
    {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod P} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494)) (sum_eq_lem_636 : σ → ℝ≥0) :
    coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) (Sum.elim (fun p => 1 - sum_eq_lem_636 p.2) fun α => (n : ℝ≥0) * (1 - sum_eq_lem_636 α)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (1 - sum_eq_lem_636 α) • IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - sum_eq_lem_636 α)) • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_194 (Ω α) (v α) (X α)) := by
  obtain ⟨IsConvexMeasureExistsPred82, -, -⟩ := combinatorics_graph_prop_of_zmod_lem_42 hq h_le_hyp_4652
  have hL := IsConvexMeasureExistsPred82.1
  have key : ∀ α, coreArithmeticDef_1216 W (absZmodDef_40 P n Ω v X ConvexMeasureNs1494) ((1 - sum_eq_lem_636 α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - sum_eq_lem_636 α))) =
      (1 - sum_eq_lem_636 α) • IsMvpolyPolyIdealEqZeroPred12 W (fun ω k => matrixLinearDef_666 P (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - sum_eq_lem_636 α)) • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_194 (Ω α) (v α) (X α)) := by
    intro α
    rw [core_arithmetic_eq_lem_20712 W hK IsConvexMeasureExistsPred82 hL, convex_measure_eq_lem_4372, convex_measure_exists_lem_474,
      ← sum_eq_of_inj_lem_16 W hK IsConvexMeasureExistsPred82 hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [sum_mem_lem_1466 W hK IsConvexMeasureExistsPred82 hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem combinatorics_graph_prop_of_log_prime_lem_16 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {ConvexMeasureNs1494 : towerBound → Fin n → σ → ZMod (P : ℕ)} (h_le_hyp_4652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494))
    (sum_eq_lem_636 : σ → ℝ≥0) (hsi : ∀ α, sum_eq_lem_636 α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)) :
    ∑ α, (1 - (sum_eq_lem_636 α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      tensorLiouvilleDef_126 (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)))
        (coreArithmeticDef_1216 (w.A.res P) (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494)
          (Sum.elim (fun p => 1 - sum_eq_lem_636 p.2) fun α => (n : ℝ≥0) * (1 - sum_eq_lem_636 α))) := by
  classical
  have hK : ∃ a : PrimeZmodPrimeStruct P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [combinatorics_graph_eq_of_zmod_lem_160 (w.A.res P) hK hq h_le_hyp_4652 sum_eq_lem_636]
  refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h_step_hyp_5936, _, _⟩ := combinatorics_graph_prop_of_zmod_lem_40 h_le_hyp_4652 α
  have h_le_hyp_12380 := (combinatorics_graph_eq_of_zmod_lem_128 h_le_hyp_4652 α).1.1
  have h_le_hyp_6386 := combinatorics_graph_prop_of_zmod_lem_44 (hq α) h_step_hyp_5936
  have h_eq_hyp_2662 : IsConvexMeasureEqPred184 (fun ω k => matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k) (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω = IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω' := congrArg Prod.snd h
      simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, h1, h2]
  have h_step_hyp_16490 : IsConvexMeasureEqPred184 (zmodZmodDef_194 (Ω α) (v α) (X α)) (mvpoly_poly_eq_lem_28 (X α) (IsZmodZmodEqPred8 ConvexMeasureNs1494 α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [zmodZmodDef_194, h1]
  have h_step_hyp_43026 : H (zmodZmodDef_194 (Ω α) (v α) (X α)) ≤ T := by
    rw [h_le_hyp_6386.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have h_step_hyp_61992 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ h_step_hyp_61992
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have core_arithmetic_eq_lem_1284 := combinatorics_graph_le_of_prime_lem_58 w P (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k)
  have polynomial_rings_eq_lem_2624 := combinatorics_graph_le_of_prime_lem_58 w P (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
  rw [combinatorics_graph_eq_of_prime_lem_78 w P h_le_hyp_12380] at core_arithmetic_eq_lem_1284
  rw [combinatorics_graph_eq_of_prime_lem_78 w P h_le_hyp_6386.1] at polynomial_rings_eq_lem_2624
  have hb1 := combinatorics_graph_le_of_zmod_lem_4 w (Ω := Ω) (v := v) S hS h_le_hyp_4652 α h_eq_hyp_2662
  have hb2 := combinatorics_graph_le_of_zmod_lem_4 w (Ω := Ω) (v := v) S hS h_le_hyp_4652 α h_step_hyp_16490
  have hc1 := log_le_of_zmod_lem_18 w (Ω := Ω) (v := v) S hS h_le_hyp_4652 α
  have norm_le_lem_26 := log_le_of_zmod_lem_2 w hq S h_le_hyp_4652 α (n := n) (ConvexMeasureNs1494 := ConvexMeasureNs1494) (hpos α _ _ h_le_hyp_6386.1 h_step_hyp_43026)
  have hb := convex_measure_le_lem_3684 (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ (zmodDef_326 w Ω v S X ConvexMeasureNs1494)))
    ((1 - sum_eq_lem_636 α) • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) fun ω k => matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α)) ω + IsZmodZmodEqPred8 ConvexMeasureNs1494 α ω k)
    (((n : ℝ≥0) * (1 - sum_eq_lem_636 α)) • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (zmodZmodDef_194 (Ω α) (v α) (X α)))
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064] at hb
  refine le_trans ?_ hb
  have hs : ((1 - sum_eq_lem_636 α : ℝ≥0) : ℝ) = 1 - (sum_eq_lem_636 α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have det_eq_lem_132 : (((n : ℝ≥0) * (1 - sum_eq_lem_636 α) : ℝ≥0) : ℝ) = n * (1 - (sum_eq_lem_636 α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, det_eq_lem_132]
  have h0 : 0 ≤ 1 - (sum_eq_lem_636 α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 core_arithmetic_eq_lem_1284)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans norm_le_lem_26 (le_trans hb2 polynomial_rings_eq_lem_2624)) (mul_nonneg core_arithmetic_le_lem_1142 h0)
  have matrix_linear_eq_lem_9940 := mul_nonneg (mul_nonneg h0 core_arithmetic_le_lem_1142) hκ₁
  nlinarith

end AnalyticZeroFree.CombinatoricsGraphNs152
