module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
public import Proofs.CoreArithmetic.ConeCoreArithmeticExistsPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegralZmod

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.CombinatoricsGraphNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 AnalyticZeroFree

def matrix_linear_le_lem_32 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem sum_mem_lem_1658 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    matrix_linear_le_lem_32 a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [matrix_linear_le_lem_32, Finset.sum_apply]

theorem combinatorics_graph_le_lem_334 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : matrix_linear_le_lem_32 a C τ m μ ≤ matrix_linear_le_lem_32 a C' τ m μ := by
  rw [sum_mem_lem_1658, sum_mem_lem_1658]
  exact Finset.sum_le_sum_of_subset h

theorem combinatorics_graph_eq_of_disjoint_lem_12 {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : matrix_linear_le_lem_32 a (C ∪ C') τ = matrix_linear_le_lem_32 a C τ + matrix_linear_le_lem_32 a C' τ := by
  simp only [matrix_linear_le_lem_32]
  exact Finset.sum_union h

theorem convex_measure_prop_of_measurable_lem_74 {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (C : Finset κ) (τ : T) : ConvexMeasureNs1910 n (matrix_linear_le_lem_32 a C τ) := by
  unfold matrix_linear_le_lem_32
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (coreArithmeticDef_2204 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, artin_galois_eq_lem_10278 m hm, add_zero]

theorem convex_measure_eq_lem_5760 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : towerBound → σ → ZMod m}
    (h : MatrixLinearNs1134 Y) (α : σ) : MatrixLinearNs1134 fun ω => Y ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

include S in
theorem combinatorics_graph_eq_zero_of_zmod_lem [NeZero (p ^ n)] {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {c : ℕ → ℝ → ℝ≥0}
    (hc : ConvexMeasureNs1910 n c) : AnalyticZeroFree.Cone.matrixMatrixDef_4 p n 0 c = 0 := by
  have h0 : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_6076 S h0 hc hE, AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S hE, convex_measure_eq_zero_lem_578]

include S in
theorem sum_mem_of_zmod_lem_36 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : ConvexMeasureNs1910 n c) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (matrix_linear_le_lem_32 a C τ) c = ∑ l ∈ C, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [matrix_linear_le_lem_32] using combinatorics_graph_eq_zero_of_zmod_lem S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := AnalyticZeroFree.convex_measure_eq_lem_3774 (p := p) (ha (k, τ)) (convex_measure_prop_of_measurable_lem_74 a ha s τ) hc
    have he : matrix_linear_le_lem_32 a (insert k s) τ = fun i μ => a (k, τ) i μ + matrix_linear_le_lem_32 a s τ i μ := by
      funext i μ
      simp [matrix_linear_le_lem_32, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem sum_mem_of_zmod_lem_40 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (C C' : Finset κ) (τ : T) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (matrix_linear_le_lem_32 a C τ) (matrix_linear_le_lem_32 a C' τ) = ∑ l ∈ C ∩ C', AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (l, τ)) (a (l, τ)) := by
  rw [sum_mem_of_zmod_lem_36 S a ha hE C τ (convex_measure_prop_of_measurable_lem_74 a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [AnalyticZeroFree.convex_measure_eq_lem_4380, sum_mem_of_zmod_lem_36 S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ coeff_ne_zero_of_val_lem => h_step_hyp_7524 l' l τ coeff_ne_zero_of_val_lem
  · exact Finset.sum_eq_zero fun l' hl' => h_step_hyp_7524 l' l τ fun e => h (e ▸ hl')

theorem combinatorics_graph_eq_of_zmod_lem_88 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → towerBound → ZMod (p ^ n)} (hE : ∀ τ, MatrixLinearNs1134 (E τ)) {Y : towerBound → κ × T → ZMod (p ^ n)} (hY : MatrixLinearNs1134 Y)
    (C C' : κ × T → Finset κ) :
    tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (C α) α.2) Y) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (l, α.2)) (a (l, α.2)) := by
  rw [AnalyticZeroFree.Cone.sum_eq_lem_664 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => sum_mem_of_zmod_lem_40 S a ha h_step_hyp_7524 (hE α.2) _ _ _

include S in
theorem sum_mem_of_zmod_lem_16 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (C : Finset κ) (τ : T) :
    AnalyticZeroFree.Cone.mass_2 p n (matrix_linear_le_lem_32 a C τ) = ∑ l ∈ C, AnalyticZeroFree.Cone.mass_2 p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : matrix_linear_le_lem_32 a (∅ : Finset κ) τ = 0 := by simp [matrix_linear_le_lem_32]
    rw [Finset.sum_empty, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_4676 S (convex_measure_prop_of_measurable_lem_74 a ha ∅ τ) hE, h0, AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S hE, convex_measure_eq_zero_lem_128]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (ha (k, τ))
    have hy := AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (convex_measure_prop_of_measurable_lem_74 a ha s τ)
    have he : matrix_linear_le_lem_32 a (insert k s) τ = a (k, τ) + matrix_linear_le_lem_32 a s τ := by simp [matrix_linear_le_lem_32, Finset.sum_insert hk]
    rw [← AnalyticZeroFree.Cone.convex_measure_eq_lem_4676 S (convex_measure_prop_of_measurable_lem_74 a ha _ τ) hE, he, AnalyticZeroFree.Cone.convex_measure_eq_lem_6886 S (ha _) (convex_measure_prop_of_measurable_lem_74 a ha s τ) hE,
      ← AnalyticZeroFree.Cone.convex_measure_eq_lem_4676 S (ha (k, τ)) hE, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_4676 S (convex_measure_prop_of_measurable_lem_74 a ha s τ) hE]
    have h2 := (AnalyticZeroFree.Cone.convex_measure_eq_lem_894 hE id [primeZmodDef_20 S n (a (k, τ)) E, primeZmodDef_20 S n (matrix_linear_le_lem_32 a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.polynomial_rings_exists_lem hE, hy.eqv.polynomial_rings_exists_lem hE])).2
    simpa using h2

theorem combinatorics_graph_eq_of_zmod_lem_24 [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : ConvexMeasureNs1910 n c) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (h_step_hyp_30520 : IsConvexMeasureEqPred184 E Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (primeZmodDef_20 S n c E) = AnalyticZeroFree.Cone.mass_2 p n c := by
  obtain ⟨m, Y, h_step_hyp_43178, h1, h2⟩ := AnalyticZeroFree.Cone.core_arithmetic_exists_lem_244 IsConvexMeasureExistsPred82 hE h_step_hyp_30520
  rw [convex_measure_eq_lem_5488 h2 h1]
  exact AnalyticZeroFree.Cone.convex_measure_eq_lem_1614 S hc hE h_step_hyp_43178

theorem combinatorics_graph_le_of_zmod_lem [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α)) {Y Y' : towerBound → σ → ZMod (p ^ n)} (hY : MatrixLinearNs1134 Y)
    (hY' : MatrixLinearNs1134 Y') : 0 ≤ tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A Y) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n B Y') := by
  have hP : ConvexMeasureNs956 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A Y) := (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S hA hY).convex_measure_eq_lem_7594 hY.1
  show 0 ≤ tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A Y) Finset.univ
    fun α => primeZmodDef_20 S n (B α) fun ω => Y' ω α)
  rw [convex_measure_eq_lem_500]
  exact AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 S (hB α) (convex_measure_eq_lem_5760 hY' α) hP

theorem polynomial_rings_prop_of_sum_lem_40 {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end ArtinDedekindLSeries.ArtinGaloisNs36.CombinatoricsGraphNs760
