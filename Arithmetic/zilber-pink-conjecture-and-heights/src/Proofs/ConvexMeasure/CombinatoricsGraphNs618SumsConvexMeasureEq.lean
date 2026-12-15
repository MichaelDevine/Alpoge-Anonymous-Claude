module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodSum16
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ZmodEq400
public import Proofs.MatrixLinear.LeMatrixLinearEq
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs572
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs524

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W) {n : ℕ}


theorem convex_measure_eq_of_zmod_lem_654 {e f : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : ConvexMeasureNs1140 p β) :
    D.zmod_eq_of_measurable_lem_2 β e ⊞₂ D.zmod_eq_of_measurable_lem_2 β f = D.zmod_eq_of_measurable_lem_2 β (fun ω => e ω + κ * f ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 β f ∧
      D.zmod_eq_of_measurable_lem_2 β e ⊞₂ D.zmod_eq_of_measurable_lem_2 β (fun ω => e ω + κ * f ω) = D.zmod_eq_of_measurable_lem_2 β e ⊞₂ D.zmod_eq_of_measurable_lem_2 β f := by
  obtain ⟨B, -, hF⟩ := AnalyticZeroFree.Cone.ConvexMeasureNs1614.zmod_prop_of_sum_lem_16 D he
  have core_arithmetic_prop_lem_2620 : ∀ s : OnePoint (ZMod p), IsSuppSubsetPred2 p 2 (absZmodDef_34 s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra polynomial_rings_mem_of_mvpoly_poly_lem_170
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, h1]
    | coe s => simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, h0, h1]
  have matrixLinearDef_1242 : ∀ s, ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B β s =
      D.zmod_eq_of_measurable_lem_2 β (fun ω => ∑ α : Fin 2, (absZmodDef_34 s) α * (![e, f] : Fin 2 → towerBound → ZMod p) α ω) :=
    fun s => hF β (absZmodDef_34 s) hβ (matrix_linear_ne_zero_of_zmod_lem_20 s) (core_arithmetic_prop_lem_2620 s)
  have convexMeasureDef_642 : ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.zmod_eq_of_measurable_lem_2 β e := by
    rw [matrixLinearDef_1242]; congr 1; funext ω; simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, Fin.sum_univ_two]
  have h_le_hyp_1234 : ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B β (κ : OnePoint (ZMod p)) = D.zmod_eq_of_measurable_lem_2 β (fun ω => e ω + κ * f ω) := by
    rw [matrixLinearDef_1242]; congr 1; funext ω; simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, Fin.sum_univ_two]
  have h_dvd_hyp_108 : ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B β OnePoint.infty = D.zmod_eq_of_measurable_lem_2 β f := by
    rw [matrixLinearDef_1242]; congr 1; funext ω; simp [absZmodDef_34, PlacedTensorLiouville.MatrixLinearNs370.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_le_hyp_11736 : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_zmod_ne_hyp : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B hβ n0).1
  have v2 := (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B hβ h_le_hyp_11736).1
  have v3 := (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B hβ h_zmod_ne_hyp).1
  rw [convexMeasureDef_642, h_dvd_hyp_108] at v1
  rw [h_le_hyp_1234, h_dvd_hyp_108] at v2
  rw [convexMeasureDef_642, h_le_hyp_1234] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → towerBound → ZMod p}

omit [W.IsDense] in
theorem submodule_matrix_sum_mem_lem (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, ConvexMeasureNs1140 p (β i)) : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) ∈ K :=
  (CombinatoricsGraphVarNs.abs_mem_lem_326 hK).core_arithmetic_prop_lem_1546 fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem convex_measure_eq_lem_48 (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K)
    (hu : ∀ i < n, MatrixLinearNs1134 (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i)) (hβ' : ∀ i, ConvexMeasureNs1140 p (β' i)) :
    (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i + β' i) (u i)) =
      (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β' i) (u i) := by
  rw [← CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem sum_mem_lem_950 (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i))
    (hβ' : ∀ i, ConvexMeasureNs1140 p (β' i)) :
    (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i) ⊞₂ D.zmod_eq_of_measurable_lem_2 (β' i) (v i)) =
      (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β' i) (v i) :=
  CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem sum_mem_lem_104 (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i))
    (hβ' : ∀ i, ConvexMeasureNs1140 p (β' i)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) (core_arithmetic_prop_lem_1546 (Finset.range n) fun j => D.zmod_eq_of_measurable_lem_2 (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 (β' j) (v j)) (D.zmod_eq_of_measurable_lem_2 (β i) (u i)) := by
  rw [CombinatoricsGraphVarNs.sum_mem_lem_1902 hK (submodule_matrix_sum_mem_lem D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [convex_measure_eq_lem_500, CombinatoricsGraphVarNs.sum_mem_lem_1902 hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem sum_integral_mem_lem_32 (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K)
    (hu : ∀ i < n, MatrixLinearNs1134 (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, ConvexMeasureNs1140 p (β i)) (hβ' : ∀ i, ConvexMeasureNs1140 p (β' i)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) (core_arithmetic_prop_lem_1546 (Finset.range n) fun j => D.zmod_eq_of_measurable_lem_2 (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [sum_mem_lem_104 D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.integral_eq_lem_164 (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact convex_measure_eq_zero_lem_192 (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.convex_measure_eq_lem_1910 (hβ' j)).coreArithmeticDef_824 _ (hu j hj'))
      ((D.convex_measure_eq_lem_1910 (hβ' j)).eqv.polynomial_rings_exists_lem (hu j hj')) ((D.convex_measure_eq_lem_1910 (hβ i)).eqv.polynomial_rings_exists_lem (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem convex_measure_eq_lem_7650 (hK : CoreArithmeticNs488 K) (hm : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, ConvexMeasureNs1140 p γ → D.zmod_eq_of_measurable_lem_2 γ (v i) ∈ K) (hu : ∀ i < n, MatrixLinearNs1134 (u i)) (core_arithmetic_eq_lem_15176 : ∀ i < n, MatrixLinearNs1134 (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, ConvexMeasureNs1140 p (β i))
    (hβ' : ∀ i, ConvexMeasureNs1140 p (β' i)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (β i) (u i)) (core_arithmetic_prop_lem_1546 (Finset.range n) fun j => D.zmod_eq_of_measurable_lem_2 (β' j) (v j)) =
      0 := by
  rw [sum_mem_lem_104 D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact convex_measure_eq_zero_lem_192 (hind i hi' j hj') ((D.convex_measure_eq_lem_1910 (hβ' j)).coreArithmeticDef_824 _ (core_arithmetic_eq_lem_15176 j hj')) ((D.convex_measure_eq_lem_1910 (hβ' j)).eqv.polynomial_rings_exists_lem (core_arithmetic_eq_lem_15176 j hj'))
    ((D.convex_measure_eq_lem_1910 (hβ i)).eqv.polynomial_rings_exists_lem (hu i hi'))

end Sums

theorem convex_measure_eq_of_zmod_lem_434 {E₁ V : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, ConvexMeasureNs1140 p (α i)) (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) :
    dist (core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => D.zmod_eq_of_measurable_lem_2 (α i) (zmodZmodDef_58 p i ∘ E₁)) ⊞₂
          core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ V))
        (core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => D.zmod_eq_of_measurable_lem_2 (α i) fun ω => b * zmodZmodDef_58 p i (E₁ ω) + k * zmodZmodDef_58 p i (V ω)) ⊞₂
          core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with h_step_hyp_60974
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → towerBound → ZMod p := fun a => zmodZmodDef_58 p a.2 ∘ ![E₁, V] a.1 with h_step_hyp_29972
  have hΦ : MatrixLinearNs1134 fun ω a => Φ a ω := MatrixLinearNs1134.matrix_linear_eq_of_zmod_lem_200 hE
  set Ψ₁ : Fin 2 × Fin n → towerBound → ZMod p := fun a ω =>
    if a.1 = 0 then zmodZmodDef_58 p a.2 (E₁ ω) + κ * zmodZmodDef_58 p a.2 (V ω) else zmodZmodDef_58 p a.2 (V ω) with h_step_hyp_8798
  set Ψ₂ : Fin 2 × Fin n → towerBound → ZMod p := fun a ω =>
    if a.1 = 0 then zmodZmodDef_58 p a.2 (E₁ ω) else zmodZmodDef_58 p a.2 (E₁ ω) + κ * zmodZmodDef_58 p a.2 (V ω) with h_step_hyp_33330
  have h_step_hyp_34794 : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, zmodZmodDef_58 p i (E₁ ω) = zmodZmodDef_58 p i (E₁ ω') ∧ zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have h_step_hyp_60408 : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, zmodZmodDef_58 p i (E₁ ω) = zmodZmodDef_58 p i (E₁ ω') ∧ zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : zmodZmodDef_58 p i (E₁ ω) + κ * zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (E₁ ω') + κ * zmodZmodDef_58 p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have h_step_hyp_46946 : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, zmodZmodDef_58 p i (E₁ ω) = zmodZmodDef_58 p i (E₁ ω') ∧ zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : zmodZmodDef_58 p i (E₁ ω) = zmodZmodDef_58 p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : zmodZmodDef_58 p i (E₁ ω) + κ * zmodZmodDef_58 p i (V ω) = zmodZmodDef_58 p i (E₁ ω') + κ * zmodZmodDef_58 p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have h_eq_hyp_8462 : MatrixLinearNs1134 fun ω a => Ψ₁ a ω := MatrixLinearNs1134.convex_measure_eq_lem_3554 hΦ fun ω ω' => by rw [h_step_hyp_34794, h_step_hyp_60408]
  have h_step_hyp_57750 : MatrixLinearNs1134 fun ω a => Ψ₂ a ω := MatrixLinearNs1134.convex_measure_eq_lem_3554 hΦ fun ω ω' => by rw [h_step_hyp_34794, h_step_hyp_46946]
  set e : ℕ → towerBound → ZMod p := fun i => zmodZmodDef_58 p i ∘ E₁ with hed
  set f : ℕ → towerBound → ZMod p := fun i => zmodZmodDef_58 p i ∘ V with hfd
  set g : ℕ → towerBound → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have h_step_hyp_8768 : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have h_step_hyp_17788 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have h_step_hyp_24138 : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have h_step_hyp_7122 : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have h_step_hyp_48020 : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have h_step_hyp_49558 : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have val_exists_lem_42 : ∀ i < n, MatrixLinearNs1134 (e i) := fun i hi => by simpa [h_step_hyp_8768 i hi] using MatrixLinearNs1134.mvpoly_poly_eq_lem hΦ (0, ⟨i, hi⟩)
  have core_arithmetic_eq_lem_4108 : ∀ i < n, MatrixLinearNs1134 (f i) := fun i hi => by simpa [h_step_hyp_17788 i hi] using MatrixLinearNs1134.mvpoly_poly_eq_lem hΦ (1, ⟨i, hi⟩)
  have complexAnalyticDef_138 : ∀ i < n, MatrixLinearNs1134 (g i) := fun i hi => by simpa [h_step_hyp_24138 i hi] using MatrixLinearNs1134.mvpoly_poly_eq_lem h_eq_hyp_8462 (0, ⟨i, hi⟩)
  have h_lt_hyp_694 : ∀ i < n, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (e i) (f i)) := fun i hi => by
    simpa [h_step_hyp_8768 i hi, h_step_hyp_17788 i hi] using CoreArithmeticNs962.prime_integral_eq_lem hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have h_ne_hyp_460 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [h_step_hyp_8768 i hi, h_step_hyp_8768 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).mvpoly_poly_val_le_lem
  have h_ne_hyp_314 : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [h_step_hyp_17788 i hi, h_step_hyp_17788 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).mvpoly_poly_val_le_lem
  have h_ne_hyp_160 : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [h_step_hyp_24138 i hi, h_step_hyp_24138 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem h_eq_hyp_8462 (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).mvpoly_poly_val_le_lem
  have h_lt_hyp_1794 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [h_step_hyp_8768 i hi, h_step_hyp_17788 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).mvpoly_poly_val_le_lem
  have h_lt_hyp_1726 : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [h_step_hyp_8768 j hj, h_step_hyp_17788 i hi] using
      (CoreArithmeticNs962.prime_integral_eq_lem hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).mvpoly_poly_val_le_lem
  have h_lt_hyp_834 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [h_step_hyp_24138 i hi, h_step_hyp_7122 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem h_eq_hyp_8462 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).mvpoly_poly_val_le_lem
  have h_lt_hyp_2180 : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [h_step_hyp_24138 j hj, h_step_hyp_7122 i hi] using
      (CoreArithmeticNs962.prime_integral_eq_lem h_eq_hyp_8462 (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).mvpoly_poly_val_le_lem
  have h_lt_hyp_1808 : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [h_step_hyp_48020 i hi, h_step_hyp_49558 j hj] using
      (CoreArithmeticNs962.prime_integral_eq_lem h_step_hyp_57750 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).mvpoly_poly_val_le_lem
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat h_eq_hyp_8462
  obtain ⟨K₃, hK₃, h_le_hyp_13718, -, -⟩ := D.flat h_step_hyp_57750
  have h_lt_hyp_574 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_step_hyp_8768 i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have h_lt_hyp_1908 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [h_step_hyp_17788 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have h_lt_hyp_2076 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_step_hyp_24138 i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have h_lt_hyp_992 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [h_step_hyp_7122 i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have h_lt_hyp_1514 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_step_hyp_48020 i hi] using h_le_hyp_13718 β (0, ⟨i, hi⟩) hβ
  have h_lt_hyp_16 : ∀ i < n, ∀ β, ConvexMeasureNs1140 p β → D.zmod_eq_of_measurable_lem_2 β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [h_step_hyp_49558 i hi] using h_le_hyp_13718 β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, ConvexMeasureNs1140 p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, ConvexMeasureNs1140 p (α i - γ i) := fun i => (hα i).core_arithmetic_prop_lem_12 (hγ i).1
  have prop_fld_1140 : ∀ i, ConvexMeasureNs1140 p (γ i - α i) := fun i => (hγ i).core_arithmetic_prop_lem_12 (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) fun ω => b * zmodZmodDef_58 p i (E₁ ω) + k * zmodZmodDef_58 p i (V ω)) =
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) (g i) := by
    refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * zmodZmodDef_58 p i (E₁ ω) + k * zmodZmodDef_58 p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * zmodZmodDef_58 p i (E₁ ω) + k * zmodZmodDef_58 p i (V ω) = b * (zmodZmodDef_58 p i (E₁ ω) + κ * zmodZmodDef_58 p i (V ω))
      rw [h_step_hyp_60974, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.tensor_liouville_prop_lem_2 (hα i) (complexAnalyticDef_138 i hi') hb]
  rw [hg']
  change dist ((core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) (e i)) ⊞₂
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (f i))
      ((core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) (g i)) ⊞₂
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (f i)) ^ 2 = _
  have coreArithmeticDef_2880 : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) (e i)) =
      (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (e i)) ⊞₂
        core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i - γ i) (e i) := by
    rw [← convex_measure_eq_lem_48 D hK₁ h_lt_hyp_574 val_exists_lem_42 hμ hδ]
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i _ => by rw [← eα i]
  have IsCoreArithmeticEqPred2394 : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (f i)) =
      (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (f i)) ⊞₂
        core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i - α i) (f i) := by
    rw [← convex_measure_eq_lem_48 D hK₁ h_lt_hyp_1908 core_arithmetic_eq_lem_4108 hμ prop_fld_1140]
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i _ => by rw [← eγ i]
  have sA' : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i) (g i)) =
      (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (g i)) ⊞₂
        core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i - γ i) (g i) := by
    rw [← convex_measure_eq_lem_48 D hK₂ h_lt_hyp_2076 complexAnalyticDef_138 hμ hδ]
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i _ => by rw [← eα i]
  rw [coreArithmeticDef_2880, IsCoreArithmeticEqPred2394, sA']
  set A₁ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (e i) with hA₁
  set A₂ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i - γ i) (e i) with hA₂
  set B₁ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (f i) with hB₁
  set B₂ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i - α i) (f i) with hB₂
  set B₃ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i - γ i) (f i) with h_not_hyp_12
  set C₁ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i ⊓ γ i) (g i) with hC₁
  set C₂ := core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := submodule_matrix_sum_mem_lem D hK₁ h_lt_hyp_574 hμ
  have a₂ : A₂ ∈ K₁ := submodule_matrix_sum_mem_lem D hK₁ h_lt_hyp_574 hδ
  have b₁ : B₁ ∈ K₁ := submodule_matrix_sum_mem_lem D hK₁ h_lt_hyp_1908 hμ
  have b₂ : B₂ ∈ K₁ := submodule_matrix_sum_mem_lem D hK₁ h_lt_hyp_1908 prop_fld_1140
  have b₃ : B₃ ∈ K₁ := submodule_matrix_sum_mem_lem D hK₁ h_lt_hyp_1908 hδ
  have c₁ : C₁ ∈ K₂ := submodule_matrix_sum_mem_lem D hK₂ h_lt_hyp_2076 hμ
  have c₂ : C₂ ∈ K₂ := submodule_matrix_sum_mem_lem D hK₂ h_lt_hyp_2076 hδ
  have b₁' : B₁ ∈ K₂ := submodule_matrix_sum_mem_lem D hK₂ h_lt_hyp_992 hμ
  have b₂' : B₂ ∈ K₂ := submodule_matrix_sum_mem_lem D hK₂ h_lt_hyp_992 prop_fld_1140
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [convex_measure_eq_lem_5090 A₁ A₂, hK₁.convex_measure_eq_lem_18 a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.convex_measure_eq_lem_18 a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [convex_measure_eq_lem_5090 C₁ C₂, hK₂.convex_measure_eq_lem_18 c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.convex_measure_eq_lem_18 c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← sum_mem_lem_950 D hK₂ h_lt_hyp_2076 h_lt_hyp_992 hμ hμ, ← sum_mem_lem_950 D hK₁ h_lt_hyp_574 h_lt_hyp_1908 hμ hμ]
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi =>
      ((convex_measure_eq_of_zmod_lem_654 D (h_lt_hyp_694 i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, h_not_hyp_12, hA₂, ← sum_mem_lem_950 D hK₃ h_lt_hyp_1514 h_lt_hyp_16 hδ hδ, ← sum_mem_lem_950 D hK₁ h_lt_hyp_574 h_lt_hyp_1908 hδ hδ]
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => (convex_measure_eq_of_zmod_lem_654 D (h_lt_hyp_694 i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : tensorLiouvilleDef_126 G (A₂ ⊞₂ C₂) = tensorLiouvilleDef_126 G A₂ + tensorLiouvilleDef_126 G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : tensorLiouvilleDef_126 G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [convex_measure_eq_lem_500, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        convex_measure_eq_lem_7650 D hK₁ h_lt_hyp_1908 h_lt_hyp_574 core_arithmetic_eq_lem_4108 val_exists_lem_42 h_lt_hyp_1726 hδ hμ, sum_integral_mem_lem_32 D hK₁ h_lt_hyp_1908 core_arithmetic_eq_lem_4108 h_ne_hyp_314 hδ hμ,
        sum_integral_mem_lem_32 D hK₁ h_lt_hyp_1908 core_arithmetic_eq_lem_4108 h_ne_hyp_314 hδ prop_fld_1140, hδδ', zero_add, add_zero]
    have l₂ : tensorLiouvilleDef_126 G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [convex_measure_eq_lem_500, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        sum_integral_mem_lem_32 D hK₂ h_lt_hyp_2076 complexAnalyticDef_138 h_ne_hyp_160 hδ hμ, convex_measure_eq_lem_7650 D hK₂ h_lt_hyp_2076 h_lt_hyp_992 complexAnalyticDef_138 core_arithmetic_eq_lem_4108 h_lt_hyp_834 hδ hμ,
        convex_measure_eq_lem_7650 D hK₂ h_lt_hyp_2076 h_lt_hyp_992 complexAnalyticDef_138 core_arithmetic_eq_lem_4108 h_lt_hyp_834 hδ prop_fld_1140, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := convex_measure_eq_lem_4656 G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := submodule_matrix_sum_mem_lem D hK₃ h_lt_hyp_1514 hδ
  have c₂' : C₂ ∈ K₃ := submodule_matrix_sum_mem_lem D hK₃ h_lt_hyp_16 hδ
  have hd : dist A₂ C₂ ^ 2 = norm_integral_eq_of_measurable_lem A₂ ^ 2 + norm_integral_eq_of_measurable_lem C₂ ^ 2 - 2 * tensorLiouvilleDef_126 A₂ C₂ := by simp only [tensorLiouvilleDef_126]; ring
  rw [hd, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, sum_integral_mem_lem_32 D hK₃ h_lt_hyp_1514 val_exists_lem_42 h_ne_hyp_460 hδ hδ,
    sum_integral_mem_lem_32 D hK₃ h_lt_hyp_16 complexAnalyticDef_138 h_ne_hyp_160 hδ hδ, convex_measure_eq_lem_7650 D hK₃ h_lt_hyp_1514 h_lt_hyp_16 val_exists_lem_42 complexAnalyticDef_138 h_lt_hyp_1808 hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end AnalyticZeroFree.ConvexMeasureNs572
