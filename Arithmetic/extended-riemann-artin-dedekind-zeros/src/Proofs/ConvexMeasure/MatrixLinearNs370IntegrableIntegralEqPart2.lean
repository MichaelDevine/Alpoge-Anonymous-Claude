module

public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2

import Proofs.ConvexMeasure.MatrixLinearNs370NormalIntegralEq254

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem {x : W.M.F} (h : ConvexMeasureConeNs14 x) : x.integrable_integral_eq_of_tendsto_lem = 0 := convex_measure_eq_zero_lem_982 h

theorem convex_measure_eq_lem_858 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureConeNs14 (W.F x) := convex_measure_eq_lem_4078 h

theorem convex_measure_eq_lem_3042 {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W Z) := convex_measure_eq_lem_4078 (convex_measure_eq_lem_3392 h)

theorem WittSubspaceNs122.coreArithmeticDef_824 (B : WittSubspaceNs122) : ConvexMeasureConeNs14 (B.top W) ∧ ConvexMeasureConeNs14 (B.mvpoly_poly_eq_lem_14 W) := by
  have hloc := CombinatoricsGraphNs104.convex_measure_eq_lem_7544 B.I
  have h_step_hyp_15458 : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).CombinatoricsGraphNs34 := ⟨B.I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
  refine ⟨?_, show ConvexMeasureConeNs14 (B.g • convexMeasureDef_424 _ B.I) from ?_⟩
  · rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, convex_measure_eq_lem_5350 _ hloc]; exact convex_measure_eq_lem_3042 (Loc.convex_measure_eq_lem_1760 hloc _)
  · rw [convexMeasureDef_424, convex_measure_eq_lem_3964 _ h_step_hyp_15458]
    exact convex_measure_eq_lem_858 (convex_measure_eq_lem_7592.move h_step_hyp_15458 B.g.property)


set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_88 {x x' : W.M.F} (h : ConvexMeasureConeNs14 x) (h' : ConvexMeasureConeNs14 x') (h'' : ConvexMeasureConeNs14 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 x p = 0 ∧ tensorLiouvilleDef_126 x' p = 0) (a b : ℝ≥0) :
    ConvexMeasureConeNs14 (a • x ⊞₂ b • x') := fun p hp => by
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
  refine (convex_measure_eq_zero_lem_844 ?_ ?_ ?_ a b).le <;> rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem convex_measure_eq_lem_5638 {n n' x z : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' z)
    (t : ℝ≥0) : tensorLiouvilleDef_126 z (x ⊞₂ t • n) = tensorLiouvilleDef_126 z x + t * tensorLiouvilleDef_126 z n := by
  have ht : FilteredRingGrading.ConvexMeasureShiftNs (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, show n ⊞₂ n' = 0 from h, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  have k : ∀ y, FilteredRingGrading.WittSubspacePointsNs4 n n' y → FilteredRingGrading.WittSubspacePointsNs4 (t • n) (t • n') y := fun y hy => by
    rw [FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 ht, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064, ← mul_add,
      (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h y).1 hy, mul_zero]
  rw [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_le_lem_3684 ht (k x hx) (k z hz), CoreArithmeticNs3666.convex_measure_eq_lem_5064]

theorem MatrixLinearExpansionNs.coreArithmeticDef_824 {Ξ h_step_hyp_16826 x y : W.M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (h : MatrixLinearExpansionNs Ξ x y)
    (hN : ConvexMeasureConeNs14 y) (hk : ∀ p : W.M.F, ConvexMeasureConeNs18 p → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 p ∧ tensorLiouvilleDef_126 Ξ p = 0) (t : ℝ≥0) :
    ConvexMeasureConeNs14 (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := tendsto_eq_lem_194 Ξ (CoreArithmeticNs3666.box x (t • Ξ)) (CoreArithmeticNs3666.box y (t • Ξ))
  simp only [convex_measure_eq_zero_lem_602] at hlim
  have hle := convex_measure_le_lem_2950 h_step_hyp_60028 (x := CoreArithmeticNs3666.box x (t • Ξ))
    ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_6714 h_step_hyp_60028) hy ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3316 h_step_hyp_60028) (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 h_step_hyp_60028) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (tendsto_eq_lem_194 Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    CoreArithmeticNs3666.convex_measure_eq_lem_500 (CoreArithmeticNs3666.box y _), convex_measure_eq_lem_5638 h_step_hyp_60028 hy (hk p hp).1 t, CoreArithmeticNs3666.convex_measure_eq_lem_500 p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, CoreArithmeticNs3666.convex_measure_eq_lem_500 p y]


variable [W.IsDense]

theorem propIndicator {I : Finset CombinatoricsGraphNs16} {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : ConvexMeasureNs1804 W I S) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (S ⊓ CoreArithmeticNs170.Sub.pow ι U) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 U :=
  convex_measure_prop_lem_1552 hU hS

theorem disjoint_eq_zero_lem_6 {B : WittSubspaceNs122} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) : tensorLiouvilleDef_126 x y = 0 :=
  convex_measure_eq_lem_3466 B.g⁻¹ x y ▸ convex_measure_eq_zero_lem_664 (ConvexMeasureConeNs14.g hN _) hx hy

theorem convex_measure_eq_zero_of_disjoint_lem_2 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I' y) : tensorLiouvilleDef_126 x y = 0 :=
  convex_measure_eq_zero_lem_664 hN hx (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred hy hd)

private theorem convex_measure_prop_lem_1132 {Γ : Type} {Z : towerBound → Γ} {x : W.M.F} (hx : ConvexMeasureConeNs2 Z x) {B : WittSubspaceNs122}
    (hB : B.IsConvexMeasureLePred136 Z) : B.ArtinGaloisNs2186 x := by
  have h_step_hyp_20834 := CombinatoricsGraphNs104.convex_measure_eq_lem_2792 hB B.g⁻¹
  rw [CombinatoricsGraphNs104.disjoint_eq_lem_70] at h_step_hyp_20834
  have h_lin_indep_not_hyp : DependsOn (convex_measure_eq_lem_1760 B.g⁻¹ Z) ↑B.I := convex_measure_iff_lem_274.2 (by
    simpa [WittSubspaceNs122.IsConvexMeasureLePred136, WittSubspaceNs122.polynomialRingsDef_42, WittSubspaceNs122.core_arithmetic_le_lem_6, ConvexMeasureNs106.ideal_eq_lem_112, ConvexMeasureNs106.ArtinGaloisNs2186] using h_step_hyp_20834)
  have hc := closed_abs_mem_lem_4 (X := W.M.F) {g | convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 B.g⁻¹ Z) = convex_measure_eq_lem_1760 B.g⁻¹ Z}
  have h : absDef_484 (convex_measure_eq_lem_1760 B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := CoreArithmeticNs176.convex_measure_mem_lem_500
    (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hc.1 hc.2) (fun g hg => ConvexMeasureConeNs2.smul hx B.g⁻¹ g hg)
  exact (h ▸ convex_measure_prop_lem_712 h_lin_indep_not_hyp (B.g⁻¹ • x) : ConvexMeasureConeNs26 B.I (B.g⁻¹ • x))

theorem convex_measure_eq_zero_lem_192 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    (hy : ConvexMeasureConeNs2 Z' y) : tensorLiouvilleDef_126 x y = 0 :=
  let ⟨_, h_mem_hyp_1824, zmodZmodDef_144⟩ := Indep.core_arithmetic_ne_zero_lem_424 h
  disjoint_eq_zero_lem_6 hN (convex_measure_prop_lem_1132 hx h_mem_hyp_1824) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy zmodZmodDef_144)

private theorem convex_measure_eq_lem_6338 {p : W.M.F} (hp : ConvexMeasureConeNs18 p) (I : Finset CombinatoricsGraphNs16) : ConvexMeasureNs352 W I p :=
  ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 {x p : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : IsConvexMeasureExistsPred128 x) (hp : ConvexMeasureConeNs18 p) : tensorLiouvilleDef_126 x p = 0 :=
  convex_measure_eq_zero_lem_664 hN hx.choose_spec (convex_measure_eq_lem_6338 hp _)

private theorem convex_measure_eq_lem_1476 {B : WittSubspaceNs122} {x x' y y' : W.M.F} (hx : ConvexMeasureConeNs14 x) (hxB : B.ArtinGaloisNs2186 x)
    (hx' : x' = x ∨ x' = 0) (hy : WittSubspaceNs122.MatrixLinearNs2764 W B y) (hy' : WittSubspaceNs122.MatrixLinearNs2764 W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : ConvexMeasureConeNs22 {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (CoreArithmeticNs3666.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, convex_measure_eq_lem_2438] using convex_measure_eq_zero_lem_602 0 x a b⟩ }
  refine convex_measure_eq_lem_2002 hcone (WittSubspaceNs122.closed_abs_eq_lem_18 B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [convex_measure_eq_lem_1146, disjoint_eq_zero_lem_6 hx hxB hz, mul_zero]

theorem convex_measure_eq_lem_6892 {B : WittSubspaceNs122} {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y)
    (hy' : B.MatrixLinearNs2764 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (convex_measure_eq_lem_1476 hN hx (Or.inl rfl) hy hy').1
  · simpa only [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] using (convex_measure_eq_lem_1476 hN hx (Or.inr rfl) hy hy').2.2.symm

theorem convex_measure_eq_lem_3186 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, h_mem_hyp_1824, zmodZmodDef_144⟩ := Indep.core_arithmetic_ne_zero_lem_424 h
  convex_measure_eq_lem_6892 hN (convex_measure_prop_lem_1132 hx h_mem_hyp_1824) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy zmodZmodDef_144) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy' zmodZmodDef_144)

theorem convex_measure_prop_lem_594 {B : WittSubspaceNs122} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : B.ArtinGaloisNs2186 x) (hy : B.MatrixLinearNs2764 W y) (hN' : ConvexMeasureConeNs14 y) :
    ConvexMeasureConeNs14 (x ⊞₂ y) := fun p hp => by
  have e := (convex_measure_eq_lem_1476 hN hx (Or.inr rfl) hy (y' := p) <| by
    show ConvexMeasureNs352 W B.I (B.g⁻¹ • p); rw [hp]; exact convex_measure_eq_lem_6338 hp _).2.1
  rw [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at e
  exact e ▸ hN' p hp

theorem convex_measure_eq_lem_2246 {B : WittSubspaceNs122} {𝒦 : Set W.M.F} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (hN : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.MatrixLinearNs2764 W y) (hy' : B.MatrixLinearNs2764 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  convex_measure_eq_lem_2002 h_step_hyp_13302 (WittSubspaceNs122.closed_abs_eq_lem_18 B).1 (fun u hu _ core_arithmetic_eq_lem_15176 => disjoint_eq_zero_lem_6 (hN u hu).1 (hN u hu).2 core_arithmetic_eq_lem_15176)
    hx hx' hy hy'

theorem convex_measure_eq_lem_7626 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hN' : ConvexMeasureConeNs14 x') (h_ne_zero_hyp_1820 : ConvexMeasureConeNs14 (x ⊞₂ x')) (hx : ConvexMeasureConeNs2 Z x) (hx' : ConvexMeasureConeNs2 Z x') (hy : ConvexMeasureConeNs2 Z' y)
    (hy' : ConvexMeasureConeNs2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := abs_exists_lem_396 x x'
  have prod_prop_lem : ConvexMeasureConeNs2 Z (x ⊞₂ x') := (closed_abs_eq_lem_2 Z).1.box _ hx _ hx'
  refine convex_measure_eq_lem_2002 ⟨matrix_linear_exists_of_mvpoly_poly_lem_80.zero, matrix_linear_exists_of_mvpoly_poly_lem_80.smul, matrix_linear_exists_of_mvpoly_poly_lem_80.box⟩ (closed_abs_eq_lem_2 Z').1 ?_
    ⟨1, 0, by rw [one_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852]⟩
    ⟨0, 1, by rw [one_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2438]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
  refine convex_measure_eq_zero_lem_844 ?_ ?_ ?_ a b <;> rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
  exacts [convex_measure_eq_zero_lem_192 h hN hx hu, convex_measure_eq_zero_lem_192 h hN' hx' hu, (convex_measure_eq_zero_lem_192 h h_ne_zero_hyp_1820 prod_prop_lem hu).le]

theorem convex_measure_eq_lem_350 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) : absDef_564 (x ⊞₂ y) = absDef_564 y ∧ (ConvexMeasureConeNs14 y → ConvexMeasureConeNs14 (x ⊞₂ y)) := by
  have hip : ∀ p, ConvexMeasureConeNs18 p → tensorLiouvilleDef_126 (x ⊞₂ y) p = tensorLiouvilleDef_126 y p := fun p hp => by
    have e := (convex_measure_eq_lem_7626 h hN (fun q _ => (CoreArithmeticNs3666.convex_measure_eq_zero_lem_578 q).le)
      (by rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2852]) hx (closed_abs_eq_lem_2 Z).1.zero hy (ConvexMeasureConeNs18.polynomial_rings_exists_lem hp Z')).2.1
    rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2438, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, zero_add] at e
  have hinv := closed_abs_mem_lem_4 (X := W.M.F) Set.univ
  exact ⟨convex_measure_eq_of_closed_lem_2 (𝒦 := {p | ConvexMeasureConeNs18 p}) (by simpa [ConvexMeasureConeNs18] using hinv.1)
    (by simpa [ConvexMeasureConeNs18] using hinv.2) hip, fun h_le_hyp_5110 p hp => (hip p hp).trans_le (h_le_hyp_5110 p hp)⟩

section
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, towerBound → Γ α}
private noncomputable def IsAbsMemPred6 (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem convex_measure_mem_of_abs_lem {K : Set X} (hK : ConvexMeasureConeNs22 K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → IsAbsMemPred6 l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (convex_measure_mem_of_abs_lem hK fun i hi => h i (by simp [hi]))

private theorem convex_measure_mem_lem_124 {u : σ → W.M.F} (hu : ∀ α, ConvexMeasureConeNs2 (Z α) (u α)) (l : List σ) :
    ConvexMeasureConeNs2 (fun ω (β : {β // β ∈ l}) => Z β ω) (IsAbsMemPred6 l u) :=
  convex_measure_mem_of_abs_lem (closed_abs_mem_lem_4 _).1 fun β hβ =>
    ConvexMeasureConeNs2.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem convex_measure_mem_lem_138 [Fintype σ] (h : CombinatoricsGraphNs454 Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, lin_indep_submodule_disjoint_exists_lem, dep⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 h
  have key : Indep (convex_measure_eq_lem_1760 g (Z a)) (convex_measure_eq_lem_1760 g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    convex_measure_prop_of_disjoint_lem_2 (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        lin_indep_submodule_disjoint_exists_lem fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [convex_measure_eq_lem_1760, Function.comp_def, Equiv.Perm.inv_def] using Indep.convex_measure_eq_lem_1760 key g⁻¹

private theorem convex_measure_eq_lem_1914 [W.IsDense] [Fintype σ] (h : CombinatoricsGraphNs454 Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, ConvexMeasureConeNs22 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      ConvexMeasureConeNs14 (IsAbsMemPred6 l x) ∧ ConvexMeasureConeNs14 (IsAbsMemPred6 l x') ∧
      dist (IsAbsMemPred6 l x) (IsAbsMemPred6 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      tensorLiouvilleDef_126 (IsAbsMemPred6 l x) (IsAbsMemPred6 l x') = (l.map fun α => tensorLiouvilleDef_126 (x α) (x' α)).sum ∧
      box (IsAbsMemPred6 l x) (IsAbsMemPred6 l x') = IsAbsMemPred6 l (fun α => box (x α) (x' α))
  | [], _ => by simp [IsAbsMemPred6, convex_measure_eq_lem_2852, ConvexMeasureConeNs14, convex_measure_eq_zero_lem_578]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := convex_measure_eq_lem_1914 h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := convex_measure_mem_lem_138 h (List.nodup_cons.1 hl).1
    have f := convex_measure_mem_lem_124 (fun α => (hN α _ (hx α)).2) l
    have f' := convex_measure_mem_lem_124 (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨sum_le_lem_288, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := convex_measure_eq_lem_7626 ind sum_le_lem_288 na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(convex_measure_eq_lem_350 ind sum_le_lem_288 ha f).2 n, (convex_measure_eq_lem_350 ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [IsAbsMemPred6, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem sum_eq_lem_2354 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} {Z' : towerBound → Δ}
    (h : CombinatoricsGraphNs454 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_step_hyp_13302 : ∀ α, ConvexMeasureConeNs22 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ x) ∧
    dist (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ y) (core_arithmetic_prop_lem_1546 Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ y) (core_arithmetic_prop_lem_1546 Finset.univ x' ⊞₂ y') = ∑ α, tensorLiouvilleDef_126 (x α) (x' α) + tensorLiouvilleDef_126 y y' ∧
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := convex_measure_eq_lem_1914 h h_step_hyp_13302 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → ConvexMeasureConeNs2 (fun ω α => Z α ω) (core_arithmetic_prop_lem_1546 .univ u) :=
    fun u hu => ConvexMeasureConeNs2.mono (convex_measure_mem_lem_124 (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (h_step_hyp_13302 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := convex_measure_eq_lem_7626 h' n n' (b ▸ (convex_measure_eq_lem_1914 h h_step_hyp_13302 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type}
private theorem convex_measure_eq_of_abs_lem_8 (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • IsAbsMemPred6 l u = IsAbsMemPred6 l (fun i => c • u i)
  | [] => CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | _ :: l => (CoreArithmeticNs3666.convex_measure_eq_lem_5054 ..).trans (congrArg _ (convex_measure_eq_of_abs_lem_8 c u l))

private theorem convex_measure_lt_of_abs_lem [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → IsAbsMemPred6 l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [IsAbsMemPred6, List.map_cons, List.foldr_cons, ← IsAbsMemPred6,
      convex_measure_lt_of_abs_lem hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [convex_measure_eq_lem_2852, convex_measure_eq_lem_5090 (0 : X), eq_comm]

end

theorem convex_measure_mem_lem_294 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    {x : σ → W.M.F} (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := convex_measure_eq_lem_1914 h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ convex_measure_mem_lem_142 a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (CoreArithmeticNs3666.convex_measure_eq_lem_1146 ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have prod_prop_lem (c d : σ → ℝ≥0) : box (IsAbsMemPred6 l fun α => c α • x α) (IsAbsMemPred6 l fun α => d α • x α) =
      IsAbsMemPred6 l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, convex_measure_mem_lem_142, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = IsAbsMemPred6 l fun α => c α • x α},
    ⟨⟨0, ((convex_measure_eq_of_abs_lem_8 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (convex_measure_eq_of_abs_lem_8 a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ prod_prop_lem c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [prod_prop_lem, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [convex_measure_lt_of_abs_lem (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem convex_measure_prop_lem_598 {a a' y : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (hy : tensorLiouvilleDef_126 a y = 0)
    (hy' : tensorLiouvilleDef_126 a' y = 0) :
    FilteredRingGrading.WittSubspacePointsNs4 a a' y ∧ tensorLiouvilleDef_126 a y = 0 ∧ tensorLiouvilleDef_126 a' y = 0 :=
  ⟨(FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h y).2 (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 y a, CoreArithmeticNs3666.convex_measure_eq_lem_500 y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem convex_measure_eq_zero_lem_976 {B : WittSubspaceNs122} {a a' y : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ B.ArtinGaloisNs2186 a)
    (ha' : ConvexMeasureConeNs14 a' ∧ B.ArtinGaloisNs2186 a') (hy : B.MatrixLinearNs2764 W y) : FilteredRingGrading.WittSubspacePointsNs4 a a' y ∧ tensorLiouvilleDef_126 a y = 0 ∧ tensorLiouvilleDef_126 a' y = 0 :=
  convex_measure_prop_lem_598 h (disjoint_eq_zero_lem_6 ha.1 ha.2 hy) (disjoint_eq_zero_lem_6 ha'.1 ha'.2 hy)

theorem convex_measure_eq_zero_lem_154 {a a' p : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ IsConvexMeasureExistsPred128 a) (ha' : ConvexMeasureConeNs14 a' ∧ IsConvexMeasureExistsPred128 a')
    (hp : ConvexMeasureConeNs18 p) : FilteredRingGrading.WittSubspacePointsNs4 a a' p ∧ tensorLiouvilleDef_126 a p = 0 ∧ tensorLiouvilleDef_126 a' p = 0 :=
  convex_measure_prop_lem_598 h (ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 ha.1 ha.2 hp) (ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 ha'.1 ha'.2 hp)

private theorem convex_measure_prop_lem_298 [W.IsDense] {a a' x : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ IsConvexMeasureExistsPred128 a)
    (ha' : ConvexMeasureConeNs14 a' ∧ IsConvexMeasureExistsPred128 a') (hx : ConvexMeasureConeNs14 x) (hk : FilteredRingGrading.WittSubspacePointsNs4 a a' x) (c : ℝ≥0) :
    ConvexMeasureConeNs14 (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨abs_ne_zero_lem_140, hap, -⟩ := convex_measure_eq_zero_lem_154 h ha ha' hp
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, convex_measure_eq_lem_5638 h hk abs_ne_zero_lem_140 c, CoreArithmeticNs3666.convex_measure_eq_lem_500 p x, CoreArithmeticNs3666.convex_measure_eq_lem_500 p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem convex_measure_prop_lem_938 {a a' x : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') (ha : ConvexMeasureConeNs14 a ∧ IsConvexMeasureExistsPred128 a)
    (ha' : ConvexMeasureConeNs14 a' ∧ IsConvexMeasureExistsPred128 a')
    (hx : ConvexMeasureConeNs14 x) (hk : FilteredRingGrading.WittSubspacePointsNs4 a a' x) (c : ℝ≥0) : ConvexMeasureConeNs14 (x ⊞₂ c • a) ∧ ConvexMeasureConeNs14 (x ⊞₂ c • a') :=
  ⟨convex_measure_prop_lem_298 h ha ha' hx hk c, convex_measure_prop_lem_298 (FilteredRingGrading.ConvexMeasureShiftNs.symm h) ha' ha hx hk.symm c⟩

theorem val_mem_lem {B : WittSubspaceNs122} {x wittSubspaceDef_1026 : W.M.F} (hx : ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x) (hxc : ConvexMeasureConeNs14 wittSubspaceDef_1026 ∧ B.ArtinGaloisNs2186 wittSubspaceDef_1026)
    (h : x ⊞₂ wittSubspaceDef_1026 = B.top W) :
    FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧ ConvexMeasureConeNs14 (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧ B.ArtinGaloisNs2186 (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) ∧
    ∀ u, B.ArtinGaloisNs2186 u → (FilteredRingGrading.WittSubspacePointsNs4 x (wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) u ↔ tensorLiouvilleDef_126 u (B.top W) ≤ tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 u wittSubspaceDef_1026) := by
  have h_eq_hyp_3362 := (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) B).symm
  have IsNormNormLePred := (WittSubspaceNs122.convex_measure_eq_lem_4804 hxc.2).symm
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs x (box wittSubspaceDef_1026 (WittSubspaceNs122.mvpoly_poly_eq_lem_14 W B)) := by
    unfold FilteredRingGrading.ConvexMeasureShiftNs
    rw [← FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1594 h_eq_hyp_3362 (WittSubspaceNs122.convex_measure_eq_lem_4804 hx.2).symm IsNormNormLePred, h]
    exact WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have h_eq_hyp_1852 := (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B).2
  refine ⟨matrix_linear_eq_lem_3368, fun p hp => ?_, (closed_abs_eq_lem_8 (X := W.M.F) B).1.box _ hxc.2 _ h_eq_hyp_1852,
    fun u hu => ?_⟩
  · have hoff : WittSubspaceNs122.MatrixLinearNs2764 W B p := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (ConvexMeasureConeNs18.polynomial_rings_exists_lem hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [convex_measure_eq_lem_500, FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_le_lem_3684 h_eq_hyp_3362 IsNormNormLePred (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 hoff).symm, convex_measure_eq_lem_500 p, convex_measure_eq_lem_500 p]
    linarith [disjoint_eq_zero_lem_6 hxc.1 hxc.2 hoff, disjoint_eq_zero_lem_6 (WittSubspaceNs122.coreArithmeticDef_824 B).2 h_eq_hyp_1852 hoff]
  · have e := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (WittSubspaceNs122.matrix_linear_eq_lem_3368 B) u).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hu)
    have le := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 matrix_linear_eq_lem_3368 u
    rw [FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 matrix_linear_eq_lem_3368]
    rw [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_le_lem_3684 h_eq_hyp_3362 IsNormNormLePred (WittSubspaceNs122.convex_measure_eq_lem_4804 hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem convex_measure_mem_lem_406 (h : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F) {x : W.M.F} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) : ConvexMeasureConeNs14 x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε := fun S =>
    (by rw [ConvexMeasureNs210.IsDense.dense]; trivial : S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 Unit)
  have e : p.matrix_linear_eq_lem_3254.convex_measure_eq_lem_126 p.integrable_integral_eq_of_tendsto_lem = p := by
    simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_364, neg_add_cancel, FilteredRingGrading.convex_measure_eq_lem_2798]
  rw [← e, FilteredRingGrading.convex_measure_eq_lem_5708, W.prime_eq_zero_lem_10 h dense p fun g => hp g, convex_measure_eq_zero_lem_128, hx,
    mul_zero, add_zero]


end PlacedTensorLiouville.MatrixLinearNs370
