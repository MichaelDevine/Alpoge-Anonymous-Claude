module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' m m' u x y : X}

theorem core_arithmetic_eq_lem_7050 (h : n ⊞₂ n' = 0) (hu : ConvexMeasureNs1122 n n' u) (hx : ConvexMeasureNs1122 n n' x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ θ • n') x = tensorLiouvilleDef_126 u x - θ * tensorLiouvilleDef_126 n x := by
  have e : tensorLiouvilleDef_126 x n + tensorLiouvilleDef_126 x n' = 0 := hx
  rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 ((convex_measure_eq_lem_5090 n' n).trans h) θ) (hu.symm.abs_eq_lem_10 θ) (hx.symm.abs_eq_lem_10 θ),
    convex_measure_eq_lem_5064, convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 n, eq_neg_of_add_eq_zero_right e]
  ring

theorem core_arithmetic_eq_lem_14712 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) (hx' : ConvexMeasureNs1122 m m' x)
    (hy' : ConvexMeasureNs1122 m m' y) (hn : ConvexMeasureNs1122 m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 h' (hx'.box h' hy') hn, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 h' (hx'.box h' hn) hy', convex_measure_eq_lem_5090 x y, ConvexMeasureNs1122.convex_measure_eq_lem_18 h hy hx,
    convex_measure_eq_lem_5090 y]
end Cone

variable {I J : Finset CombinatoricsGraphNs16}

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) := convex_measure_iff_lem_274.2 le_rfl
theorem combinatorics_graph_eq_lem_6060 (h : I ⊆ J) : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) (IsPrimeLePred116 J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem core_arithmetic_eq_lem_10832 (I J : Finset CombinatoricsGraphNs16) : IsConvexMeasureEqPred184 (IsPrimeLePred116 (I ∪ J)) (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I) (IsPrimeLePred116 J)) := fun _ _ e =>
  (convex_measure_eq_lem_2564 I J).ge (show (coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 J) _ _ from Prod.ext_iff.1 e)
theorem core_arithmetic_eq_lem_21136 (I J : Finset CombinatoricsGraphNs16) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I) (IsPrimeLePred116 J)) (IsPrimeLePred116 (I ∪ J)) := fun _ _ e =>
  Prod.ext (combinatorics_graph_eq_lem_6060 Finset.subset_union_left _ _ e) (combinatorics_graph_eq_lem_6060 Finset.subset_union_right _ _ e)
theorem core_arithmetic_eq_lem_3122 {Γ : Type} {Z : towerBound → Γ} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) :=
  fun _ _ e => convex_measure_iff_lem_274.1 h e

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

theorem matrix_linear_eq_lem_10510 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs26 I (convexMeasureDef_424 W I) := convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
theorem matrix_linear_eq_lem_8038 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs14 (convexMeasureDef_424 W I) := convex_measure_eq_lem_858 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩
theorem core_arithmetic_eq_lem_9108 {g : convexMeasureDef_312} (hg : Renaming g.1 I) : g • convexMeasureDef_424 W I = convexMeasureDef_424 W I :=
  (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨g, I⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 I) hg.convex_measure_eq_lem_6970.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem convex_measure_eq_zero_lem_354 (h : ConvexMeasureConeNs26 I x) : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x := (disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 h.polynomial_rings_prop_lem_2038
theorem disjoint_le_lem_16 (h : ConvexMeasureConeNs26 J x) (hd : Disjoint I J) : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x :=
  (disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 fun t => convex_measure_eq_lem_4306 (h.IsTensorLiouvilleLtPred hd t)

private theorem core_arithmetic_le_of_disjoint_lem_6 (hd : Disjoint I J) (hu : ConvexMeasureConeNs26 I u) (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)) x ≤ tensorLiouvilleDef_126 (u ⊞₂ θ • convexMeasureDef_424 W I) x := by
  have polynomialRingsDef_452 := convex_measure_eq_zero_lem_354 (hx.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))
  have level : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J))) + tensorLiouvilleDef_126 x (convexMeasureDef_424 W (I ∪ J)) = 0 := polynomialRingsDef_452
  have split := convex_measure_le_lem_3684 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W (I ∪ J))
  have pos := convex_measure_le_lem_1746 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 (discr_measurable_eq_lem J) (show ConvexMeasureNs956 x from ⟨_, hx⟩)
  have low := convex_measure_le_lem_3684 x u (θ • convexMeasureDef_424 W I)
  rw [← convex_measure_eq_of_disjoint_lem_68 hd, convex_measure_eq_lem_500 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J))] at split
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x (_ ⊞₂ _), convex_measure_eq_lem_500 x u] at low
  rw [core_arithmetic_eq_lem_7050 (disjoint_eq_lem_36 _) (convex_measure_eq_zero_lem_354 (hu.mono Finset.subset_union_left)) polynomialRingsDef_452, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W _) x]
  nlinarith [θ.coe_nonneg]

private theorem core_arithmetic_le_of_disjoint_lem (hd : Disjoint I J) (hu : ConvexMeasureConeNs26 I u) (hx : ConvexMeasureConeNs26 I x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ θ • convexMeasureDef_424 W I) x ≤ tensorLiouvilleDef_126 (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)) x := by
  have polynomialRingsDef_452 := convex_measure_eq_zero_lem_354 hx
  have level : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) + tensorLiouvilleDef_126 x (convexMeasureDef_424 W I) = 0 := polynomialRingsDef_452
  have split := convex_measure_le_lem_3684 x (convexMeasureDef_424 W I) (convexMeasureDef_424 W J)
  have low := convex_measure_le_lem_3684 x u (θ • convexMeasureDef_424 W (I ∪ J))
  rw [← convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_500 x (convexMeasureDef_424 W J), convex_measure_eq_zero_of_disjoint_lem_2 hd.symm (matrix_linear_eq_lem_8038 J) (matrix_linear_eq_lem_10510 J) hx] at split
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x (_ ⊞₂ _), convex_measure_eq_lem_500 x u] at low
  rw [core_arithmetic_eq_lem_7050 (disjoint_eq_lem_36 _) (convex_measure_eq_zero_lem_354 hu) polynomialRingsDef_452, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W _) x]
  nlinarith [θ.coe_nonneg]

theorem core_arithmetic_eq_of_disjoint_lem_16 (hd : Disjoint I J) (hu : ConvexMeasureConeNs26 I u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 (I ∪ J)) (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)) = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  obtain ⟨cone, closed⟩ := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 (I ∪ J))
  obtain ⟨h_step_hyp_21734, h_step_hyp_48956⟩ := closed_abs_eq_lem_2 (X := W.M.F) (IsPrimeLePred116 I)
  obtain ⟨mem, sq, -, -, sum_ne_zero_of_abs_lem⟩ := convex_measure_le_of_closed_lem cone closed (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := convex_measure_le_of_closed_lem h_step_hyp_21734 h_step_hyp_48956 (u ⊞₂ θ • convexMeasureDef_424 W I)
  rw [absDef_484, absDef_484]
  set p := proj {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) y} (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J))
  set p₁ := proj {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} (u ⊞₂ θ • convexMeasureDef_424 W I)
  have core_arithmetic_eq_lem_17920 : absDef_310 I p = absDef_484 (IsPrimeLePred116 I) p :=
    convex_measure_eq_of_disjoint_lem_10 hd (convex_measure_eq_lem_6710 I) (convex_measure_eq_lem_6710 J) (ConvexMeasureConeNs2.mono mem (core_arithmetic_eq_lem_10832 I J))
  have avg : tensorLiouvilleDef_126 p (u ⊞₂ θ • convexMeasureDef_424 W I) ≤ tensorLiouvilleDef_126 (absDef_310 I p) (u ⊞₂ θ • convexMeasureDef_424 W I) :=
    (convex_measure_le_of_closed_lem (closed_disjoint_abs_exists_lem I).1 (closed_disjoint_abs_exists_lem I).2 p).2.2.1 _
      ((closed_disjoint_abs_exists_lem I).1.box _ hu _ ((closed_disjoint_abs_exists_lem I).1.smul θ _ (matrix_linear_eq_lem_10510 I)))
  have down := core_arithmetic_le_of_disjoint_lem_6 hd hu mem θ
  have top := le₁ _ (convex_measure_le_of_closed_lem h_step_hyp_21734 h_step_hyp_48956 p).1
  have cs := (le_abs_self _).trans (abs_le_lem_606 p₁ (absDef_484 (IsPrimeLePred116 I) p))
  have short : norm_integral_eq_of_measurable_lem (absDef_484 (IsPrimeLePred116 I) p) ≤ norm_integral_eq_of_measurable_lem p := by
    have := CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem h_step_hyp_21734 h_step_hyp_48956 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (convex_measure_eq_zero_lem_728 _)
  rw [core_arithmetic_eq_lem_17920, convex_measure_eq_lem_500 p, convex_measure_eq_lem_500 (absDef_484 _ _)] at avg
  have norm : norm_integral_eq_of_measurable_lem p ^ 2 ≤ norm_integral_eq_of_measurable_lem p₁ * norm_integral_eq_of_measurable_lem p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (convex_measure_eq_zero_lem_728 _))))))
  have up := core_arithmetic_le_of_disjoint_lem hd hu (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 mem₁ (convex_measure_eq_lem_6710 I)) θ
  have close := sum_ne_zero_of_abs_lem p₁ (ConvexMeasureConeNs2.mono mem₁ (combinatorics_graph_eq_lem_6060 Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem p - norm_integral_eq_of_measurable_lem p₁)]

theorem core_arithmetic_eq_lem_9052 (h : I ⊆ J) (hu : ConvexMeasureConeNs26 I u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 J) (u ⊞₂ θ • convexMeasureDef_424 W J) = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  rw [← core_arithmetic_eq_of_disjoint_lem_16 (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem core_arithmetic_eq_lem_12272 (hI : ConvexMeasureConeNs26 I u) (matrix_eq_zero_lem_168 : ConvexMeasureConeNs26 J u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) = absDef_484 (IsPrimeLePred116 J) (u ⊞₂ θ • convexMeasureDef_424 W J) :=
  (core_arithmetic_eq_lem_9052 Finset.subset_union_left hI θ).symm.trans (core_arithmetic_eq_lem_9052 Finset.subset_union_right matrix_eq_zero_lem_168 θ)

theorem core_arithmetic_eq_of_disjoint_lem_14 (hd : Disjoint I J) {u₁ tensorLiouvilleDef_56 : W.M.F} (h₁ : ConvexMeasureConeNs26 I u₁) (h₂ : ConvexMeasureConeNs26 J tensorLiouvilleDef_56) (θ : ℝ≥0) :
    (u₁ ⊞₂ tensorLiouvilleDef_56) ⊞₂ θ • convexMeasureDef_424 W (I ∪ J) = (u₁ ⊞₂ θ • convexMeasureDef_424 W I) ⊞₂ (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J) := by
  rw [convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_5054]
  exact core_arithmetic_eq_lem_14712 (convex_measure_eq_zero_lem_706 (disjoint_eq_lem_36 I).symm θ) (convex_measure_eq_zero_lem_706 (disjoint_eq_lem_36 J).symm θ)
    ((convex_measure_eq_zero_lem_354 h₁).symm.abs_eq_lem_10 θ) ((disjoint_le_lem_16 h₂ hd).symm.abs_eq_lem_10 θ) ((disjoint_le_lem_16 h₁ hd.symm).symm.abs_eq_lem_10 θ)
    ((convex_measure_eq_zero_lem_354 h₂).symm.abs_eq_lem_10 θ) (((disjoint_le_lem_16 (matrix_linear_eq_lem_10510 I) hd.symm).symm.smul θ).abs_eq_lem_10 θ)

theorem core_arithmetic_le_of_disjoint_lem_2 (hd : Disjoint I J) {u₁ tensorLiouvilleDef_56 : W.M.F} (h₁ : ConvexMeasureConeNs26 I u₁) (h₂ : ConvexMeasureConeNs26 J tensorLiouvilleDef_56) (θ : ℝ≥0)
    (n₁ : ConvexMeasureConeNs14 u₁) (n₁' : ConvexMeasureConeNs14 (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I))) :
    dist (absDef_484 (IsPrimeLePred116 (I ∪ J)) ((u₁ ⊞₂ tensorLiouvilleDef_56) ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)))
        (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I) ⊞₂ absDef_484 (IsPrimeLePred116 J) (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • convexMeasureDef_424 W I) (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I)) *
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 (IsPrimeLePred116 J) (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J))) := by
  have on : ∀ {I : Finset CombinatoricsGraphNs16} {u : W.M.F}, ConvexMeasureConeNs26 I u → ConvexMeasureConeNs26 I (u ⊞₂ θ • convexMeasureDef_424 W I) := fun {I _} hu =>
    (closed_disjoint_abs_exists_lem I).1.box _ hu _ ((closed_disjoint_abs_exists_lem I).1.smul θ _ (matrix_linear_eq_lem_10510 I))
  have loc := (discr_measurable_eq_lem I).1
  rw [core_arithmetic_eq_of_disjoint_lem_14 hd h₁ h₂, convex_measure_eq_lem_4194 (core_arithmetic_eq_lem_10832 I J) (core_arithmetic_eq_lem_21136 I J)]
  exact convex_measure_le_of_disjoint_lem_10 hd (convex_measure_eq_lem_6710 I) (convex_measure_eq_lem_6710 J) (on h₁) (on h₂)
    (convex_measure_prop_lem_938 (disjoint_eq_lem_36 I) ⟨convex_measure_eq_lem_3042 loc, (convex_measure_eq_lem_6708 loc).convex_measure_eq_lem_4508 loc⟩ ⟨matrix_linear_eq_lem_8038 I, I, matrix_linear_eq_lem_10510 I⟩ n₁ h₁.polynomial_rings_prop_lem_2038 θ).2 n₁'

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs
