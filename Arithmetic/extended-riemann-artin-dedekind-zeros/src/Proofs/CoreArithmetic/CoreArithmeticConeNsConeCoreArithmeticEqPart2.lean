module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs

open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' m m' u x y : X}

theorem core_arithmetic_eq_lem_7050 (h : n ⊞₂ n' = 0) (hu : ConvexMeasureNs1122 n n' u) (hx : ConvexMeasureNs1122 n n' x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ θ • n') x = tensorLiouvilleDef_126 u x - θ * tensorLiouvilleDef_126 n x := by
  have hx' : tensorLiouvilleDef_126 x n + tensorLiouvilleDef_126 x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [convex_measure_eq_lem_5090]; exact convex_measure_eq_zero_lem_706 h θ
  rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 h2 (hu.symm.abs_eq_lem_10 θ) (hx.symm.abs_eq_lem_10 θ), convex_measure_eq_lem_5064,
    convex_measure_eq_lem_500 x u, convex_measure_eq_lem_500 n x]
  linear_combination (θ : ℝ) * hx'

theorem core_arithmetic_eq_lem_14712 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y)
    (hx' : ConvexMeasureNs1122 m m' x) (hy' : ConvexMeasureNs1122 m m' y) (hn : ConvexMeasureNs1122 m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [convex_measure_eq_lem_5090 x y, ConvexMeasureNs1122.convex_measure_eq_lem_18 h hy hx, convex_measure_eq_lem_5090]
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 h' (ConvexMeasureNs1122.box h' hx' hy') hn, e, ConvexMeasureNs1122.convex_measure_eq_lem_18 h' (ConvexMeasureNs1122.box h' hx' hn) hy']

end Cone

variable {I J : Finset CombinatoricsGraphNs16}

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I

theorem combinatorics_graph_eq_lem_6060 (h : I ⊆ J) : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) (IsPrimeLePred116 J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem core_arithmetic_eq_lem_10832 (I J : Finset CombinatoricsGraphNs16) : IsConvexMeasureEqPred184 (IsPrimeLePred116 (I ∪ J)) (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I) (IsPrimeLePred116 J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem core_arithmetic_eq_lem_21136 (I J : Finset CombinatoricsGraphNs16) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I) (IsPrimeLePred116 J)) (IsPrimeLePred116 (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem core_arithmetic_eq_lem_3122 {Γ : Type} {Z : towerBound → Γ} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

private theorem core_arithmetic_eq_lem_20238 (I : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.ArtinGaloisNs2422 (⊤ : ConvexMeasureNs106 CombinatoricsGraphNs16) I).ConvexMeasureNs1992 I := by
  classical exact ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top

theorem matrix_linear_eq_lem_10510 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs26 I (convexMeasureDef_424 W I) := convex_measure_exists_lem_350 (core_arithmetic_eq_lem_20238 I)

theorem matrix_linear_eq_lem_8038 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs14 (convexMeasureDef_424 W I) := convex_measure_eq_lem_858 ⟨I, core_arithmetic_eq_lem_20238 I⟩

theorem core_arithmetic_eq_lem_9108 {g : convexMeasureDef_312} (hg : Renaming g.1 I) : g • convexMeasureDef_424 W I = convexMeasureDef_424 W I := by
  classical
  rw [convexMeasureDef_424, convex_measure_eq_lem_3964 g ⟨I, core_arithmetic_eq_lem_20238 I⟩]
  congr 1; funext t; simp only [ConvexMeasureNs406.move, ConvexMeasureNs406.ArtinGaloisNs2422]; split_ifs
  exacts [by ext a b; unfold ConvexMeasureNs106.move; simp, by rw [top_inf_eq]; exact hg.convex_measure_eq_lem_6970.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem convex_measure_eq_zero_lem_354 (h : ConvexMeasureConeNs26 I x) : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x :=
  (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 (disjoint_eq_lem_36 I)).mp (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 h)

theorem disjoint_le_lem_16 (h : ConvexMeasureConeNs26 J x) (hd : Disjoint I J) : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x :=
  (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 (disjoint_eq_lem_36 I)).mp fun a => convex_measure_eq_lem_4306 (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred h hd a)

omit [W.IsDense] in
private theorem convex_measure_prop_lem_342 {x : W.M.F} (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 I) x) : ConvexMeasureConeNs26 I x :=
  fun g _ hg hd' => hx g (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg hd'.symm (convex_measure_eq_lem_6710 _))

private theorem core_arithmetic_le_of_disjoint_lem_8 (hd : Disjoint I J) {u x : W.M.F} (hu : ConvexMeasureConeNs26 I u)
    (hx : ConvexMeasureConeNs26 I x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (box u (θ • convexMeasureDef_424 W I)) x ≤ tensorLiouvilleDef_126 (box u (θ • convexMeasureDef_424 W (I ∪ J))) x := by
  have e := core_arithmetic_eq_lem_7050 (disjoint_eq_lem_36 I) (convex_measure_eq_zero_lem_354 hu) (convex_measure_eq_zero_lem_354 hx) θ
  have matrix_eq_zero_lem_168 : tensorLiouvilleDef_126 x (convexMeasureDef_424 W J) = 0 := by
    rw [convex_measure_eq_lem_500]; exact convex_measure_eq_zero_of_disjoint_lem_2 hd.symm (matrix_linear_eq_lem_8038 J) (matrix_linear_eq_lem_10510 J) hx
  have coreArithmeticDef_1500 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) + tensorLiouvilleDef_126 x (convexMeasureDef_424 W I) = 0 := convex_measure_eq_zero_lem_354 hx
  have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 x u (θ • convexMeasureDef_424 W (I ∪ J))
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3684 x (convexMeasureDef_424 W I) (convexMeasureDef_424 W J)) θ.coe_nonneg
  rw [convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_5064] at mvpoly_poly_eq_lem_1986
  rw [convex_measure_eq_of_disjoint_lem_66 hd, e, convex_measure_eq_lem_500 (box _ _), convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I))]
  nlinarith

private theorem core_arithmetic_le_of_disjoint_lem_4 (hd : Disjoint I J) {u x : W.M.F} (hu : ConvexMeasureConeNs26 I u)
    (hx : ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) x) (θ : ℝ≥0) :
    tensorLiouvilleDef_126 (box u (θ • convexMeasureDef_424 W (I ∪ J))) x ≤ tensorLiouvilleDef_126 (box u (θ • convexMeasureDef_424 W I)) x := by
  have hxo : ConvexMeasureConeNs26 (I ∪ J) x := convex_measure_prop_lem_342 hx
  have e := core_arithmetic_eq_lem_7050 (disjoint_eq_lem_36 (I ∪ J))
    (convex_measure_eq_zero_lem_354 fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (convex_measure_eq_zero_lem_354 hxo) θ
  have coreArithmeticDef_1500 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J))) + tensorLiouvilleDef_126 x (convexMeasureDef_424 W (I ∪ J)) = 0 := convex_measure_eq_zero_lem_354 hxo
  have hpos : 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) x :=
    convex_measure_le_lem_1746 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 (discr_measurable_eq_lem J) (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hx (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _))
  have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 x u (θ • convexMeasureDef_424 W I)
  have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3684 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W (I ∪ J))
  rw [← convex_measure_eq_of_disjoint_lem_68 hd] at polynomial_rings_eq_lem_4406
  rw [convex_measure_eq_lem_5064] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 θ.coe_nonneg
  have polynomial_rings_exists_lem_690 : 0 ≤ (θ : ℝ) * tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) := mul_nonneg θ.coe_nonneg (by rwa [convex_measure_eq_lem_500])
  rw [e, convex_measure_eq_lem_500 (box _ _), convex_measure_eq_lem_500 u, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J)))]
  nlinarith

theorem core_arithmetic_eq_of_disjoint_lem_16 (hd : Disjoint I J) (hu : ConvexMeasureConeNs26 I u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 (I ∪ J)) (u ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)) = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  obtain ⟨c₁, k₁⟩ : ConvexMeasureConeNs22 {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} ∧ IsClosed _ := closed_abs_mem_lem_4 _
  obtain ⟨c₂, k₂⟩ : ConvexMeasureConeNs22 {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) y} ∧ IsClosed _ := closed_abs_mem_lem_4 _
  obtain ⟨artinGaloisDef_1328, h_eq_hyp_4270⟩ := closed_disjoint_abs_exists_lem (X := W.M.F) I
  set core_arithmetic_ne_lem_176 := box u (θ • convexMeasureDef_424 W I)
  have pc := convex_measure_le_of_closed_lem c₂ k₂ (box u (θ • convexMeasureDef_424 W (I ∪ J)))
  have pc₁ := convex_measure_le_of_closed_lem c₁ k₁ core_arithmetic_ne_lem_176
  change proj {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) y} _ = proj {y | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} core_arithmetic_ne_lem_176
  set p := proj {y : W.M.F | ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) y} _
  set p₁ := proj {y | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} core_arithmetic_ne_lem_176
  have hp₁ : ConvexMeasureConeNs2 (IsPrimeLePred116 (I ∪ J)) p₁ := ConvexMeasureConeNs2.mono pc₁.1 (combinatorics_graph_eq_lem_6060 Finset.subset_union_left)
  have hq : proj {y | ConvexMeasureConeNs26 I y} p = proj {y | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} p :=
    convex_measure_eq_of_disjoint_lem_10 hd (convex_measure_eq_lem_6710 I) (convex_measure_eq_lem_6710 J) (ConvexMeasureConeNs2.mono pc.1 (core_arithmetic_eq_lem_10832 I J))
  have contDef_4 := convex_measure_le_of_closed_lem artinGaloisDef_1328 h_eq_hyp_4270 p
  have hsq := CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem artinGaloisDef_1328 h_eq_hyp_4270 p
  rw [hq] at contDef_4 hsq
  set q := proj {y | ConvexMeasureConeNs2 (IsPrimeLePred116 I) y} p
  have s1 := core_arithmetic_le_of_disjoint_lem_4 hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := contDef_4.2.2.1 core_arithmetic_ne_lem_176 (artinGaloisDef_1328.box _ hu _ (artinGaloisDef_1328.smul θ _ (matrix_linear_eq_lem_10510 I)))
  have witt_subspace_eq_lem_2272 := pc₁.2.2.1 q (convex_measure_le_of_closed_lem c₁ k₁ p).1
  have witt_subspace_eq_lem_3180 := convex_measure_le_lem_486 p₁ 0 q 0
  simp only [convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_128, sub_zero, add_zero] at witt_subspace_eq_lem_3180
  change tensorLiouvilleDef_126 p₁ q ≤ norm_integral_eq_of_measurable_lem p₁ * norm_integral_eq_of_measurable_lem q at witt_subspace_eq_lem_3180
  have h_step_hyp_6630 : ConvexMeasureConeNs26 I p₁ := convex_measure_prop_lem_712 (convex_measure_eq_lem_6710 I) core_arithmetic_ne_lem_176
  have t1 := core_arithmetic_le_of_disjoint_lem_8 hd hu h_step_hyp_6630 θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [convex_measure_eq_lem_500 p core_arithmetic_ne_lem_176, convex_measure_eq_lem_500 q core_arithmetic_ne_lem_176] at s2
  have hqp : norm_integral_eq_of_measurable_lem q ≤ norm_integral_eq_of_measurable_lem p := by nlinarith [sq_nonneg (dist p q), convex_measure_eq_zero_lem_728 q, convex_measure_eq_zero_lem_728 p]
  have hpp : norm_integral_eq_of_measurable_lem p ≤ norm_integral_eq_of_measurable_lem p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (convex_measure_eq_zero_lem_728 p₁), convex_measure_eq_zero_lem_728 p, convex_measure_eq_zero_lem_728 p₁]
  have has_deriv_eq_lem_62 : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [abs_le_lem_16 p p₁, mul_le_mul hpp hpp (convex_measure_eq_zero_lem_728 p) (convex_measure_eq_zero_lem_728 p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm has_deriv_eq_lem_62 (sq_nonneg _)))

theorem core_arithmetic_eq_lem_9052 (h : I ⊆ J) (hu : ConvexMeasureConeNs26 I u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 J) (u ⊞₂ θ • convexMeasureDef_424 W J) = absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) := by
  have e := core_arithmetic_eq_of_disjoint_lem_16 (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem core_arithmetic_eq_lem_12272 (hI : ConvexMeasureConeNs26 I u) (matrix_eq_zero_lem_168 : ConvexMeasureConeNs26 J u) (θ : ℝ≥0) :
    absDef_484 (IsPrimeLePred116 I) (u ⊞₂ θ • convexMeasureDef_424 W I) = absDef_484 (IsPrimeLePred116 J) (u ⊞₂ θ • convexMeasureDef_424 W J) :=
  (core_arithmetic_eq_lem_9052 Finset.subset_union_left hI θ).symm.trans (core_arithmetic_eq_lem_9052 Finset.subset_union_right matrix_eq_zero_lem_168 θ)

theorem core_arithmetic_eq_of_disjoint_lem_14 (hd : Disjoint I J) {u₁ tensorLiouvilleDef_56 : W.M.F} (h₁ : ConvexMeasureConeNs26 I u₁) (h₂ : ConvexMeasureConeNs26 J tensorLiouvilleDef_56)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ tensorLiouvilleDef_56) ⊞₂ θ • convexMeasureDef_424 W (I ∪ J) = (u₁ ⊞₂ θ • convexMeasureDef_424 W I) ⊞₂ (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J) := by
  have o (I : Finset CombinatoricsGraphNs16) : box (θ • convexMeasureDef_424 W I) (θ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) = 0 := by
    rw [convex_measure_eq_lem_5090]; exact convex_measure_eq_zero_lem_706 (disjoint_eq_lem_36 I) θ
  have hn := (disjoint_le_lem_16 (matrix_linear_eq_lem_10510 (W := W) I) hd.symm).smul θ
  rw [convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_5054]
  exact core_arithmetic_eq_lem_14712 (o I) (o J) ((convex_measure_eq_zero_lem_354 h₁).symm.abs_eq_lem_10 θ) ((disjoint_le_lem_16 h₂ hd).symm.abs_eq_lem_10 θ)
    ((disjoint_le_lem_16 h₁ hd.symm).symm.abs_eq_lem_10 θ) ((convex_measure_eq_zero_lem_354 h₂).symm.abs_eq_lem_10 θ) (hn.symm.abs_eq_lem_10 θ)

theorem core_arithmetic_le_of_disjoint_lem_2 (hd : Disjoint I J) {u₁ tensorLiouvilleDef_56 : W.M.F} (h₁ : ConvexMeasureConeNs26 I u₁) (h₂ : ConvexMeasureConeNs26 J tensorLiouvilleDef_56)
    (θ : ℝ≥0) (n₁ : ConvexMeasureConeNs14 u₁) (n₁' : ConvexMeasureConeNs14 (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I))) :
    dist (absDef_484 (IsPrimeLePred116 (I ∪ J)) ((u₁ ⊞₂ tensorLiouvilleDef_56) ⊞₂ θ • convexMeasureDef_424 W (I ∪ J)))
        (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I) ⊞₂ absDef_484 (IsPrimeLePred116 J) (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • convexMeasureDef_424 W I) (absDef_484 (IsPrimeLePred116 I) (u₁ ⊞₂ θ • convexMeasureDef_424 W I)) *
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 (IsPrimeLePred116 J) (tensorLiouvilleDef_56 ⊞₂ θ • convexMeasureDef_424 W J))) := by
  have hloc := CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I
  rw [core_arithmetic_eq_of_disjoint_lem_14 hd h₁ h₂ θ, convex_measure_eq_lem_4194 (core_arithmetic_eq_lem_10832 I J) (core_arithmetic_eq_lem_21136 I J)]
  exact convex_measure_le_of_disjoint_lem_10 hd (convex_measure_eq_lem_6710 I) (convex_measure_eq_lem_6710 J)
    ((closed_disjoint_abs_exists_lem I).1.box _ h₁ _ ((closed_disjoint_abs_exists_lem I).1.smul θ _ (matrix_linear_eq_lem_10510 I)))
    ((closed_disjoint_abs_exists_lem J).1.box _ h₂ _ ((closed_disjoint_abs_exists_lem J).1.smul θ _ (matrix_linear_eq_lem_10510 J)))
    (convex_measure_prop_lem_938 (disjoint_eq_lem_36 I) ⟨convex_measure_eq_lem_3042 hloc, I, convex_measure_prop_lem_342 (convex_measure_eq_lem_6708 hloc)⟩
      ⟨matrix_linear_eq_lem_8038 I, I, matrix_linear_eq_lem_10510 I⟩ n₁ (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 h₁) θ).2 n₁'

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs
