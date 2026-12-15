module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem convex_measure_eq_lem_1250 (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b) :
    FilteredRingGrading.complex_analytic_eq_lem_698 x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem convex_measure_eq_lem_4604 (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b) : tensorLiouvilleDef_126 x y = p * q := by
  have sqrtNormIntegralDef : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := sqrtNormIntegralDef.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [FilteredRingGrading.integral_eq_lem_164, convex_measure_eq_lem_1250 h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((sqrtNormIntegralDef.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem convex_measure_eq_lem_7074 (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b) (h0 : tensorLiouvilleDef_126 x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← FilteredRingGrading.convex_measure_eq_lem_1912 x y, convex_measure_eq_lem_1250 h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← FilteredRingGrading.measurable_eq_lem_130 x y, convex_measure_eq_lem_1250 h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, IsAbsLePred114]
  rcases mul_eq_zero.1 ((convex_measure_eq_lem_4604 h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem convex_measure_eq_of_disjoint_lem_82 {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') (a b : ℝ) :
    matrixLinearDef_900 ((W.F x).step a ⊓ (W.F x').step b) = matrixLinearDef_900 ((W.F x).step a) * matrixLinearDef_900 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact convex_measure_eq_lem_7074 hn (W.convex_measure_eq_zero_of_disjoint_lem_6 h h' hd) a b

theorem disjoint_exists_lem_60 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) :
    ∃ (g : ℕ → convexMeasureDef_312) (J : ℕ → Finset CombinatoricsGraphNs16), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).ConvexMeasureNs1992 (J i) := by
  choose g _ _ hg using fun c => convex_measure_eq_lem_6410 c I
  refine ⟨g, fun c => I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.IsSumEqPred c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1.symm

theorem disjoint_prop_lem_6 {J : ℕ → Finset CombinatoricsGraphNs16} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem convex_measure_eq_lem_4078 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureConeNs14 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, matrix_eq_zero_lem_168, on⟩ := disjoint_exists_lem_60 hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.convex_measure_eq_zero_lem_816 (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : ConvexMeasureNs406 CombinatoricsGraphNs16, y.ConvexMeasureNs1992 ((Finset.range N).biUnion J) ∧
      abs_eq_zero_lem_246 (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, W.integral_ne_zero_lem_4.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 N)
      · rw [abs_eq_zero_lem_246, mvpolyPolyMvpolyDef_202, e, W.add _ _ _ _ hy (on N) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 N)]
  refine convex_measure_eq_lem_6928 g fun N => ?_
  obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ := sum N
  rw [mvpolyPolyMvpolyDef_202, e, W.convex_measure_eq_zero_of_disjoint_lem_6 hy (on N) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 N)]

theorem convex_measure_eq_zero_lem_242 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) {y : W.M.F} (hy : ConvexMeasureNs352 W I y) :
    tensorLiouvilleDef_126 (W.F x) y = 0 := by
  refine matrix_linear_eq_zero_lem_1260 (convex_measure_eq_lem_4078 ⟨I, h⟩) (disjoint_exists_lem_46 h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [convex_measure_eq_lem_2698 (convex_measure_eq_of_disjoint_lem_82 h' h hd.symm b), (W.convex_measure_eq_zero_lem_364 ⟨I, h⟩).1, mul_zero]

def convexMeasureDef_386 (U : W.M.Sub Unit) : W.M.F := (FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 (-matrixLinearDef_900 U)

theorem convex_measure_eq_lem_490 (g : convexMeasureDef_312) (U : W.M.Sub Unit) : g • convexMeasureDef_386 U = convexMeasureDef_386 ((W.act.hom g).app Unit U) := by
  rw [convexMeasureDef_386, convexMeasureDef_386, W.prop_fld_1460, W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_1200]
  exact congrArg (FilteredRingGrading.convex_measure_eq_lem_126 · _)
    (FilteredRingGrading.convex_measure_eq_lem_568 _ (W.prop_fld_1460 g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem convex_measure_eq_lem_7558 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    integralDef_28 (convexMeasureDef_386 U) S = matrixLinearDef_900 (M := W.M) (S ⊓ U.pow ι) - matrixLinearDef_900 S * matrixLinearDef_900 U := by
  rw [convexMeasureDef_386, convex_measure_eq_lem_7446]; ring

theorem convex_measure_eq_zero_lem_676 (U : W.M.Sub Unit) (y : W.M.F) : tensorLiouvilleDef_126 (convexMeasureDef_386 U) y = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) y - matrixLinearDef_900 U * y.integrable_integral_eq_of_tendsto_lem := by
  rw [convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_lem_1172]; ring

theorem convex_measure_eq_zero_lem_926 {U V : W.M.Sub Unit} (h : matrixLinearDef_900 (U ⊓ V) = matrixLinearDef_900 U * matrixLinearDef_900 V) : tensorLiouvilleDef_126 (convexMeasureDef_386 U) (convexMeasureDef_386 V) = 0 := by
  have m : mass_2 (W.M.Sub Unit) = 1 := W.mass
  rw [convex_measure_eq_zero_lem_676, convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_1918, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_lem_3758, FilteredRingGrading.convex_measure_eq_lem_3758, m]
  simp only [convex_measure_eq_lem_1920, h]
  ring

theorem convex_measure_eq_lem_1118 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureConeNs26 I y) (a : ℝ) : ConvexMeasureConeNs26 I (convexMeasureDef_386 (y.step a)) :=
  fun g J hg hd => by rw [convex_measure_eq_lem_490, ← W.convex_measure_eq_lem_2926, ← W.convex_measure_eq_lem_14, h g J hg hd]

theorem convex_measure_eq_lem_3442 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (a : ℝ) {y z : W.M.F}
    (hy : ConvexMeasureNs352 W I y) (hz : ConvexMeasureNs352 W I z) :
    tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) (y ⊞₂ z) = tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) y + tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) z := by
  have add : tensorLiouvilleDef_126 (W.F x) (y ⊞₂ z) = tensorLiouvilleDef_126 (W.F x) y + tensorLiouvilleDef_126 (W.F x) z := by
    rw [convex_measure_eq_zero_lem_242 h hy, convex_measure_eq_zero_lem_242 h hz, convex_measure_eq_zero_lem_242 h ((closed_abs_eq_lem_14 I).1.box y hy z hz), add_zero]
  simp only [convex_measure_eq_zero_lem_676, FilteredRingGrading.convex_measure_eq_lem_6194 add, FilteredRingGrading.convex_measure_eq_lem_1062]
  ring

variable [W.IsDense]

theorem convex_measure_eq_lem_5510 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (a : ℝ) : ConvexMeasureConeNs14 (convexMeasureDef_386 ((W.F x).step a)) := by
  obtain ⟨g, J, matrix_eq_zero_lem_168, on⟩ := disjoint_exists_lem_60 h
  have e : ∀ i, g i • convexMeasureDef_386 ((W.F x).step a) = convexMeasureDef_386 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [convex_measure_eq_lem_490, W.core_arithmetic_eq_lem_21950 _ _ _ ⟨I, h⟩]
  refine convex_measure_eq_lem_6928 g fun N => ?_
  simp only [e]
  have off : ∀ i < N, ConvexMeasureNs352 W (J N) (convexMeasureDef_386 ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (convex_measure_eq_lem_1118 (disjoint_exists_lem_46 (on i)) a).IsTensorLiouvilleLtPred (matrix_eq_zero_lem_168 hi.ne')
  have part : ∀ n ≤ N, tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F (x.move (g N).1)).step a))
      (abs_eq_zero_lem_246 (fun i => convexMeasureDef_386 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact convex_measure_eq_zero_lem_128 _
    | succ n ih =>
      rw [abs_eq_zero_lem_246, convex_measure_eq_lem_3442 (on N) a ((closed_abs_eq_lem_14 _).1.abs_eq_zero_lem_246 fun i hi => off i (by omega)) (off n hn),
        ih (by omega), convex_measure_eq_zero_lem_926 (convex_measure_eq_of_disjoint_lem_82 (on N) (on n) (matrix_eq_zero_lem_168 (by omega)) a a), add_zero]
  rw [convex_measure_eq_lem_500, part N le_rfl]

theorem convex_measure_prop_lem_1552 {I : Finset CombinatoricsGraphNs16} {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I)
    {S : W.M.Sub ι} (hS : ConvexMeasureNs1804 W I S) : matrixLinearDef_900 (M := W.M) (S ⊓ U.pow ι) = matrixLinearDef_900 S * matrixLinearDef_900 U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι T → matrixLinearDef_900 (M := W.M) (T ⊓ U.pow ι) = matrixLinearDef_900 T * matrixLinearDef_900 U := by
    intro T hT
    rw [← sub_eq_zero, ← convex_measure_eq_lem_7558]
    refine convex_measure_eq_zero_lem_938 (convex_measure_eq_lem_5510 h a) (convex_measure_eq_lem_1118 (disjoint_exists_lem_46 h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← convex_measure_eq_zero_lem_620, convex_measure_eq_lem_7558, CoreArithmeticNs170.Sub.matrix_mem_lem_262, convex_measure_eq_of_disjoint_lem_82 h' h hd.symm, sub_self]
  have le : matrixLinearDef_900 U ≤ 1 := (core_arithmetic_le_lem_1328 le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, sum_ne_zero_of_abs_lem⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := ConvexMeasureNs2062.abs_le_lem_942 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := ConvexMeasureNs2062.abs_le_lem_2328 S T
  simp only [convex_measure_eq_lem_1920, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |matrixLinearDef_900 T * matrixLinearDef_900 U - matrixLinearDef_900 S * matrixLinearDef_900 U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (matrix_le_lem_220 U)]
    nlinarith [abs_nonneg (matrixLinearDef_900 S - matrixLinearDef_900 T)]
  linarith [abs_sub_le (matrixLinearDef_900 (M := W.M) (S ⊓ U.pow ι)) (matrixLinearDef_900 T * matrixLinearDef_900 U) (matrixLinearDef_900 S * matrixLinearDef_900 U)]

theorem convex_measure_eq_zero_lem_664 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureNs352 W I y) :
    tensorLiouvilleDef_126 x y = 0 := by
  refine matrix_linear_eq_zero_lem_1260 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [convex_measure_eq_lem_2698 fun a => ?_, convex_measure_eq_zero_lem_982 hN, mul_zero]
  have := convex_measure_prop_lem_1552 hU (hx.IsTensorLiouvilleLtPred hd.symm a)
  rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262, inf_comm, mul_comm] at this

end PlacedTensorLiouville.MatrixLinearNs370
