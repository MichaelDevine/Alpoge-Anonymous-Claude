module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2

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

private theorem integral_eq_lem_254 : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem integrable_integral_eq_lem_26 (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have core_arithmetic_le_lem_2850 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have core_arithmetic_le_lem_4728 : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((core_arithmetic_le_lem_4728.mul_prod core_arithmetic_le_lem_4728).const_mul _).add ((c.mul_prod core_arithmetic_le_lem_2850).const_mul _)
  rw [e, integral_add ((core_arithmetic_le_lem_2850.mul_prod c).const_mul _) j,
    integral_add ((core_arithmetic_le_lem_4728.mul_prod core_arithmetic_le_lem_4728).const_mul _) ((c.mul_prod core_arithmetic_le_lem_2850).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), integral_eq_lem_254,
    integral_id_gaussianReal]
  simp

theorem convex_measure_eq_lem_7074 (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b)
    (h0 : tensorLiouvilleDef_126 x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : FilteredRingGrading.complex_analytic_eq_lem_698 x y = γ₂.map T := FilteredRingGrading.convex_measure_eq_lem_4326 x y fun a b => by
    rw [h, IsAbsLePred114, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : norm_integral_eq_of_measurable_lem x ^ 2 = p ^ 2 := by
      rw [FilteredRingGrading.integral_eq_lem_364, ← FilteredRingGrading.convex_measure_eq_lem_5260 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using integrable_integral_eq_lem_26 p 0
    have e2 : norm_integral_eq_of_measurable_lem y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [FilteredRingGrading.integral_eq_lem_364, ← FilteredRingGrading.convex_measure_eq_lem_2862 x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact integrable_integral_eq_lem_26 q r
    have matrix_linear_eq_lem_9940 : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [FilteredRingGrading.integral_eq_lem_174, hl, integral_map (by fun_prop) (by fun_prop)]
      convert integrable_integral_eq_lem_26 (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [tensorLiouvilleDef_126, e1, e2, matrix_linear_eq_lem_9940] at this; linarith
  rw [← FilteredRingGrading.convex_measure_eq_lem_1912 x y a, ← FilteredRingGrading.measurable_eq_lem_130 x y b, ← FilteredRingGrading.tendsto_eq_lem_66, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem convex_measure_eq_lem_5766 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I') :
    (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I' ∧ (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I' := by
  obtain ⟨τ, hg, hinv, h_step_hyp_6472, -⟩ := h
  have key : ∀ n, n ∈ I ↔ convexMeasureDef_94 τ n ∈ I' := fun n => by
    rw [← h_step_hyp_6472, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (convexMeasureDef_94 τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have artin_galois_mem_lem_526 : ∀ {J : Finset CombinatoricsGraphNs16} {ω ω' : towerBound}, coreArithmeticDef_826 J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have sum_mem_lem_736 : ∀ {J : Finset CombinatoricsGraphNs16} {ω ω' : towerBound}, IsTensorLiouvilleLtPred J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change coreArithmeticDef_826 I (g.1.symm a) (g.1.symm b) ↔ coreArithmeticDef_826 I' a b
    rw [artin_galois_mem_lem_526, artin_galois_mem_lem_526, hg]
    simp only [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
    exact ⟨fun H m hm => hinv m ▸ H (convexMeasureDef_94 τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change IsTensorLiouvilleLtPred I (g.1.symm a) (g.1.symm b) ↔ IsTensorLiouvilleLtPred I' a b
    rw [sum_mem_lem_736, sum_mem_lem_736, hg]
    simp only [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
    exact ⟨fun H m hm =>
      hinv m ▸ H (convexMeasureDef_94 τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem convex_measure_eq_of_disjoint_lem_82 {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') (a b : ℝ) :
    matrixLinearDef_900 ((W.F x).step a ⊓ (W.F x').step b) = matrixLinearDef_900 ((W.F x).step a) * matrixLinearDef_900 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact convex_measure_eq_lem_7074 (L := W.M.Sub Unit) hn (W.convex_measure_eq_zero_of_disjoint_lem_6 h h' hd) a b

theorem disjoint_exists_lem_60 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) :
    ∃ (g : ℕ → convexMeasureDef_312) (J : ℕ → Finset CombinatoricsGraphNs16), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).ConvexMeasureNs1992 (J i) := by
  obtain ⟨σ, J, hc, -⟩ := disjoint_exists_lem_14 (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.lin_indep_submodule_disjoint_exists_lem, fun i =>
    h.move (convex_measure_eq_lem_5766 (hc.convex_measure_eq_lem_6174 i)).1 (convex_measure_eq_lem_5766 (hc.convex_measure_eq_lem_6174 i)).2⟩

theorem disjoint_prop_lem_6 {J : ℕ → Finset CombinatoricsGraphNs16} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem convex_measure_eq_lem_4078 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : ConvexMeasureConeNs14 (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, matrix_eq_zero_lem_168, hgx⟩ := disjoint_exists_lem_60 hI
  have matrix_linear_mem_of_ideal_lem_42 : ∀ i, g i • W.F x = W.F (ConvexMeasureNs406.move (g i : Equiv.Perm towerBound) x) :=
    fun i => W.convex_measure_eq_zero_lem_816 (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : ConvexMeasureNs406 CombinatoricsGraphNs16, y.ConvexMeasureNs1992 ((Finset.range n).biUnion J) ∧
      MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, by rw [W.integral_ne_zero_lem_4]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (ConvexMeasureNs406.move (g n : Equiv.Perm towerBound) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 n)
      · rw [W.add _ _ _ _ hy (hgx n) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 n), ← hy', ← matrix_linear_mem_of_ideal_lem_42]; rfl
  refine convex_measure_eq_lem_6928 g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', matrix_linear_mem_of_ideal_lem_42]
  exact W.convex_measure_eq_zero_of_disjoint_lem_6 hy (hgx N) (disjoint_prop_lem_6 matrix_eq_zero_lem_168 N)

theorem convex_measure_eq_zero_lem_242 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) {y : W.M.F}
    (hy : ConvexMeasureNs352 W I y) : tensorLiouvilleDef_126 (W.F x) y = 0 := by
  refine matrix_linear_eq_zero_lem_1260 (convex_measure_eq_lem_4078 ⟨I, h⟩) (disjoint_exists_lem_46 h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [convex_measure_eq_lem_2698 fun a => by rw [inf_comm, mul_comm]; exact convex_measure_eq_of_disjoint_lem_82 h hx' hd a b,
    (W.convex_measure_eq_zero_lem_364 ⟨I, h⟩).1, mul_zero]

def convexMeasureDef_386 (U : W.M.Sub Unit) : W.M.F := (FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 (-matrixLinearDef_900 U)

private theorem convex_measure_eq_lem_4256 (U V : W.M.Sub Unit) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) (convexMeasureDef_386 V) = matrixLinearDef_900 (U ⊓ V) - matrixLinearDef_900 U * matrixLinearDef_900 V := by
  rw [convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_1918, FilteredRingGrading.convex_measure_eq_lem_3758]
  change val (U ⊓ V) + -matrixLinearDef_900 V * val U = val (U ⊓ V) - val U * matrixLinearDef_900 V; ring

theorem convex_measure_eq_lem_490 (g : convexMeasureDef_312) (U : W.M.Sub Unit) : g • convexMeasureDef_386 U = convexMeasureDef_386 ((W.act.hom g).app Unit U) :=
  FilteredRingGrading.ext <| funext fun a => by
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926, convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_1502,
      W.prop_fld_1460 g Unit U]
    split_ifs <;> first | rfl | exact CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _ | exact CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _

theorem convex_measure_eq_lem_7558 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    integralDef_28 (convexMeasureDef_386 U) S = matrixLinearDef_900 (M := W.M) (S ⊓ U.pow ι) - matrixLinearDef_900 S * matrixLinearDef_900 U := by
  rw [convexMeasureDef_386, convex_measure_eq_lem_7446]; ring

theorem convex_measure_eq_zero_lem_676 (U : W.M.Sub Unit) (y : W.M.F) :
    tensorLiouvilleDef_126 (convexMeasureDef_386 U) y = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) y - matrixLinearDef_900 U * y.integrable_integral_eq_of_tendsto_lem := by
  rw [convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_lem_1172]; ring

theorem convex_measure_eq_zero_lem_926 {U V : W.M.Sub Unit} (h : matrixLinearDef_900 (U ⊓ V) = matrixLinearDef_900 U * matrixLinearDef_900 V) :
    tensorLiouvilleDef_126 (convexMeasureDef_386 U) (convexMeasureDef_386 V) = 0 := by
  rw [convex_measure_eq_zero_lem_676, convex_measure_eq_lem_4256, h, convexMeasureDef_386, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_lem_3758,
    show PlacedTensorLiouville.mass_2 (W.M.Sub Unit) = 1 from W.mass]
  change matrixLinearDef_900 U * matrixLinearDef_900 V - matrixLinearDef_900 U * matrixLinearDef_900 V - matrixLinearDef_900 U * (matrixLinearDef_900 V + -matrixLinearDef_900 V * 1) = 0
  ring

theorem convex_measure_eq_lem_1118 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureConeNs26 I y) (a : ℝ) :
    ConvexMeasureConeNs26 I (convexMeasureDef_386 (y.step a)) := by
  intro g I' hg hd
  rw [convex_measure_eq_lem_490, ← convex_measure_mem_lem_412, h g I' hg hd]

theorem convex_measure_eq_lem_3442 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (a : ℝ) {y z : W.M.F}
    (hy : ConvexMeasureNs352 W I y) (hz : ConvexMeasureNs352 W I z) :
    tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) (y ⊞₂ z) =
      tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) y + tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F x).step a)) z := by
  have hF : tensorLiouvilleDef_126 (W.F x) (y ⊞₂ z) = tensorLiouvilleDef_126 (W.F x) y + tensorLiouvilleDef_126 (W.F x) z := by
    rw [convex_measure_eq_zero_lem_242 h ((closed_abs_eq_lem_14 I).1.box y hy z hz), convex_measure_eq_zero_lem_242 h hy, convex_measure_eq_zero_lem_242 h hz, add_zero]
  rw [convex_measure_eq_zero_lem_676, convex_measure_eq_zero_lem_676, convex_measure_eq_zero_lem_676, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_6194 hF a]; ring

variable [W.IsDense]

theorem convex_measure_eq_lem_5510 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (a : ℝ) :
    ConvexMeasureConeNs14 (convexMeasureDef_386 ((W.F x).step a)) := by
  obtain ⟨g, J, matrix_eq_zero_lem_168, hgx⟩ := disjoint_exists_lem_60 h
  have hz : ∀ i, g i • convexMeasureDef_386 ((W.F x).step a) = convexMeasureDef_386 ((W.F (ConvexMeasureNs406.move (g i) x)).step a) :=
    fun i => by rw [convex_measure_eq_lem_490, W.core_arithmetic_eq_lem_21950 (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → ConvexMeasureNs352 W (J N) (g i • convexMeasureDef_386 ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (convex_measure_eq_lem_1118 (convex_measure_exists_lem_350 (hgx _)) a) (matrix_eq_zero_lem_168 hi.symm)
  refine convex_measure_eq_lem_6928 g fun N => ?_
  rw [convex_measure_eq_lem_500, hz N]
  suffices ∀ n ≤ N, tensorLiouvilleDef_126 (convexMeasureDef_386 ((W.F (ConvexMeasureNs406.move (g N) x)).step a))
      (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => g i • convexMeasureDef_386 ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact convex_measure_eq_zero_lem_128 _
  | succ n ih =>
    rw [MatrixLinearNs370.abs_eq_zero_lem_246, convex_measure_eq_lem_3442 (hgx N) a
      (ConvexMeasureConeNs22.abs_eq_zero_lem_246 (closed_abs_eq_lem_14 _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      convex_measure_eq_zero_lem_926 (convex_measure_eq_of_disjoint_lem_82 (hgx N) (hgx n) (matrix_eq_zero_lem_168 (by omega)) a a), add_zero]

theorem convex_measure_prop_lem_1552 {I : Finset CombinatoricsGraphNs16} {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I)
    {S : W.M.Sub ι} (hS : ConvexMeasureNs1804 W I S) : matrixLinearDef_900 (M := W.M) (S ⊓ U.pow ι) = matrixLinearDef_900 S * matrixLinearDef_900 U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := CoreArithmeticNs170.Sub.pow ι ((W.F x).step a)
  set l := matrixLinearDef_900 ((W.F x).step a)
  have word : ∀ B, CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι B → matrixLinearDef_900 (B ⊓ X) = matrixLinearDef_900 B * l := fun B hB =>
    sub_eq_zero.1 <| (convex_measure_eq_lem_7558 _ B).symm.trans <| convex_measure_eq_zero_lem_938 (convex_measure_eq_lem_5510 hx a)
      (convex_measure_eq_lem_1118 (convex_measure_exists_lem_350 hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [convex_measure_eq_lem_4256, convex_measure_eq_of_disjoint_lem_82 hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |matrixLinearDef_900 (S ⊓ X) - matrixLinearDef_900 (B ⊓ X)| ≤ _ :=
    (ConvexMeasureNs2062.abs_le_lem_772 _ _).trans (ConvexMeasureNs2062.mono_le_lem_122 S B X)
  have h2 : |matrixLinearDef_900 S - matrixLinearDef_900 B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (ConvexMeasureNs2062.abs_le_lem_772 S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (matrixLinearDef_900 (S ⊓ X) - matrixLinearDef_900 (B ⊓ X)) ((matrixLinearDef_900 S - matrixLinearDef_900 B) * l), abs_mul (matrixLinearDef_900 S - matrixLinearDef_900 B) l,
    congrArg abs (show matrixLinearDef_900 (S ⊓ X) - matrixLinearDef_900 S * l = matrixLinearDef_900 (S ⊓ X) - matrixLinearDef_900 (B ⊓ X) - (matrixLinearDef_900 S - matrixLinearDef_900 B) * l by
      rw [word B hB]; ring)]

theorem convex_measure_eq_zero_lem_664 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureNs352 W I y) : tensorLiouvilleDef_126 x y = 0 := by
  refine matrix_linear_eq_zero_lem_1260 hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [convex_measure_eq_lem_2698 (fun a => ?_), convex_measure_eq_zero_lem_982 hN, mul_zero]
  simpa [CoreArithmeticNs170.Sub.matrix_mem_lem_262, inf_comm, mul_comm] using convex_measure_prop_lem_1552 hU (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred hx hd.symm a)

end PlacedTensorLiouville.MatrixLinearNs370
