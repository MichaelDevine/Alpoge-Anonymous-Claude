module

public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogCardLe
public import Proofs.CombinatoricsGraph.TensorLiouvilleNs164CombinatoricsGraph362Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' J : Finset matrixDef_658} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset matrixDef_658) (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 I j (b k).c).up (-(b k).h)) (fun i => (tensorLiouvilleDef_174 I j (a i).c).up (a i).h)
    m).ex F 1

theorem tensor_liouville_le_lem_80 : (polynomial_rings_prop_lem_16 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem tensor_liouville_le_lem_250 {A B : Type} (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.up]; congr 1; ring

private theorem tendsto_le_lem_10 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem matrix_tendsto_eq_lem_10 (I' : Finset matrixDef_658) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)}
    {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 v)) :
    Tendsto (fun j => (poly_exists_lem_16 1
      (fun k : κ × Unit => ((tensorLiouvilleDef_174 I j (b k.1).c).mul (tensorLiouvilleDef_174 I' j .mvpoly_poly_eq_lem_20)).up (-(b k.1).h))
      (fun i : ι × Unit => ((tensorLiouvilleDef_174 I j (a i.1).c).mul (tensorLiouvilleDef_174 I' j .mvpoly_poly_eq_lem_20)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) polynomial_rings_prop_lem_16 (𝓝 v) := by
  have combinatoricsGraphDef_88 : ∀ {A : Type} (e : TensorLiouvilleTellNs A), 0 ≤ e.sum_mem_of_ideal_lem_10 := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10 := fun j => sum_nonneg fun _ _ => combinatoricsGraphDef_88 _
  have s1 : ∀ j, 0 ≤ ∑ i, (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10 := fun j => sum_nonneg fun _ _ => combinatoricsGraphDef_88 _
  have hR := ((tendsto_finsetSum univ fun k _ => tendsto_eq_lem_620 I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendsto_eq_lem_620 I (a i).c)).mono_left tensor_liouville_le_lem_80
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10 +
      ∑ i, (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) polynomial_rings_prop_lem_16 (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [tensor_liouville_le_lem_250]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h mvpoly_poly_ideal_exists_lem_42 ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono tensor_liouville_le_lem_80] with j hj
    have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (le_of_max_le_left hj)
    have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := core_arithmetic_prop_of_matrix_lem_118 F one_pos (fun k => (tensorLiouvilleDef_174 I j (b k).c).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 I j (a i).c).up (a i).h) m (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I' j))
      (fun _ => TensorLiouvilleTellNs.polynomialRingsDef_20 _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10) (fun k _ => combinatoricsGraphDef_88 _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10) (fun i _ => combinatoricsGraphDef_88 _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (norm_eq_zero_lem_22 _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (norm_eq_zero_lem_22 _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [tensor_liouville_eq_lem_484, tensor_liouville_eq_lem_458 F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun k => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.2)
        (fun i => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.2) _) one_pos)
    | exact (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun k => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.1)
        (fun i => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.1) _) one_pos).trans h2

private theorem tensor_liouville_eq_of_matrix_tendsto_lem (hd : Disjoint I I') {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)} {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) polynomial_rings_prop_lem_16 (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => combinatorics_graph_eventually_of_matrix_disjoint_lem F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .mvpoly_poly_eq_lem_20), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .mvpoly_poly_eq_lem_20), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, combinatorics_graph_lt_lem_304 I'⟩) (fun i => ⟨ha i.1, combinatorics_graph_lt_lem_304 I'⟩) hη
  simp only [(convex_measure_eq_lem_310 _).1] at hc
  have hq := matrix_tendsto_eq_lem_10 I' h
  refine le_antisymm (tendsto_le_lem_10 fun η hη => ?_) (tendsto_le_lem_10 fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono tensor_liouville_le_lem_80).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono tensor_liouville_le_lem_80).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def tensorLiouvilleDef_58 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : ConvexMeasureNs406 matrixDef_658 := if CombinatoricsGraphNs406 I x then x else .mvpoly_poly_eq_lem_20

theorem tensor_liouville_eq_lem_92 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : CombinatoricsGraphNs406 I (tensorLiouvilleDef_58 I x) := by
  unfold tensorLiouvilleDef_58; split_ifs with h
  exacts [h, combinatorics_graph_lt_lem_304 I]

theorem tensor_liouville_eq_lem_440 {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) : tensorLiouvilleDef_58 I x = x := by
  simp [tensorLiouvilleDef_58, h]

structure TensorLiouvilleNs60 (F : Flat) (I : Finset matrixDef_658) (r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (tensorLiouvilleDef_58 I) ∘ b) (Tag.map (tensorLiouvilleDef_58 I) ∘ a) m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m))

theorem tensor_liouville_exists_lem_62 (F : Flat) (I : Finset matrixDef_658) : ∃ r, TensorLiouvilleNs60 F I r ∧ r.HasHasseSchmidtDerivationKernel := by
  obtain ⟨r, hr, hs⟩ := tensor_liouville_prop_lem_150 F (polynomial_rings_prop_lem_16 : Ultrafilter ℕ) one_pos (fun c j => tensorLiouvilleDef_174 I j (tensorLiouvilleDef_58 I c))
    (fun c j => tensorLiouvilleDef_174 I j (tensorLiouvilleDef_58 I c)) (fun c => (tendsto_eq_lem_620 I _).mono_left tensor_liouville_le_lem_80)
    (fun c => (tendsto_eq_lem_620 I _).mono_left tensor_liouville_le_lem_80)
    fun c r => (core_arithmetic_eventually_lem_12 F (tensor_liouville_eq_lem_92 I c) (tensor_liouville_eq_lem_92 I r) one_pos).imp fun B hB => tensor_liouville_le_lem_80 hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem matrix_tendsto_eq_lem_2 {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)} (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) :
    Tag.map (tensorLiouvilleDef_58 I) ∘ a = a :=
  funext fun i => Tag.ext (tensor_liouville_eq_lem_440 (ha i)) rfl

theorem TensorLiouvilleNs60.tendsto_prop_of_matrix_lem {r} (h : TensorLiouvilleNs60 F I r) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)} {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)}
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m)) := by
  simpa only [matrix_tendsto_eq_lem_2 hb, matrix_tendsto_eq_lem_2 ha] using h.lim b a m

theorem TensorLiouvilleNs60.tendsto_prop_of_matrix_lem_4 {r} (h : TensorLiouvilleNs60 F J r) (matrix_eq_zero_lem_168 : I ⊆ J) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)}
    {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)} (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := tensor_liouville_exists_lem_62 F I
  have hu := h.tendsto_prop_of_matrix_lem (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => CombinatoricsGraphNs406.mono (hb k.1) matrix_eq_zero_lem_168) (fun i => CombinatoricsGraphNs406.mono (ha i.1) matrix_eq_zero_lem_168)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset matrix_eq_zero_lem_168] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact CoreArithmeticNs760.tensor_liouville_eq_of_matrix_lem r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, tensor_liouville_eq_of_matrix_tendsto_lem disjoint_sdiff hb ha (h'.tendsto_prop_of_matrix_lem hb ha m) hu]
  exact h'.tendsto_prop_of_matrix_lem hb ha m

private theorem tensor_liouville_exists_lem_74 (x : ConvexMeasureNs406 matrixDef_658) :
    ∃ I x', CombinatoricsGraphNs406 I x' ∧ ∀ J, I ⊆ J → tensorLiouvilleDef_58 J x = x' := by
  by_cases h : ∃ I, CombinatoricsGraphNs406 I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J matrix_eq_zero_lem_168 => tensor_liouville_eq_lem_440 (CombinatoricsGraphNs406.mono hI matrix_eq_zero_lem_168)⟩
  · exact ⟨∅, .mvpoly_poly_eq_lem_20, combinatorics_graph_lt_lem_304 ∅, fun J _ => by simp [tensorLiouvilleDef_58, show ¬CombinatoricsGraphNs406 J x from fun matrix_eq_zero_lem_168 => h ⟨J, matrix_eq_zero_lem_168⟩]⟩

private theorem tensor_liouville_eventually_of_matrix_lem {r : Finset matrixDef_658 → PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}
    (h : ∀ J, TensorLiouvilleNs60 F J (r J)) (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_eq_hyp_2410 coreArithmeticDef_2134 hb artin_galois_le_lem_2990 using fun k => tensor_liouville_exists_lem_74 (b k).c
  choose Ia xa ha matrix_linear_eq_lem_13958 using fun i => tensor_liouville_exists_lem_74 (a i).c
  let I₀ := univ.biUnion h_eq_hyp_2410 ∪ univ.biUnion Ia
  have artin_galois_le_lem_2234 : ∀ k, h_eq_hyp_2410 k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem h_eq_hyp_2410 (mem_univ k)).trans subset_union_left
  have polynomialRingsDef_692 : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (ConvexMeasureNs406 matrixDef_658) := fun k => ⟨coreArithmeticDef_2134 k, (b k).h⟩
  let a' : ι → Tag (ConvexMeasureNs406 matrixDef_658) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, CombinatoricsGraphNs406 I₀ (b' k).c := fun k => CombinatoricsGraphNs406.mono (hb k) (artin_galois_le_lem_2234 k)
  have ha' : ∀ i, CombinatoricsGraphNs406 I₀ (a' i).c := fun i => CombinatoricsGraphNs406.mono (ha i) (polynomialRingsDef_692 i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J matrix_eq_zero_lem_168 => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (tensorLiouvilleDef_58 J) ∘ b = b' from funext fun k => Tag.ext (artin_galois_le_lem_2990 k J ((artin_galois_le_lem_2234 k).trans matrix_eq_zero_lem_168)) rfl,
    show Tag.map (tensorLiouvilleDef_58 J) ∘ a = a' from
      funext fun i => Tag.ext (matrix_linear_eq_lem_13958 i J ((polynomialRingsDef_692 i).trans matrix_eq_zero_lem_168)) rfl] at l1
  have sqrtNormIntegralDef := (h J).tendsto_prop_of_matrix_lem (fun k => CombinatoricsGraphNs406.mono (hb' k) matrix_eq_zero_lem_168)
    (fun i => CombinatoricsGraphNs406.mono (ha' i) matrix_eq_zero_lem_168) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 sqrtNormIntegralDef).trans
    (tendsto_nhds_unique ((h J).tendsto_prop_of_matrix_lem_4 matrix_eq_zero_lem_168 hb' ha' m) ((h I₀).tendsto_prop_of_matrix_lem hb' ha' m)))

theorem tensor_liouville_exists_lem_78 (F : Flat) : ∃ r, CombinatoricsGraphNs448 F r ∧ r.HasHasseSchmidtDerivationKernel := by
  choose r hr hs using tensor_liouville_exists_lem_62 F
  let U := Ultrafilter.of (atTop : Filter (Finset matrixDef_658))
  have hU : (U : Filter (Finset matrixDef_658)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := CoreArithmeticNs760.tendsto_eventually_lem_12 U r fun b a => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_matrix_lem hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (core_arithmetic_eq_lem_15176.filter_mono hU).mono fun J matrix_eq_zero_lem_168 => by simp [CoreArithmeticNs760.mvpoly_poly_eq_lem, matrix_eq_zero_lem_168]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658))
      (a : ι → Tag (ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_matrix_lem hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((core_arithmetic_eq_lem_15176.filter_mono hU).mono fun J matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168.symm))
    exact (core_arithmetic_eq_lem_15176.filter_mono hU).mono fun J matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, matrix_eq_zero_lem_168, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendsto_prop_of_matrix_lem_4 matrix_eq_zero_lem_168 hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem tensor_liouville_eq_lem_500 {F F' : Flat} (hm : CombinatoricsGraphNs60 F F') {r} (h : CombinatoricsGraphNs448 F r) :
    CombinatoricsGraphNs448 F' r.matrix_lt_lem := by
  intro I ι κ _ _ b a m hb ha
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  refine (h I (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [tensor_liouville_eq_of_matrix_lem_12 hm]
  have matrixLinearDef_580 : ∀ (e : TensorLiouvilleTellNs (CMFieldProperties I j)) c, (e.up c).matrix_lt_lem = e.matrix_lt_lem.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.mvpoly_poly_eq_lem_14, neg_neg, matrixLinearDef_580]
  exact le_antisymm
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun i => tensor_liouville_eq_lem_604.2.up le_rfl) (fun k => tensor_liouville_eq_lem_604.2.up le_rfl) _)
      one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun i => tensor_liouville_eq_lem_604.1.up le_rfl) (fun k => tensor_liouville_eq_lem_604.1.up le_rfl) _)
      one_pos)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
