module

public import Proofs.CoreArithmetic.TensorLiouvilleNs164LogLe1544
public import Proofs.CombinatoricsGraph.TensorLiouvilleNs164CombinatoricsGraph362

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' J : Finset matrixDef_658} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset matrixDef_658) (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 I j (b k).c).up (-(b k).h)) (fun i => (tensorLiouvilleDef_174 I j (a i).c).up (a i).h) m).ex F 1

theorem tensor_liouville_le_lem_80 : (polynomial_rings_prop_lem_16 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem tensor_liouville_le_lem_250 {A B : Type} (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [TensorLiouvilleTellNs.mul, TensorLiouvilleTellNs.up]
  congr 1
  ring

private theorem tendsto_le_lem_10 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem matrix_tendsto_eq_lem_10 (I' : Finset matrixDef_658) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)} {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 v)) :
    Tendsto (fun j => (poly_exists_lem_16 1 (fun k : κ × Unit => ((tensorLiouvilleDef_174 I j (b k.1).c).mul (tensorLiouvilleDef_174 I' j .mvpoly_poly_eq_lem_20)).up (-(b k.1).h))
      (fun i : ι × Unit => ((tensorLiouvilleDef_174 I j (a i.1).c).mul (tensorLiouvilleDef_174 I' j .mvpoly_poly_eq_lem_20)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) polynomial_rings_prop_lem_16 (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10 + ∑ i, (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_eq_lem_620 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_eq_lem_620 I (a i).c)
  have mvpoly_poly_ideal_exists_lem_42 := h.mul ((((hR.mono_left tensor_liouville_le_lem_80).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at mvpoly_poly_ideal_exists_lem_42
  have key : ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono tensor_liouville_le_lem_80
  have both : ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), _ := key.mono fun j hj => by
    have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (max_le_iff.1 hj).1
    have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10 := sum_nonneg fun _ _ => TensorLiouvilleTellNs.norm_le_lem_1004 _
    have ha : 0 ≤ ∑ i, (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10 := sum_nonneg fun _ _ => TensorLiouvilleTellNs.norm_le_lem_1004 _
    have hp : (TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I' j)).sum_mem_of_ideal_lem_10 ≤ R j := (norm_eq_zero_lem_22 _).trans_le (add_nonneg hb ha)
    have H := core_arithmetic_prop_of_matrix_lem_118 F (s := 1) (R := R j) one_pos (fun k => (tensorLiouvilleDef_174 I j (b k).c).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 I j (a i).c).up (a i).h) m (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I' j))
      (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (tensorLiouvilleDef_174 I j (b k).c).sum_mem_of_ideal_lem_10) (fun _ _ => TensorLiouvilleTellNs.norm_le_lem_1004 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (tensorLiouvilleDef_174 I j (a i).c).sum_mem_of_ideal_lem_10) (fun _ _ => TensorLiouvilleTellNs.norm_le_lem_1004 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [tensor_liouville_eq_lem_484, tensor_liouville_eq_lem_458 F zero_le_one, mul_one] at H
    exact H
  simp only [tensor_liouville_le_lem_250]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h mvpoly_poly_ideal_exists_lem_42 (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.2)
      (fun _ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.2) _) one_pos
  · exact CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.1)
      (fun _ => (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul abs_eq_lem_546.1) _) one_pos

private theorem tensor_liouville_eq_of_matrix_tendsto_lem (hd : Disjoint I I') {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)} {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) polynomial_rings_prop_lem_16 (𝓝 v')) : v' = v := by
  have hQ := matrix_tendsto_eq_lem_10 I' h
  have cover := fun η (hη : 1 < η) => (combinatorics_graph_eventually_of_matrix_disjoint_lem F hd (fun k : κ × Unit => ⟨((b k.1).c, .mvpoly_poly_eq_lem_20), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .mvpoly_poly_eq_lem_20), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, combinatorics_graph_lt_lem_304 I'⟩) (fun i => ⟨ha i.1, combinatorics_graph_lt_lem_304 I'⟩) hη).filter_mono tensor_liouville_le_lem_80
  simp only [(convex_measure_eq_lem_310 _).1] at cover
  exact le_antisymm
    (tendsto_le_lem_10 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (tendsto_le_lem_10 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def tensorLiouvilleDef_58 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : ConvexMeasureNs406 matrixDef_658 := if CombinatoricsGraphNs406 I x then x else .mvpoly_poly_eq_lem_20

theorem tensor_liouville_eq_lem_92 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : CombinatoricsGraphNs406 I (tensorLiouvilleDef_58 I x) := by
  unfold tensorLiouvilleDef_58
  split_ifs with h
  exacts [h, combinatorics_graph_lt_lem_304 I]

theorem tensor_liouville_eq_lem_440 {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) : tensorLiouvilleDef_58 I x = x := by classical exact ite_eq_left h

structure TensorLiouvilleNs60 (F : Flat) (I : Finset matrixDef_658) (r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (tensorLiouvilleDef_58 I) ∘ b) (Tag.map (tensorLiouvilleDef_58 I) ∘ a) m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m))

theorem tensor_liouville_exists_lem_62 (F : Flat) (I : Finset matrixDef_658) : ∃ r, TensorLiouvilleNs60 F I r ∧ r.HasHasseSchmidtDerivationKernel := by
  have hs : CombinatoricsGraphNs74 (polynomial_rings_prop_lem_16 : Filter ℕ) fun c j => tensorLiouvilleDef_174 I j (tensorLiouvilleDef_58 I c) := fun c =>
    (tendsto_eq_lem_620 I _).mono_left tensor_liouville_le_lem_80
  obtain ⟨r, hr, hr'⟩ := tensor_liouville_prop_lem_150 F polynomial_rings_prop_lem_16 one_pos _ _ hs hs fun c k =>
    (core_arithmetic_eventually_lem_12 F (tensor_liouville_eq_lem_92 I c) (tensor_liouville_eq_lem_92 I k) one_pos).imp fun _ h => h.filter_mono tensor_liouville_le_lem_80
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem matrix_tendsto_eq_lem_2 {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)} (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) : Tag.map (tensorLiouvilleDef_58 I) ∘ a = a :=
  funext fun i => Tag.ext (tensor_liouville_eq_lem_440 (ha i)) rfl

theorem TensorLiouvilleNs60.tendsto_prop_of_matrix_lem {r} (h : TensorLiouvilleNs60 F I r) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)} {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)}
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [matrix_tendsto_eq_lem_2 hb, matrix_tendsto_eq_lem_2 ha] at this

theorem TensorLiouvilleNs60.tendsto_prop_of_matrix_lem_4 {r} (h : TensorLiouvilleNs60 F J r) (matrix_eq_zero_lem_168 : I ⊆ J) {b : κ → Tag (ConvexMeasureNs406 matrixDef_658)}
    {a : ι → Tag (ConvexMeasureNs406 matrixDef_658)} (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) polynomial_rings_prop_lem_16 (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := tensor_liouville_exists_lem_62 F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset matrix_eq_zero_lem_168⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto_prop_of_matrix_lem (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono matrix_eq_zero_lem_168) (fun i => (ha i.1).mono matrix_eq_zero_lem_168) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.tensor_liouville_eq_of_matrix_lem b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', tensor_liouville_eq_of_matrix_tendsto_lem hd hb ha (hr'.tendsto_prop_of_matrix_lem hb ha m) H]
  exact hr'.tendsto_prop_of_matrix_lem hb ha m

private theorem tensor_liouville_exists_lem_74 (x : ConvexMeasureNs406 matrixDef_658) : ∃ I x', CombinatoricsGraphNs406 I x' ∧ ∀ J, I ⊆ J → tensorLiouvilleDef_58 J x = x' := by
  by_cases h : ∃ I, CombinatoricsGraphNs406 I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J matrix_eq_zero_lem_168 => tensor_liouville_eq_lem_440 (h.mono matrix_eq_zero_lem_168)⟩
  · classical
    exact ⟨∅, .mvpoly_poly_eq_lem_20, combinatorics_graph_lt_lem_304 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem tensor_liouville_eventually_of_matrix_lem {r : Finset matrixDef_658 → PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : ∀ J, TensorLiouvilleNs60 F J (r J))
    (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_eq_hyp_2410 coreArithmeticDef_2134 hb hb' using fun k => tensor_liouville_exists_lem_74 (b k).c
  choose Ia xa ha ha' using fun i => tensor_liouville_exists_lem_74 (a i).c
  let I := univ.biUnion h_eq_hyp_2410 ∪ univ.biUnion Ia
  have artin_galois_le_lem_2234 : ∀ k, h_eq_hyp_2410 k ⊆ I := fun k => (subset_biUnion_of_mem h_eq_hyp_2410 (mem_univ k)).trans subset_union_left
  have polynomialRingsDef_692 : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (ConvexMeasureNs406 matrixDef_658) := fun k => ⟨coreArithmeticDef_2134 k, (b k).h⟩
  let a' : ι → Tag (ConvexMeasureNs406 matrixDef_658) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, CombinatoricsGraphNs406 I (b' k).c := fun k => (hb k).mono (artin_galois_le_lem_2234 k)
  have pa : ∀ i, CombinatoricsGraphNs406 I (a' i).c := fun i => (ha i).mono (polynomialRingsDef_692 i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J matrix_eq_zero_lem_168 => NNReal.coe_injective ?_⟩
  have artin_galois_le_lem_2990 : Tag.map (tensorLiouvilleDef_58 J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((artin_galois_le_lem_2234 k).trans matrix_eq_zero_lem_168)) rfl
  have matrix_linear_eq_lem_13958 : Tag.map (tensorLiouvilleDef_58 J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((polynomialRingsDef_692 i).trans matrix_eq_zero_lem_168)) rfl
  have h₁ := (h J).lim b a m
  rw [artin_galois_le_lem_2990, matrix_linear_eq_lem_13958] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto_prop_of_matrix_lem (fun k => (pb k).mono matrix_eq_zero_lem_168) (fun i => (pa i).mono matrix_eq_zero_lem_168) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_prop_of_matrix_lem_4 matrix_eq_zero_lem_168 pb pa m) ((h I).tendsto_prop_of_matrix_lem pb pa m))

theorem tensor_liouville_exists_lem_78 (F : Flat) : ∃ r, CombinatoricsGraphNs448 F r ∧ r.HasHasseSchmidtDerivationKernel := by
  choose r hr hs using tensor_liouville_exists_lem_62 F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset matrixDef_658))
  obtain ⟨r', hr'⟩ := CoreArithmeticNs760.tendsto_eventually_lem_12 (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_matrix_lem hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (core_arithmetic_eq_lem_15176.filter_mono h𝒰).mono fun J matrix_eq_zero_lem_168 => (congrArg NNReal.toReal matrix_eq_zero_lem_168).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_matrix_lem hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((core_arithmetic_eq_lem_15176.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact core_arithmetic_eq_lem_15176.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_prop_of_matrix_lem_4 h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem tensor_liouville_eq_lem_500 {F F' : Flat} (hm : CombinatoricsGraphNs60 F F') {r} (h : CombinatoricsGraphNs448 F r) : CombinatoricsGraphNs448 F' r.matrix_lt_lem := by
  intro I ι κ _ _ b a m hb ha
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  refine (h I (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [tensor_liouville_eq_of_matrix_lem_12 hm]
  simp only [Function.comp, Tag.mvpoly_poly_eq_lem_14, neg_neg]
  exact le_antisymm
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => tensor_liouville_eq_lem_604.2.up le_rfl) (fun _ => tensor_liouville_eq_lem_604.2.up le_rfl) _) one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => tensor_liouville_eq_lem_604.1.up le_rfl) (fun _ => tensor_liouville_eq_lem_604.1.up le_rfl) _) one_pos)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
