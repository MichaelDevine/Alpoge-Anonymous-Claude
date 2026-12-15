module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeTendstoCardLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1594
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1594 (convexMeasureDef_370)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1594
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (ArtinGaloisNs2186)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_lem_5144 convex_measure_iff_lem_262 convex_measure_iff_lem_40)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_6892)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

section ConvexMeasureNs198
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {B : ConvexMeasureNs198 p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : ArtinGaloisStruct14 p}
theorem matrix_linear_eventually_lem_150 (i : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem matrix_linear_prop_lem_772 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) {i : ℕ} (hd : d i ≠ 0) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hd).polynomial_rings_iff_lem_330 y).1 ((hy.convex_measure_ne_zero_lem_166 hγ).2.2 d _ (matrix_linear_eventually_lem_150 i) hd)
theorem matrix_linear_eq_lem_5156 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) (hy' : B.ConvexMeasureNs1268 y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hi
  rw [convex_measure_eq_lem_5090 _ y', ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o (matrix_linear_prop_lem_772 hγ hy' hi) (matrix_linear_prop_lem_772 hγ hy hi),
    convex_measure_eq_lem_5090 y' y]
theorem matrix_linear_eq_of_lin_indep_zmod_lem_4 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) (hy' : B.ConvexMeasureNs1268 y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have h_ne_zero_hyp_60 : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hd
  have q : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, convex_measure_eq_lem_500, B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ ind,
      B.integral_eq_zero_lem_22 hγ hγ (matrix_linear_eventually_lem_150 i) h_ne_zero_hyp_60 (by simpa using hd'), add_zero]
  have hz := CoreArithmeticNs3666.ConvexMeasureNs1122.box o (matrix_linear_prop_lem_772 hγ hy' hd) q
  have h_step_hyp_19990 := CoreArithmeticNs3666.ConvexMeasureNs1122.box o (matrix_linear_prop_lem_772 hγ hy' hd) (matrix_linear_prop_lem_772 hγ hy hd)
  rw [convex_measure_eq_lem_5090 (y ⊞₂ B.F γ d), ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o hz (matrix_linear_prop_lem_772 hγ hy hd),
    matrix_linear_eq_lem_5156 hγ hy' hy h_ne_zero_hyp_60, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o h_step_hyp_19990 q, convex_measure_eq_lem_5090 y' y, convex_measure_eq_lem_5090 (B.F γ d')]
end ConvexMeasureNs198

private theorem matrix_linear_iff_lem_1190 {I : Finset CombinatoricsGraphNs16} {a b : towerBound} : IsTensorLiouvilleLtPred I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem matrix_linear_iff_lem_796 {I : Finset CombinatoricsGraphNs16} {a b : towerBound} : coreArithmeticDef_826 I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem matrix_linear_prop_lem_390 {γ : convexMeasureDef_312} {J : Finset CombinatoricsGraphNs16} (hγ : Renaming γ.1 J) (I : Finset CombinatoricsGraphNs16) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => matrix_linear_iff_lem_1190.2 fun n hn =>
    matrix_linear_iff_lem_1190.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => matrix_linear_iff_lem_796.2 fun n hn => ?_⟩
  by_cases matrix_eq_zero_lem_168 : n ∈ J
  · exact matrix_linear_iff_lem_796.1 (hγ.2 ω ω' (matrix_linear_iff_lem_796.2 fun m hm =>
      matrix_linear_iff_lem_796.1 e m (Finset.mem_union_left _ hm))) n matrix_eq_zero_lem_168
  · rw [matrix_linear_iff_lem_1190.1 (hγ.1 ω) n matrix_eq_zero_lem_168, matrix_linear_iff_lem_1190.1 (hγ.1 ω') n matrix_eq_zero_lem_168]
    exact matrix_linear_iff_lem_796.1 e n hn

omit [Fact p.Prime] in
theorem matrix_linear_prop_of_disjoint_lem_2 {γ : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : towerBound}
    (h : IsTensorLiouvilleLtPred J a b) : IsTensorLiouvilleLtPred J (γ.1 a) (γ.1 b) := by
  rw [matrix_linear_iff_lem_1190] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : coreArithmeticDef_826 I a b := matrix_linear_iff_lem_796.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact matrix_linear_iff_lem_796.1 (hγ.2 a b hf) n hI
  · rw [matrix_linear_iff_lem_1190.1 (hγ.1 a) n hI, matrix_linear_iff_lem_1190.1 (hγ.1 b) n hI]
    exact h n hn
private theorem matrix_linear_ne_zero_lem_516 (a b : IsSubmoduleIffPred42 p j) : artinGaloisDef_1418 (a + b) = fun ω => artinGaloisDef_1418 a ω + artinGaloisDef_1418 b ω := zmod_eq_lem_1160 convexMeasureDef_470 a b
private theorem matrix_linear_eq_lem_3292 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧
    matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) ∧
    matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) (2 * i + 2) = convexMeasureDef_40 0 ∧ matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) (2 * i + 3) = convexMeasureDef_40 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) l = convexMeasureDef_40 l := by
  rw [matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, (matrix_linear_ne_zero_lem_150 i).1, (matrix_linear_ne_zero_lem_150 i).2.1, (matrix_linear_ne_zero_lem_150 i).2.2.1,
    (matrix_linear_ne_zero_lem_150 i).2.2.2.1]
  exact ⟨(matrix_linear_ne_lem_46 i).1, (matrix_linear_ne_lem_46 i).2.1, (matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega),
    (matrix_linear_ne_lem_46 i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [matrix_linear_ne_lem_118, (matrix_linear_ne_zero_lem_150 i).2.2.2.2 l a b c d]
      exact (matrix_linear_ne_lem_46 i).2.2 l c d⟩
variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem MatrixLinearNs2860.coreArithmeticDef_824 (hΦ : MatrixLinearNs2860 O u Φ) : ConvexMeasureConeNs14 Φ := by
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j 2
  have zero : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
  have n₀ := convex_measure_eq_lem_2480 (D := D) (j := j + 1)
    (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) (integral_eq_lem_66 η l))
  have n₁ := convex_measure_eq_lem_2480 (D := D) (j := j + 1)
    (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) zero)
  have u₀ := (convex_measure_eq_lem_2302 (p := p) (j := j) 0).deriv_norm_eventually_lem
  have u₁ := (convex_measure_eq_lem_2302 (p := p) (j := j) 1).deriv_norm_eventually_lem
  have on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) (IsConvexMeasureLePred150 D η l j) :=
    (closed_disjoint_abs_exists_lem _).1.box _ (((convex_measure_eq_lem_2302 0).convex_measure_prop_lem_1182 (n₀.eqv.polynomial_rings_exists_lem u₀)).mono Finset.subset_union_left) _
      (((convex_measure_eq_lem_2302 1).convex_measure_prop_lem_1182 (n₁.eqv.polynomial_rings_exists_lem u₁)).mono Finset.subset_union_right)
  have sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ Φ (IsConvexMeasureLePred150 D η l j) := by
    rw [MatrixLinearExpansionNs, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.sum_ne_zero_of_abs_lem
  have abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsConvexMeasureLePred150 D η l j) :=
    (abs_prop_lem_42 R.matrix_linear_eq_lem_3368).box _
      (R.convex_measure_prop_lem_670 D (convex_measure_eq_lem_7244 (integral_eq_lem_66 η l)) (a := 0) (by norm_num)) _
      (R.convex_measure_prop_lem_670 D (convex_measure_eq_lem_7244 zero) (a := 1) (by norm_num))
  have := MatrixLinearExpansionNs.coreArithmeticDef_824 R.matrix_linear_eq_lem_3368 abs_le_lem_984 sum_ne_zero_of_abs_lem (convex_measure_prop_lem_1776 n₀ n₁ (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem) R.inv 0
  simpa using this
include h hG
theorem matrix_linear_mem_lem_1320 (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    O.T.b.convexMeasureDef_370 g (O.G' a) = O.G' (g.1 a) := by
  rw [ConvexMeasureNs1798.G', ConvexMeasureNs1798.G', ConvexMeasureNs1798.matrixLinearDef_1292, ConvexMeasureNs1798.matrixLinearDef_1292, O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716,
    (convex_measure_ne_lem_26 h hG).eqv.matrix_linear_eq_lem_5400 g ha]
theorem MatrixLinearNs2860.move (hΦ : MatrixLinearNs2860 O u Φ) (g : MatrixLinearNs806 p j) : rho _ convexMeasureDef_470 g • Φ ∈ MatrixLinearFramesNs G g {0, 1} (PolynomialRingsNs1156 η l) ∧
    O.matrixLinearDef_1292 (rho _ convexMeasureDef_470 g • Φ) = convexMeasureDef_500 O (matrix_linear_exists_lem g 0) (matrix_linear_exists_lem g 1) ∧ (matrixLinearDef_534 g 0 1).ArtinGaloisNs2186 (rho _ convexMeasureDef_470 g • Φ) := by
  refine ⟨by simpa using MatrixLinearFramesNs.move h hG hΦ.matrix_linear_eq_lem_2250 g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.convexMeasureDef_370 g (x ⊞₂ y) = O.T.b.convexMeasureDef_370 g x ⊞₂ O.T.b.convexMeasureDef_370 g y := fun x y => by
      simp only [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.convexMeasureDef_370 g (c • x) = c • O.T.b.convexMeasureDef_370 g x := fun c x => by
      simp only [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064]
    simp only [ConvexMeasureNs1798.matrixLinearDef_1292]
    rw [← convex_measure_eq_lem_3716, ← O.T.tendsto_eq_lem_162, ← ConvexMeasureNs1798.matrixLinearDef_1292, hΦ.matrixLinearDef_1292, convexMeasureDef_500, convexMeasureDef_500, hb, hs, hb,
      matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 0), matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 1),
      O.core_arithmetic_eq_lem_21950 h hG (integral_eq_lem_66 η l) g (matrix_linear_ne_zero_lem_162 0)]
  · simp only [WittSubspaceNs122.ArtinGaloisNs2186, matrixLinearDef_534, inv_smul_smul]
    exact hΦ.on
theorem matrix_linear_mem_lem_408 (O : ConvexMeasureNs1798 D η l G) (g : MatrixLinearNs806 p j) (a : ℕ) :
    G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ∈ IsAbsExistsPred384 G g :=
  matrix_linear_mem_lem_1918 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g a)
theorem matrix_linear_eq_lem_4738 (g : MatrixLinearNs806 p j) (a b c d : ℕ) :
    (O.G' (matrix_linear_exists_lem g a) ⊞₂ O.G' (matrix_linear_exists_lem g b)) ⊞₂ (O.G' (matrix_linear_exists_lem g c) ⊞₂ O.G' (matrix_linear_exists_lem g d)) =
    O.matrixLinearDef_1292 ((G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) ⊞₂
      (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g c)) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g d)))) := by
  have m := matrix_linear_mem_lem_408 h hG O g
  have k := (closed_eq_lem_12 h hG g).1
  simp only [ConvexMeasureNs1798.G', ConvexMeasureNs1798.matrixLinearDef_1292]
  rw [(matrix_linear_eq_lem_7658 h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (m a) (m b)).2.1, (matrix_linear_eq_lem_7658 h hG O.T (m c) (m d)).2.1]
private theorem matrix_linear_mem_lem_2222 (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, CoreArithmeticNs488 K ∧ ∀ l ∈ s, G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := convex_measure_mem_lem_294 (MatrixLinearNs2036.lin_indep_zmod_eq_lem_8 g s)
    (x := fun i : s => G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) fun i =>
      ⟨(convex_measure_ne_lem_26 h hG).coreArithmeticDef_824 _ (MatrixLinearNs1332.matrix_linear_eq_lem_12158 g i), (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem (MatrixLinearNs1332.matrix_linear_eq_lem_12158 g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem matrix_linear_eq_lem_8574 (i : ℕ) :
    convexMeasureDef_500 O (convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3)) ⊞₂
      convexMeasureDef_500 O (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) =
      convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1) ⊞₂ convexMeasureDef_500 O (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) := by
  have hψ := integral_eq_lem_66 (p := p) η l
  have b₂ : matrix_linear_exists_lem (matrixLinearDef_762 p j i) (2 * i + 2) = convexMeasureDef_40 (2 * i + 2) := (matrix_linear_ne_zero_lem_718 i).2.2 _ (by omega) (by omega)
  have b₃ : matrix_linear_exists_lem (matrixLinearDef_762 p j i) (2 * i + 3) = convexMeasureDef_40 (2 * i + 3) := (matrix_linear_ne_zero_lem_718 i).2.2 _ (by omega) (by omega)
  have matrix_linear_eventually_lem_148 : ∀ {a b : IsSubmoduleIffPred42 p j}, zmodZmodDef_66 a ≠ 0 → zmodZmodDef_66 b ≠ 0 → O.Z.ConvexMeasureNs1268 (PolynomialRingsNs1156 η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.abs_ne_zero_lem_122.cone.smul _ _ (zmod_eq_lem_130 O h hG ha hb)
  have k₂ := matrix_linear_eventually_lem_148 (matrix_linear_ne_zero_lem_162 (2 * i + 2)) (matrix_linear_ne_zero_lem_162 (2 * i + 3))
  have h_lin_indep_hyp_108 : LinearIndependent (ZMod p) ![zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j), zmodZmodDef_66 (convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j)] :=
    lin_indep_zmod_eq_lem_8 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![zmodZmodDef_66 (convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j), zmodZmodDef_66 (convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j)] := by
    simpa only [(matrix_linear_ne_zero_lem_718 i).1, b₂] using lin_indep_zmod_eq_lem_8 (matrixLinearDef_762 p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : zmodZmodDef_66 (convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) : IsSubmoduleIffPred42 p j) ≠ 0 := (matrix_linear_ne_zero_lem_718 i).2.1 ▸ matrix_linear_ne_zero_lem_426 (matrixLinearDef_762 p j i) 1
  obtain ⟨K, f, m⟩ := matrix_linear_mem_lem_2222 h hG (matrixLinearDef_762 p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := matrix_linear_mem_lem_2222 h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.zmod_lt_lem_36 h j.le_succ).2.1
  have e₁ := matrix_linear_eq_lem_4738 h hG (O := O) (matrixLinearDef_762 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := matrix_linear_eq_lem_4738 h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [CoreArithmeticNs488.convex_measure_eq_lem_4402 f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (matrix_linear_ne_zero_lem_718 i).1, (matrix_linear_ne_zero_lem_718 i).2.1, b₂, b₃, matrix_linear_ne_zero_lem_516, matrix_linear_ne_zero_lem_516,
    le _ _ (prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).deriv_norm_eventually_lem,
    le _ _ (prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).deriv_norm_eventually_lem] at e₁
  rw [CoreArithmeticNs488.convex_measure_eq_lem_4402 f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [convexMeasureDef_500]
  rw [matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (matrix_linear_eventually_lem_148 (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [zmod_eq_lem_568, zmod_eq_lem_800])
      (by simp [zmod_eq_lem_800, Finsupp.single_apply]),
    matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (matrix_linear_eventually_lem_148 (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1)) k₂ h_lin_indep_hyp_108 (i := 0) (by simp [zmod_eq_lem_800])
      (by simp [zmod_eq_lem_800, Finsupp.single_apply]),
    zmod_eq_lem_568, O.Z.convex_measure_eq_of_lin_indep_zmod_lem_2 hψ h_lin_indep_hyp_108, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, e₁.trans e₀.symm]
  rfl
theorem MatrixLinearNs2860.flat (hΦ : MatrixLinearNs2860 O u Φ) (i : ℕ) :
    rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ =
    Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ := by
  have f := matrix_linear_eq_lem_3292 (p := p) (j := j) i
  have b₂ : matrix_linear_exists_lem (matrixLinearDef_762 p j i) (2 * i + 2) = convexMeasureDef_40 (2 * i + 2) := (matrix_linear_ne_zero_lem_718 i).2.2 _ (by omega) (by omega)
  have b₃ : matrix_linear_exists_lem (matrixLinearDef_762 p j i) (2 * i + 3) = convexMeasureDef_40 (2 * i + 3) := (matrix_linear_ne_zero_lem_718 i).2.2 _ (by omega) (by omega)
  have polynomial_rings_le_lem_1280 := hΦ.move h hG (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i)
  have polynomialRingsDef_1172 := hΦ.move h hG (matrixLinearDef_1612 p j i)
  rw [f.1, f.2.1] at polynomial_rings_le_lem_1280
  rw [(matrix_linear_ne_zero_lem_150 i).1, (matrix_linear_ne_zero_lem_150 i).2.1] at polynomialRingsDef_1172
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (f.1.trans (matrix_linear_ne_zero_lem_718 i).1.symm) (f.2.1.trans (matrix_linear_ne_zero_lem_718 i).2.1.symm)) polynomial_rings_le_lem_1280.1
  have xC := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 ((matrix_linear_ne_zero_lem_150 i).1.trans b₂.symm) ((matrix_linear_ne_zero_lem_150 i).2.1.trans b₃.symm)) polynomialRingsDef_1172.1
  have h_eq_hyp_1418 := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (g' := 1) (matrix_linear_eq_lem_7228 (matrix_linear_ne_zero_lem_150 i).1 (matrix_linear_ne_zero_lem_150 i).2.1) polynomialRingsDef_1172.1
  have s₄ : IsMultiplicativeSpectrumPoint 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      IsMultiplicativeSpectrumPoint (matrixLinearDef_762 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => supp_iff_lem_4 (matrixLinearDef_762 p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      supp_iff_lem_4 (1 : MatrixLinearNs806 p j) hl
    refine matrix_linear_eq_lem_6746 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(matrix_linear_ne_zero_lem_718 i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(matrix_linear_ne_zero_lem_718 i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show convexMeasureDef_40 (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show convexMeasureDef_40 (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(matrix_linear_ne_zero_lem_718 i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(matrix_linear_ne_zero_lem_718 i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.box h hG hd xA xC))
      (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG s₄ (MatrixLinearFramesNs.box h hG hd hΦ.matrix_linear_eq_lem_2250 h_eq_hyp_1418)))).1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 xA) (MatrixLinearFramesNs.convex_measure_mem_lem_182 xC)).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (MatrixLinearFramesNs.convex_measure_mem_lem_182 h_eq_hyp_1418)).2.1,
    show O.T.matrixLinearDef_1292.convexMeasureDef_370 _ = _ from polynomial_rings_le_lem_1280.2.1, show O.T.matrixLinearDef_1292.convexMeasureDef_370 _ = _ from polynomialRingsDef_1172.2.1,
    show O.T.matrixLinearDef_1292.convexMeasureDef_370 _ = _ from hΦ.matrixLinearDef_1292,
    matrix_linear_eq_lem_8574 h hG i,
    dist_self]

omit h hG in
private theorem matrix_linear_eq_lem_10972 {γ : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : coreArithmeticDef_1968 p j l ∉ I)
    (ω : towerBound) : artinGaloisDef_1418 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) (γ.1 ω) = artinGaloisDef_1418 (convexMeasureDef_40 l) ω := by
  have := (combinatorics_graph_iff_lem_426 (prime_zmod_le_lem_6 p j) (convexMeasureDef_470 l) (γ.1 ω) ω).2 (matrix_linear_iff_lem_1190.1 (hγ.1 ω) _ hl)
  rw [← convex_measure_eq_lem_748] at this
  exact this
theorem MatrixLinearNs2860.polynomial_rings_exists_lem (hΦ : MatrixLinearNs2860 O u Φ) : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ := by
  intro γ hγ
  have core_arithmetic_eq_lem_15176 : ∀ ω, coreArithmeticDef_2466 p j 0 1 (γ.1 ω) = coreArithmeticDef_2466 p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := γ.2
  obtain ⟨m, hm⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) (J ∪ IsPrimeIffPred4 p j 0 1)
  have h_eq_hyp_308 := hm m le_rfl
  have log_eventually_lem_8 := Finset.disjoint_union_right.1 h_eq_hyp_308
  have f := matrix_linear_eq_lem_3292 (p := p) (j := j) m
  have mem₂ : coreArithmeticDef_1968 p j (2 * m + 2) ∈ IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3) := by simp [IsPrimeIffPred4]
  have h_step_hyp_31752 : coreArithmeticDef_1968 p j (2 * m + 3) ∈ IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3) := by simp [IsPrimeIffPred4]
  have h_step_hyp_56804 : ∀ (δ : convexMeasureDef_312) (I : Finset CombinatoricsGraphNs16), Renaming δ.1 I →
      Disjoint (IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : MatrixLinearNs806 p j) {y : W.M.F}, (matrixLinearDef_534 g 0 1).ArtinGaloisNs2186 y →
      (matrixLinearDef_534 g 0 1).polynomial_rings_iff_lem_290 = IsTensorLiouvilleLtPred (IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 0) (δ.1 ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω) → (∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 1) (δ.1 ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine convex_measure_eq_lem_5144 hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := matrix_linear_ne_lem_56 g (zero_ne_one (α := ℕ))
      rw [WittSubspaceNs122.Is] at e
      rw [← e]
      show mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (δ.1 ω) = mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) ω
      simp only [mvpoly_poly_eq_lem_28, e₀, e₁]
    · rw [hc] at hab ⊢
      exact matrix_linear_prop_of_disjoint_lem_2 hδ hd hab
  have w₂ := matrix_linear_eq_lem_10972 matrix_eq_zero_lem_168 (fun h => Finset.disjoint_left.1 log_eventually_lem_8.1 mem₂ h)
  have w₃ := matrix_linear_eq_lem_10972 matrix_eq_zero_lem_168 (fun h => Finset.disjoint_left.1 log_eventually_lem_8.1 h_step_hyp_31752 h)
  have abs_iff_lem_174 : γ • rho _ convexMeasureDef_470 (matrixLinearDef_408 p j m * matrixLinearDef_1612 p j m) • Φ = rho _ convexMeasureDef_470 (matrixLinearDef_408 p j m * matrixLinearDef_1612 p j m) • Φ :=
    h_step_hyp_56804 γ J matrix_eq_zero_lem_168 log_eventually_lem_8.1 _ (hΦ.move h hG _).2.2
      (matrix_linear_eq_lem_9986 ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, matrix_linear_ne_zero_lem_516]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (core_arithmetic_eq_lem_15176 ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, matrix_linear_ne_zero_lem_516]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (core_arithmetic_eq_lem_15176 ω)) (w₃ ω))
  have h_eq_hyp_5804 := matrix_linear_eq_lem_9986 (g := matrixLinearDef_1612 p j m) ⟨by omega, by omega⟩ (matrix_linear_ne_zero_lem_150 m).2.2.1 (matrix_linear_ne_zero_lem_150 m).2.2.2.1
    (matrix_linear_ne_zero_lem_150 m).2.2.2.2
  have h_eq_hyp_6782 : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3)) (rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j m) • Φ) :=
    fun δ I hδ hd =>
    h_step_hyp_56804 δ I hδ hd _ (hΦ.move h hG _).2.2 h_eq_hyp_5804
      (fun ω => by
        rw [(matrix_linear_ne_zero_lem_150 m).1]
        exact matrix_linear_eq_lem_10972 hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(matrix_linear_ne_zero_lem_150 m).2.1]
        exact matrix_linear_eq_lem_10972 hδ (fun h => Finset.disjoint_left.1 hd h_step_hyp_31752 h) ω)
  have complex_analytic_mem_lem_166 : γ • rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j m) • Φ = rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j m) • Φ :=
    h_eq_hyp_6782 γ J matrix_eq_zero_lem_168 log_eventually_lem_8.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j m) • Φ = Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [convex_measure_eq_lem_3814, abs_iff_lem_174, complex_analytic_mem_lem_166] at this
    rw [← this, fl]
  have h_step_hyp_37420 : ConvexMeasureNs352 W (IsPrimeIffPred4 p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (matrix_linear_prop_lem_390 matrix_eq_zero_lem_168 _)).IsTensorLiouvilleLtPred h_eq_hyp_308
  have := (convex_measure_eq_lem_6892 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 _) ((MatrixLinearNs2860.coreArithmeticDef_824 hΦ).g _) (convex_measure_iff_lem_40.2 h_eq_hyp_6782) (convex_measure_iff_lem_262.2 h_step_hyp_37420)
    (convex_measure_iff_lem_262.2 (hΦ.on.IsTensorLiouvilleLtPred log_eventually_lem_8.2))).1
  rw [convex_measure_eq_lem_5090 _ (γ • Φ), convex_measure_eq_lem_5090 _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
