module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470
import Proofs.CoreArithmetic.CoreArithmeticNs962CoreArithmeticIff
import Proofs.CoreArithmetic.CoreArithmeticNs962ZmodMem34

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs962
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem matrix_linear_eq_lem_5946 (g : MatrixLinearNs806 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => artinGaloisDef_1418 (matrix_linear_exists_lem g (i α)) ω := core_arithmetic_eq_lem_1048 convexMeasureDef_470 g i
theorem matrix_linear_ne_zero_lem_40 (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 convexMeasureDef_470 g l).Is (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := core_arithmetic_eq_lem_6690 convexMeasureDef_470 g l
theorem submodule_zmod_eq_lem_20 {a : IsSubmoduleIffPred42 p j} (h : zmodZmodDef_66 a ≠ 0) : MatrixLinearNs1134 (artinGaloisDef_1418 a) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_lin_indep_zmod_lem_12 convexMeasureDef_470 (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem matrix_linear_eq_of_submodule_zmod_lem (g g' : MatrixLinearNs806 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s')) :
    convexMeasureDef_164 G g s = convexMeasureDef_164 G g' s' := matrix_linear_eq_of_submodule_zmod_lem_18 (matrix_linear_prop_lem_978 h hG) e
theorem matrix_linear_eventually_lem_128 (g : MatrixLinearNs806 p j) : ∀ᶠ d in atTop, (convexMeasureDef_540 W j).convexMeasureDef_370 g (convexMeasureDef_100 G d) = convexMeasureDef_100 G d ∧ convexMeasureDef_100 G d = convexMeasureDef_164 G g (Finset.range d) :=
  (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).mono fun d hd => have range := matrix_linear_eq_lem_8062 (ι := convexMeasureDef_470) (matrix_linear_prop_lem_978 h hG) hd
    ⟨(convex_measure_eq_lem_3716 g _).trans ((matrix_linear_eq_lem_10644 (matrix_linear_prop_lem_978 h hG).convex_measure_eq_lem_1910.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem matrix_linear_eq_of_supp_lem_2 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) = (β.sum fun _ b => b) * (j * absDef_16 η) :=
  (congrArg (tensorLiouvilleDef_126 · _) (matrix_linear_eq_lem_8062 (matrix_linear_prop_lem_978 h hG) hg)).trans (matrix_linear_eq_of_supp_lem_4 (matrix_linear_prop_lem_978 h hG) hβ)
theorem matrix_linear_eventually_lem_78 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) = (β.sum fun _ b => b) * (j * absDef_16 η) :=
  (supp_eventually_lem_6 g β).mono fun _ hd => matrix_linear_eq_of_supp_lem_2 h hG hd.1 hd.2
theorem matrix_linear_le_of_supp_lem {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : IsConvexMeasureEqPred d g β u) : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) :=
  (core_arithmetic_le_of_supp_lem (matrix_linear_prop_lem_978 h hG) hg hβ hu).trans_eq (matrix_linear_eq_of_supp_lem_2 h hG hg hβ).symm
private theorem sum_mem_lem_922 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (∑ v ∈ C, β v)) = ∑ v ∈ C, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (β v)) := by
  have abs_le_lem_984 : convexMeasureDef_100 G d ∈ ArtinGaloisNs1492 W convexMeasureDef_470 g :=
    Set.mem_of_eq_of_mem (matrix_linear_eq_lem_8062 (matrix_linear_prop_lem_978 h hG) hg) (matrix_linear_mem_lem_2768 (matrix_linear_prop_lem_978 h hG).convex_measure_eq_lem_1910.eqv)
  rw [(sum_mem_lem_826 convexMeasureDef_470 g C β).integral_eq_lem_164 _ abs_le_lem_984]
  exact Finset.sum_congr rfl fun v _ => ((core_arithmetic_eq_lem_15524 convexMeasureDef_470 g (β v)).integral_eq_lem_164 _ abs_le_lem_984).symm
theorem core_arithmetic_eq_lem_23272 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : IsConvexMeasureEqPred d g β u) (hu' : IsConvexMeasureEqPred d g β' u')
    (e : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β)) (e' : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β')) :
    IsConvexMeasureEqPred d g (β + β') (u ⊞₂ u') ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u ⊞₂ u') = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (β + β')) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u ⊞₂ u') = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := matrix_linear_le_of_supp_lem h hG hg supp (CoreArithmeticNs962.core_arithmetic_eq_lem_23272 hu hu')
  have lower := convex_measure_le_lem_3684 (convexMeasureDef_100 G d) u u'
  have add : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (β + β')) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' := by
    rw [e, e', matrix_linear_eq_of_supp_lem_2 h hG hg supp, matrix_linear_eq_of_supp_lem_2 h hG hg hβ, matrix_linear_eq_of_supp_lem_2 h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨CoreArithmeticNs962.core_arithmetic_eq_lem_23272 hu hu', by linarith, by linarith⟩
theorem matrix_linear_eq_lem_7606 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) : MatrixLinearNs606 G g β (ConvexMeasureNs86 W convexMeasureDef_470 g β) :=
  (supp_eventually_lem_6 g β).mono fun _ hd => ⟨core_arithmetic_eq_of_supp_lem hd.1 hd.2, rfl⟩
theorem matrix_linear_eq_lem_1776 (g : MatrixLinearNs806 p j) {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : MatrixLinearNs606 G g 0 y :=
  (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).mono fun d hd => ⟨core_arithmetic_eq_lem_19548 hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := matrix_linear_prop_lem_978 h hG
    rw [core_arithmetic_eq_zero_lem_246, convex_measure_eq_zero_lem_128]
    exact convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 (fun l => off _) d).symm (matrix_linear_eq_lem_6704 nice.convex_measure_eq_lem_1910)
      ((matrix_linear_eq_lem_8062 nice hd).symm ▸ matrix_linear_eq_lem_11914 nice.convex_measure_eq_lem_1910.eqv hd) on⟩
theorem matrix_linear_prop_lem_2054 (g : MatrixLinearNs806 p j) (i : ℕ) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    (hip : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (x L) (G.up (j + 1) L) = ϱ * (j * absDef_16 η)) :
    MatrixLinearNs606 G g (Finsupp.single i ϱ) (x (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  filter_upwards [supp_eventually_lem_6 g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨matrix_linear_eq_lem_5458 hd.1 hi hx hle, ?_⟩
  have nice := matrix_linear_prop_lem_978 h hG
  rw [matrix_linear_eq_of_supp_lem_2 h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i), convex_measure_eq_lem_500 (x _),
    ← matrix_linear_eq_lem_12036 nice.convex_measure_eq_lem_1910 (Finset.mem_range.2 hi) (hx.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i)), ← matrix_linear_eq_lem_8062 nice hd.1]
  rfl
theorem MatrixLinearNs606.box {g : MatrixLinearNs806 p j} {β β'} {u u' : W.M.F} (hu : MatrixLinearNs606 G g β u) (hu' : MatrixLinearNs606 G g β' u') :
    MatrixLinearNs606 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', supp_eventually_lem_6 g β, supp_eventually_lem_6 g β'] with d a a' b b'
  exact (core_arithmetic_eq_lem_23272 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem MatrixLinearNs606.smul {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (c : ℝ≥0) : MatrixLinearNs606 G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨core_arithmetic_eq_lem_10726 hd.1 c, by rw [core_arithmetic_eq_lem_10344, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hd.2]⟩
theorem MatrixLinearNs606.convex_measure_le_lem_2116 {g : MatrixLinearNs806 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, MatrixLinearNs606 G g β (u i)) (N : ℕ) : MatrixLinearNs606 G g β (IsPolynomialRingsExistsPred102 u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, supp_eventually_lem_6 g β] with d a b
  have prec := core_arithmetic_prop_lem_1966 (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (matrix_linear_le_of_supp_lem h hG b.1 b.2 prec) ?_⟩
  have lower := (convex_measure_le_of_sum_lem_12 u N).1 (convexMeasureDef_100 G d)
  rw [Finset.sum_congr rfl fun i hi => (convex_measure_eq_lem_500 _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (convex_measure_eq_lem_500 _ _)
theorem MatrixLinearNs606.convex_measure_eq_lem_120 {g : MatrixLinearNs806 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, MatrixLinearNs606 G g (β v) (z v)) (s) :
    MatrixLinearNs606 G g (∑ v ∈ C, β v) (zmodDef_6 p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, supp_eventually_lem_6 g (∑ v ∈ C, β v)] with d a b
  have prec := sum_mem_of_zmod_lem_10 (fun v core_arithmetic_eq_lem_15176 => (a v core_arithmetic_eq_lem_15176).1) s
  refine ⟨prec, le_antisymm (matrix_linear_le_of_supp_lem h hG b.1 b.2 prec) ?_⟩
  rw [sum_mem_lem_922 h hG b.1, ← Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => (a v core_arithmetic_eq_lem_15176).2]
  exact sum_eq_zero_lem_144 _
theorem MatrixLinearNs606.move {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (g' : MatrixLinearNs806 p j) :
    MatrixLinearNs606 G (g' * g) β (rho _ convexMeasureDef_470 g' • u) := by
  filter_upwards [hu, supp_eventually_lem_6 g β, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g', matrix_linear_eventually_lem_128 h hG g'] with d a b hg' fix
  refine ⟨core_arithmetic_prop_of_supp_lem b.1 b.2 hg' a.1, ?_⟩
  rw [← supp_subset_lem_52, ← fix.1, convex_measure_eq_lem_3716, convex_measure_eq_lem_3466, convex_measure_eq_lem_3466, a.2]
theorem MatrixLinearNs606.congr {g g' : MatrixLinearNs806 p j} {β β'} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (e : ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_470 g' β') :
    MatrixLinearNs606 G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((supp_eventually_lem_6 g β).and (supp_eventually_lem_6 g' β')).exists
  obtain ⟨τ, flip⟩ := supp_subset_lem_14 W j d
  have e' : ConvexMeasureNs86 W convexMeasureDef_400 g β = ConvexMeasureNs86 W convexMeasureDef_400 g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [MatrixLinearNs606, IsConvexMeasureEqPred, e, e'] using hu
theorem matrix_linear_eq_of_submodule_zmod_lem_4 (g g' : MatrixLinearNs806 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_470 g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', core_arithmetic_eq_lem_10344, core_arithmetic_eq_lem_10344, sum_mem_lem_1016, sum_mem_lem_1016]
  refine congrArg _ (convex_measure_eq_lem_5488 (fun _ _ statement_type_bridge => funext fun i => matrix_linear_eq_of_submodule_zmod_lem_12 ?_ _ _ statement_type_bridge)
    fun _ _ statement_type_bridge => funext fun i => matrix_linear_eq_of_submodule_zmod_lem_12 ?_ _ _ statement_type_bridge)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem closed_eq_lem_12 (g : MatrixLinearNs806 p j) : ConvexMeasureConeNs22 (IsAbsExistsPred384 G g) ∧ IsClosed (IsAbsExistsPred384 G g) :=
  ⟨ConvexMeasureConeNs22.convex_measure_eq_lem_122 ⟨⟨0, core_arithmetic_eq_zero_lem_246 (W := W) ▸ matrix_linear_eq_lem_7606 h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G))
theorem matrix_linear_eq_lem_7658 {g : MatrixLinearNs806 p j} {u u' : W.M.F} (hu : u ∈ IsAbsExistsPred384 G g) (hu' : u' ∈ IsAbsExistsPred384 G g) :
    dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' ∧ T.matrixLinearDef_1292.convexMeasureDef_370 (u ⊞₂ u') = T.matrixLinearDef_1292.convexMeasureDef_370 u ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u' ∧
      tensorLiouvilleDef_126 (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = tensorLiouvilleDef_126 u u' := by
  have norm : ∀ x, norm_integral_eq_of_measurable_lem (T.matrixLinearDef_1292.convexMeasureDef_370 x) = norm_integral_eq_of_measurable_lem x := fun x => (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x x).2
  have IsSumZmodLePred8 : LipschitzWith 1 T.matrixLinearDef_1292.convexMeasureDef_370 := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (T.matrixLinearDef_1292.convexMeasureDef_370 x) (T.matrixLinearDef_1292.convexMeasureDef_370 y) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ x y).1
      rw [abs_le_lem_16, abs_le_lem_16, norm, norm]
      linarith)
  have cont := IsSumZmodLePred8.continuous
  have iso : dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.matrixLinearDef_1292.convexMeasureDef_370 q.1) (T.matrixLinearDef_1292.convexMeasureDef_370 q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.tensor_liouville_eq_lem_688 ?_).1
    filter_upwards [hx, hx', supp_eventually_lem_6 g β, supp_eventually_lem_6 g β'] with d a a' b b'
    exact (core_arithmetic_eq_lem_23272 h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, convex_measure_eq_lem_1658 IsSumZmodLePred8 T.convex_measure_mem_lem_444 iso, by rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, norm, norm, iso]⟩
theorem matrix_linear_eq_lem_6708 {g : MatrixLinearNs806 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ IsAbsExistsPred384 G g) (N : ℕ) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 u N) = IsPolynomialRingsExistsPred102 (fun i => T.matrixLinearDef_1292.convexMeasureDef_370 (u i)) N :=
  combinatorics_graph_eq_lem_2762 ((closed_eq_lem_12 h hG g).1.convex_measure_eq_of_closed_lem isClosed_closure) (fun _ hx _ hy => (matrix_linear_eq_lem_7658 h hG T hx hy).1) hu N
theorem card_eq_of_zmod_lem_22 {g : MatrixLinearNs806 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, MatrixLinearNs606 G g (β v) (z v)) (s) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => T.matrixLinearDef_1292.convexMeasureDef_370 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [MatrixLinearNs606.convex_measure_eq_lem_120 h hG C hz s, (eventually_all_finset C).2 hz, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g] with d a b hg
  rw [a.2, sum_mem_lem_922 h hG hg, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => (b v core_arithmetic_eq_lem_15176).2]

end PlacedTensorLiouville.MatrixLinearNs370
