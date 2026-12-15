module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part3

import Proofs.CombinatoricsGraph.WittSubspaceNs122CoreArithmeticIff

import Proofs.CoreArithmetic.CoreArithmeticNs962ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (TensorLiouvilleNs186 convex_measure_le_of_sum_lem_12 zmodZmodDef_66 zmod_eq_of_lin_indep_lem_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186
export _root_.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186 (tensor_liouville_eq_lem_688)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs186
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22 (convex_measure_eq_lem_122)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs962

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem matrix_linear_eq_lem_5946 (g : MatrixLinearNs806 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => artinGaloisDef_1418 (matrix_linear_exists_lem g (i α)) ω :=
  core_arithmetic_eq_lem_1048 convexMeasureDef_470 g i

theorem matrix_linear_ne_zero_lem_40 (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 convexMeasureDef_470 g l).Is (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) :=
  core_arithmetic_eq_lem_6690 convexMeasureDef_470 g l

theorem submodule_zmod_eq_lem_20 {a : IsSubmoduleIffPred42 p j} (h : zmodZmodDef_66 a ≠ 0) : MatrixLinearNs1134 (artinGaloisDef_1418 a) := by
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : matrix_linear_exists_lem g 0 = a)]
  exact core_arithmetic_eq_lem_2434 convexMeasureDef_470 g 0

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)

include h hG

private theorem matrix_linear_eq_of_supp_lem {g : MatrixLinearNs806 p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) = (β.sum fun _ b => b) * (j * absDef_16 η) := by
  have hN := matrix_linear_prop_lem_978 h hG
  show tensorLiouvilleDef_126 (V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [matrix_linear_eq_lem_8062 hN hg]
  exact matrix_linear_eq_of_supp_lem_4 hN hβ

private theorem matrix_linear_eq_of_supp_lem_2 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) = (β.sum fun _ b => b) * (j * absDef_16 η) :=
  matrix_linear_eq_of_supp_lem h hG hg hβ

private theorem sum_mem_lem_922 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (∑ v ∈ C, β v)) = ∑ v ∈ C, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (β v)) := by
  have hn := matrix_linear_prop_lem_978 h hG
  have hk : convexMeasureDef_100 G d ∈ ArtinGaloisNs1492 W convexMeasureDef_470 g := Set.mem_of_eq_of_mem (matrix_linear_eq_lem_8062 hn hg) (matrix_linear_mem_lem_2768 hn.convex_measure_eq_lem_1910.eqv)
  refine ((sum_mem_lem_826 convexMeasureDef_470 g C β).integral_eq_lem_164 _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((core_arithmetic_eq_lem_15524 convexMeasureDef_470 g (β v)).integral_eq_lem_164 _ hk).symm

theorem matrix_linear_eq_of_submodule_zmod_lem (g g' : MatrixLinearNs806 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s')) :
    convexMeasureDef_164 G g s = convexMeasureDef_164 G g' s' :=
  matrix_linear_eq_of_submodule_zmod_lem_18 (ι := convexMeasureDef_470) (matrix_linear_prop_lem_978 h hG) e

theorem matrix_linear_eventually_lem_128 (g : MatrixLinearNs806 p j) : ∀ᶠ d in atTop, (convexMeasureDef_540 W j).convexMeasureDef_370 g (convexMeasureDef_100 G d) = convexMeasureDef_100 G d ∧ convexMeasureDef_100 G d = convexMeasureDef_164 G g (Finset.range d) := by
  have hN := matrix_linear_prop_lem_978 h hG
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g] with d hd
  have hr := matrix_linear_eq_lem_8062 (ι := convexMeasureDef_470) hN hd
  refine ⟨?_, hr⟩
  rw [convex_measure_eq_lem_3716]
  show rho _ convexMeasureDef_470 g • V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d) = V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d)
  rw [matrix_linear_eq_lem_10644 hN.convex_measure_eq_lem_1910.eqv, mul_one, hr]

theorem matrix_linear_eventually_lem_78 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) = (β.sum fun _ b => b) * (j * absDef_16 η) := by
  filter_upwards [supp_eventually_lem_6 g β] with d hd
  exact matrix_linear_eq_of_supp_lem h hG hd.1 hd.2

theorem matrix_linear_le_of_supp_lem {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : IsConvexMeasureEqPred d g β u) : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  rw [matrix_linear_eq_of_supp_lem h hG hg hβ]
  exact core_arithmetic_le_of_supp_lem (matrix_linear_prop_lem_978 h hG) hg hβ hu

theorem core_arithmetic_eq_lem_23272 {d : ℕ} {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : IsConvexMeasureEqPred d g β u) (hu' : IsConvexMeasureEqPred d g β' u')
    (e : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β)) (e' : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β')) :
    IsConvexMeasureEqPred d g (β + β') (u ⊞₂ u') ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u ⊞₂ u') = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (β + β')) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u ⊞₂ u') = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := CoreArithmeticNs962.core_arithmetic_eq_lem_23272 hu hu'
  have up := matrix_linear_le_of_supp_lem h hG hg hs P
  have low : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u' ≤ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u ⊞₂ u') := by
    exact convex_measure_le_lem_3684 (convexMeasureDef_100 G d) u u'
  have t := matrix_linear_eq_of_supp_lem h hG hg hs
  rw [matrix_linear_eq_of_supp_lem h hG hg hβ] at e
  rw [matrix_linear_eq_of_supp_lem h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem matrix_linear_eq_lem_7606 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) : MatrixLinearNs606 G g β (ConvexMeasureNs86 W convexMeasureDef_470 g β) :=
  (supp_eventually_lem_6 g β).mono fun _ hd => ⟨core_arithmetic_eq_of_supp_lem hd.1 hd.2, rfl⟩

theorem matrix_linear_eq_lem_1776 (g : MatrixLinearNs806 p j) {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : MatrixLinearNs606 G g 0 y := by
  have hN := matrix_linear_prop_lem_978 h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g] with d hd
  refine ⟨core_arithmetic_eq_lem_19548 ⟨I, hI, hO⟩, ?_⟩
  rw [core_arithmetic_eq_zero_lem_246, convex_measure_eq_zero_lem_128]
  show tensorLiouvilleDef_126 (V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [matrix_linear_eq_lem_8062 hN hd]
  exact convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 (fun l => hO _) d).symm (matrix_linear_eq_lem_6704 hN.convex_measure_eq_lem_1910) (matrix_linear_eq_lem_11914 hN.convex_measure_eq_lem_1910.eqv hd) hI

theorem matrix_linear_prop_lem_2054 (g : MatrixLinearNs806 p j) (i : ℕ) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    (hip : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (x L) (G.up (j + 1) L) = ϱ * (j * absDef_16 η)) :
    MatrixLinearNs606 G g (Finsupp.single i ϱ) (x (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  have hN := matrix_linear_prop_lem_978 h hG
  filter_upwards [(MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨matrix_linear_eq_lem_5458 hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have h_step_hyp_62058 := core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i
  rw [matrix_linear_eq_of_supp_lem h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ h_step_hyp_62058, convex_measure_eq_lem_500 (x (matrixLinearDef_1116 convexMeasureDef_470 g i))]
  show tensorLiouvilleDef_126 (V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [matrix_linear_eq_lem_8062 hN hd]
  exact matrix_linear_eq_lem_12036 hN.convex_measure_eq_lem_1910 (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ h_step_hyp_62058, hσ]

theorem MatrixLinearNs606.box {g : MatrixLinearNs806 p j} {β β'} {u u' : W.M.F} (hu : MatrixLinearNs606 G g β u) (hu' : MatrixLinearNs606 G g β' u') :
    MatrixLinearNs606 G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', supp_eventually_lem_6 g β, supp_eventually_lem_6 g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_eq_lem_23272 h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem MatrixLinearNs606.smul {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (c : ℝ≥0) : MatrixLinearNs606 G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨core_arithmetic_eq_lem_10726 hp c, by rw [core_arithmetic_eq_lem_10344, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, e]⟩

theorem MatrixLinearNs606.convex_measure_le_lem_2116 {g : MatrixLinearNs806 p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, MatrixLinearNs606 G g β (u i)) (N : ℕ) : MatrixLinearNs606 G g β (IsPolynomialRingsExistsPred102 u N) := by
  have off : ∀ i, IsConvexMeasureExistsPred38 p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), IsConvexMeasureEqPred d g β (u i) ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (u i) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, supp_eventually_lem_6 g β] with d hd ⟨hg, hβ⟩
  have P := core_arithmetic_prop_lem_1966 off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (matrix_linear_le_of_supp_lem h hG hg hβ P) ?_⟩
  have low := (convex_measure_le_of_sum_lem_12 u N).1 (convexMeasureDef_100 G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [convex_measure_eq_lem_500, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [convex_measure_eq_lem_500 (ConvexMeasureNs86 W convexMeasureDef_470 g β) (convexMeasureDef_100 G d), convex_measure_eq_lem_500 (IsPolynomialRingsExistsPred102 u N) (convexMeasureDef_100 G d)]

theorem MatrixLinearNs606.convex_measure_eq_lem_120 {g : MatrixLinearNs806 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, MatrixLinearNs606 G g (β v) (z v)) (s) :
    MatrixLinearNs606 G g (∑ v ∈ C, β v) (zmodDef_6 p C z s) := by
  have ev := (supp_eventually_lem_6 g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v core_arithmetic_eq_lem_15176 =>
    (hz v core_arithmetic_eq_lem_15176).and (supp_eventually_lem_6 g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩
  have P := sum_mem_of_zmod_lem_10 (fun v hv' => (core_arithmetic_eq_lem_15176 v hv').1.1) s
  refine ⟨P, le_antisymm (matrix_linear_le_of_supp_lem h hG hd hs P) ?_⟩
  rw [matrix_linear_eq_of_supp_lem h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_eq_zero_lem_144 _)
  rw [(core_arithmetic_eq_lem_15176 v hv').1.2, matrix_linear_eq_of_supp_lem h hG hd (core_arithmetic_eq_lem_15176 v hv').2.2]

theorem MatrixLinearNs606.move {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (g' : MatrixLinearNs806 p j) :
    MatrixLinearNs606 G (g' * g) β (rho _ convexMeasureDef_470 g' • u) := by
  have hN := matrix_linear_prop_lem_978 h hG
  filter_upwards [hu, supp_eventually_lem_6 g β, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g', MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' h_eq_hyp_8226
  refine ⟨core_arithmetic_prop_of_supp_lem hd hβ hd' hp, ?_⟩
  have fix : rho (p ^ (j + 1)) convexMeasureDef_470 g' • convexMeasureDef_100 G d = convexMeasureDef_100 G d := by
    show rho _ convexMeasureDef_470 g' • V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d) = V convexMeasureDef_470 (ConvexMeasureNs1340.up (j + 1) G) 1 (Finset.range d)
    rw [matrix_linear_eq_lem_10644 hN.convex_measure_eq_lem_1910.eqv, mul_one, ← matrix_linear_eq_lem_8062 hN hd']
  rw [matrix_linear_eq_of_supp_lem h hG h_eq_hyp_8226 hβ, ← matrix_linear_eq_of_supp_lem h hG hd hβ, ← e, ← convex_measure_eq_lem_3466 (rho (p ^ (j + 1)) convexMeasureDef_470 g') (convexMeasureDef_100 G d) u, fix]

theorem MatrixLinearNs606.congr {g g' : MatrixLinearNs806 p j} {β β'} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) (e : ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_470 g' β') :
    MatrixLinearNs606 G g' β' u := by
  filter_upwards [hu, supp_eventually_lem_6 g β, supp_eventually_lem_6 g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := supp_subset_lem_14 W j d
  have hO : ConvexMeasureNs86 W convexMeasureDef_400 g β = ConvexMeasureNs86 W convexMeasureDef_400 g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, h_witt_le_hyp, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, h_witt_le_hyp, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem matrix_linear_eq_of_submodule_zmod_lem_4 (g g' : MatrixLinearNs806 p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_470 g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have polynomial_rings_eq_lem_4466 : ∀ {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' s') → IsConvexMeasureEqPred184 (fun ω (l : s) => matrixLinearDef_1116 convexMeasureDef_470 g l ω) fun ω (l : s') => matrixLinearDef_1116 convexMeasureDef_470 g' l ω :=
    fun e ω ω' hz => funext fun l => matrix_linear_eq_of_submodule_zmod_lem_12 (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', core_arithmetic_eq_lem_10344, core_arithmetic_eq_lem_10344, sum_mem_lem_1016, sum_mem_lem_1016, convex_measure_eq_lem_5488 (polynomial_rings_eq_lem_4466 e) (polynomial_rings_eq_lem_4466 e.symm)]

theorem closed_eq_lem_12 (g : MatrixLinearNs806 p j) : ConvexMeasureConeNs22 (IsAbsExistsPred384 G g) ∧ IsClosed (IsAbsExistsPred384 G g) := by
  refine ⟨ConvexMeasureConeNs22.convex_measure_eq_lem_122 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, MatrixLinearNs606.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, MatrixLinearNs606.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [core_arithmetic_eq_zero_lem_246] using matrix_linear_eq_lem_7606 h hG g 0

private theorem matrix_linear_eventually_lem_26 {g : MatrixLinearNs806 p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) :
    ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) u = (β.sum fun _ b => b) * (j * absDef_16 η) :=
  (hu.and (matrix_linear_eventually_lem_78 h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G))

theorem matrix_linear_eq_lem_7658 {g : MatrixLinearNs806 p j} {u u' : W.M.F} (hu : u ∈ IsAbsExistsPred384 G g) (hu' : u' ∈ IsAbsExistsPred384 G g) :
    dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' ∧ T.matrixLinearDef_1292.convexMeasureDef_370 (u ⊞₂ u') = T.matrixLinearDef_1292.convexMeasureDef_370 u ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u' ∧
      tensorLiouvilleDef_126 (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = tensorLiouvilleDef_126 u u' := by
  set S : Set W.M.F := {u | ∃ β, MatrixLinearNs606 G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.matrixLinearDef_1292.convexMeasureDef_370 x.1) (T.matrixLinearDef_1292.convexMeasureDef_370 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (TensorLiouvilleNs186.tensor_liouville_eq_lem_688 T ?_).1
    filter_upwards [matrix_linear_eventually_lem_26 h hG hx, matrix_linear_eventually_lem_26 h hG hy, matrix_linear_eventually_lem_26 h hG (MatrixLinearNs606.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.matrixLinearDef_1292.convexMeasureDef_370 x.1) (T.matrixLinearDef_1292.convexMeasureDef_370 x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.matrixLinearDef_1292.convex_measure_le_lem_844.continuous; fun_prop) continuous_dist hmem
  have hip : tensorLiouvilleDef_126 (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = tensorLiouvilleDef_126 u u' := by
    have e := abs_le_lem_16 (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u')
    have e' := abs_le_lem_16 u u'
    rw [hdist, T.matrixLinearDef_1292.convex_measure_eq_lem_6048, T.matrixLinearDef_1292.convex_measure_eq_lem_6048] at e
    linarith
  exact ⟨hdist, T.matrixLinearDef_1292.core_arithmetic_eq_lem_24402 hip, hip⟩

theorem matrix_linear_eq_lem_6708 {g : MatrixLinearNs806 p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ IsAbsExistsPred384 G g) (N : ℕ) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 u N) = IsPolynomialRingsExistsPred102 (fun i => T.matrixLinearDef_1292.convexMeasureDef_370 (u i)) N :=
  combinatorics_graph_eq_lem_2762 ((closed_eq_lem_12 h hG g).1.convex_measure_eq_of_closed_lem isClosed_closure) (fun _ hx _ hy => (matrix_linear_eq_lem_7658 h hG T hx hy).1) hu N

theorem card_eq_of_zmod_lem_22 {g : MatrixLinearNs806 p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, MatrixLinearNs606 G g (β v) (z v)) (s) :
    T.matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => T.matrixLinearDef_1292.convexMeasureDef_370 (z v)) s := by
  refine T.bot C z s ?_
  have core_arithmetic_eq_lem_7230 : ∀ᶠ d in atTop, ∀ v ∈ C, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (z v) = ((β v).sum fun _ b => b) * (j * absDef_16 η) :=
    (eventually_all_finset C).2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_eventually_lem_26 h hG (hz v core_arithmetic_eq_lem_15176)
  filter_upwards [core_arithmetic_eq_lem_7230, matrix_linear_eventually_lem_26 h hG (MatrixLinearNs606.convex_measure_eq_lem_120 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
