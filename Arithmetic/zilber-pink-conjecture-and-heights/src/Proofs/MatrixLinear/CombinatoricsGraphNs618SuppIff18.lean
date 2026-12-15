module

public import Proofs.ConvexMeasure.WittSubspaceNs122SuppNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176 Module

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem supp_iff_lem_18 {d d' : ℕ} (h : d ≤ d') : MatrixLinearNs2008 p d ≤ MatrixLinearNs2008 p d' := MatrixLinearNs2036.supp_iff_lem_18 h

theorem supp_iff_lem_10 {d : ℕ} {v : ArtinGaloisStruct14 p} : v ∈ MatrixLinearNs2008 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem supp_eventually_lem_2 {i d : ℕ} (h : i < d) : e p i ∈ MatrixLinearNs2008 p d :=
  supp_iff_lem_10.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem supp_eventually_lem_14 (v : ArtinGaloisStruct14 p) : ∀ᶠ d in atTop, v ∈ MatrixLinearNs2008 p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => supp_iff_lem_10.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance h_step_hyp_41390 (d : ℕ) : Module.Finite (ZMod p) (MatrixLinearNs2008 p d) := by
  rw [MatrixLinearNs2008, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem matrix_linear_eq_of_submodule_zmod_lem_14 {d : ℕ} {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {φ : PolynomialRingsNs232 p}
    {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ∈ ComplexAnalyticNs18) (hφ : φ v ≠ 0) : ComplexAnalyticNs18 ⊔ LinearMap.ker φ ⊓ MatrixLinearNs2008 p d = MatrixLinearNs2008 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (ComplexAnalyticNs18.smul_mem _ core_arithmetic_eq_lem_15176)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB core_arithmetic_eq_lem_15176))⟩)
  simp [LinearMap.mem_ker, hφ]

def finrankSubmoduleLogDef (ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : ℝ :=
  (finrank (ZMod p) ComplexAnalyticNs18 + finrank (ZMod p) h_submodule_hyp_56 -
    2 * finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p))) * Real.log p

abbrev MatrixLinearNs1404 (j d : ℕ) (u : W.M.F) : Prop := ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) u

theorem MatrixLinearNs1404.mono {d d' : ℕ} {u : W.M.F} (h : MatrixLinearNs1404 j d u) (hd : d ≤ d') : MatrixLinearNs1404 j d' u :=
  ConvexMeasureConeNs2.mono h <| MatrixLinearNs2036.combinatorics_graph_eq_lem_6060 fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem MatrixLinearNs1404.box {d : ℕ} {u u' : W.M.F} (h : MatrixLinearNs1404 j d u) (h' : MatrixLinearNs1404 j d u') :
    MatrixLinearNs1404 j d (u ⊞₂ u') := fun g hg => by rw [convex_measure_eq_lem_3814, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_13872 (d : ℕ) : Indep (artinGaloisDef_1418 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p j)) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) :=
  convex_measure_prop_of_disjoint_lem_2 (MatrixLinearNs2036.matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 Finsupp.support_single_subset)
    (MatrixLinearNs2036.convex_measure_eq_lem_6710 _)
    (MatrixLinearNs2036.disjoint_supp_zmod_subset_lem (s := {d}) (t := Finset.range d) (by simp))

theorem matrix_linear_ne_zero_lem_162 (d : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p j) ≠ 0 := by
  rw [MatrixLinearNs2036.zmod_eq_lem_800]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d₀ d : ℕ}

include h hG

theorem matrix_linear_eq_lem_5464 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) : MatrixLinearNs1404 j d (zmodZmodDef_114 G ComplexAnalyticNs18 d) := (matrix_linear_le_lem_966 h hG hB).2.1

private theorem matrix_linear_eq_lem_5810 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {u : W.M.F} (hu : MatrixLinearNs1404 j d u) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 (d + 1)) u = tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) u ∧
      zmodZmodDef_114 G ComplexAnalyticNs18 (d + 1) ⊞₂ u = G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d)) ⊞₂ (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ u) := by
  have read := (hG.zmod_lt_lem_36 h j.le_succ).1
  have hN : ConvexMeasureConeNs14 (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d))) := read.coreArithmeticDef_824 _ (MatrixLinearNs2036.matrix_linear_eq_lem_2208 1 d)
  have := convex_measure_eq_lem_7626 (matrix_linear_eq_lem_13872 d) hN (fun q _ => (convex_measure_eq_zero_lem_578 q).le) (by rwa [convex_measure_eq_lem_2852])
    (read.eqv.polynomial_rings_exists_lem (MatrixLinearNs2036.matrix_linear_eq_lem_2208 1 d)) (fun g _ => convex_measure_eq_zero_lem_972 g) (matrix_linear_eq_lem_5464 h hG hB) hu
  rw [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add, convex_measure_eq_lem_2852] at this
  rw [matrix_linear_eq_lem_5720 h hG hB, convex_measure_eq_lem_5090 (zmodZmodDef_114 G ComplexAnalyticNs18 d)]
  exact this.2

theorem matrix_linear_eq_lem_6446 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) {u : W.M.F} (hu : MatrixLinearNs1404 j d₀ u) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) u = tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(matrix_linear_eq_lem_5810 h hG (hB.trans (supp_iff_lem_18 hd)) (MatrixLinearNs1404.mono hu hd)).1, ih]

theorem matrix_linear_eq_lem_3880 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) {u u' : W.M.F} (hu : MatrixLinearNs1404 j d₀ u)
    (hu' : MatrixLinearNs1404 j d₀ u') (e : zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ u = zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ u = zmodZmodDef_114 G h_submodule_hyp_56 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(matrix_linear_eq_lem_5810 h hG (hB.trans (supp_iff_lem_18 hd)) (MatrixLinearNs1404.mono hu hd)).2,
      (matrix_linear_eq_lem_5810 h hG (hB'.trans (supp_iff_lem_18 hd)) (MatrixLinearNs1404.mono hu' hd)).2, ih]

theorem sqrt_eq_lem_8 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) :
    dist (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d) = √(finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56) := by
  have h1 := (finrank_submodule_log_eq_lem h hG hB hB').1
  have h2 := (finrank_submodule_log_eq_lem h hG hB hB).1
  have h3 := (finrank_submodule_log_eq_lem h hG hB' hB').1
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, inf_idem] at h2 h3
  rw [tensorLiouvilleDef_126] at h1
  have e : dist (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d) ^ 2 = finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
    rw [finrankSubmoduleLogDef]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem zmod_le_lem_102 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) : 0 ≤ finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 ≤ ComplexAnalyticNs18))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 ≤ h_submodule_hyp_56))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem matrix_linear_le_lem_306 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) = d₀ * (j * absDef_16 η) := by
  rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_6446 h hG bot_le (matrix_linear_eq_lem_5464 h hG hB) hd, (finrank_submodule_log_eq_lem h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem matrix_linear_eq_lem_7628 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀) =
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) := by
  rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_6446 h hG bot_le (MatrixLinearNs1404.box (matrix_linear_eq_lem_5464 h hG hB) (matrix_linear_eq_lem_5464 h hG hB')) hd,
    matrix_linear_eq_lem_6446 h hG bot_le (matrix_linear_eq_lem_5464 h hG hB) hd, matrix_linear_eq_lem_6446 h hG bot_le (matrix_linear_eq_lem_5464 h hG hB') hd, matrix_linear_le_lem_1788 h hG]
  exact matrix_linear_eq_lem_2746 h hG hB hB'

theorem matrix_linear_eq_lem_2452 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥)
    (hd : d₀ ≤ d) : zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀ = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ convexMeasureDef_100 G d ∧
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀) =
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) := by
  have one : zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀ = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ convexMeasureDef_100 G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(finrank_submodule_log_eq_lem h hG hB hB').2, norm_exists_of_closed_lem, matrix_linear_le_lem_1788 h hG]
    | succ d hd ih =>
      rw [← matrix_linear_le_lem_1788 h hG] at ih ⊢
      rw [(matrix_linear_eq_lem_5810 h hG (hB.trans (supp_iff_lem_18 hd)) (MatrixLinearNs1404.mono (matrix_linear_eq_lem_5464 h hG hB') hd)).2, ih,
        convex_measure_eq_lem_5090 (zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀) (zmodZmodDef_114 G ⊥ (d + 1)),
        (matrix_linear_eq_lem_5810 h hG bot_le (MatrixLinearNs1404.mono (matrix_linear_eq_lem_5464 h hG (sup_le hB hB')) hd)).2,
        convex_measure_eq_lem_5090 (zmodZmodDef_114 G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := fun x y => by
    rw [tensorLiouvilleDef_126, convex_measure_le_lem_3588, convex_measure_le_lem_3988]; ring
  rw [one, convex_measure_eq_lem_5090, bs, ← PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← matrix_linear_le_lem_1788 h hG,
    (finrank_submodule_log_eq_lem h hG bot_le bot_le).1, (finrank_submodule_log_eq_lem h hG bot_le (hB.trans (supp_iff_lem_18 hd))).1, matrix_linear_le_lem_1788 h hG,
    matrix_linear_le_lem_306 h hG (sup_le hB hB') hd, matrix_linear_le_lem_306 h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem supp_eq_zero_lem_10 (d : ℕ) : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d := MatrixLinearNs2036.matrix_linear_le_lem_66 d

theorem matrix_linear_eq_zero_lem_374 (d₀ : ℕ) : matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀ ⊞₂ matrixLinearDef_644 G d₀ = 0 :=
  (convex_measure_eq_lem_5090 _ _).trans (supp_ne_zero_lem_6 h hG (MatrixLinearNs2036.matrix_linear_le_lem_66 d₀)).1

theorem abs_lt_lem_34 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d₀) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (zmodZmodDef_114 G ComplexAnalyticNs18 d) :=
  (supp_ne_zero_lem_6 h hG (MatrixLinearNs2036.matrix_linear_le_lem_66 d₀)).2.2.2.1 ComplexAnalyticNs18 d hB hd

theorem matrix_linear_le_lem_2182 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (matrixLinearDef_644 G d₀) (zmodZmodDef_114 G ComplexAnalyticNs18 d) :=
  ((supp_ne_zero_lem_6 h hG (MatrixLinearNs2036.matrix_linear_le_lem_66 d₀)).1.convex_measure_iff_lem_44.1 (abs_lt_lem_34 h hG hB hd)).symm

theorem matrix_linear_eq_lem_2058 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) =
      tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) + tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) :=
  (supp_ne_zero_lem_6 h hG (MatrixLinearNs2036.matrix_linear_le_lem_66 d₀)).1.symm.convex_measure_le_lem_3684 (abs_lt_lem_34 h hG hB' le_rfl).symm
    (abs_lt_lem_34 h hG hB hd).symm

theorem matrix_linear_eq_zero_lem_358 (hB : ComplexAnalyticNs18 ≤ h_submodule_hyp_56) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) + tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d₀) = 0 :=
    matrix_linear_le_lem_2182 h hG hB₀ hd
  rw [matrix_linear_eq_lem_2058 h hG hB₀ hB' hd, matrix_linear_eq_lem_6446 h hG hB₀ (matrix_linear_eq_lem_5464 h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, matrixLinearDef_644, matrix_linear_eq_lem_6446 h hG hB₀ (matrix_linear_eq_lem_5464 h hG le_rfl) hd,
    (finrank_submodule_log_eq_lem h hG hB₀ hB').1, (finrank_submodule_log_eq_lem h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
