module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosed2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart43
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1040DisjointExists38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

structure ConvexMeasureNs210 (K : Type) [Field K] where
  M : ConvexMeasureNs826.{0} K
  mass : M.mass_2 = 1
  F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F
  act : CoreArithmeticNs170.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) M.toCoreArithmeticNs170
  prop_fld_1460 : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((act.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S
  core_arithmetic_eq_lem_21950 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) a, x.CombinatoricsGraphNs34 → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : ConvexMeasureNs454 ConvexMeasureNs406.CombinatoricsGraphNs34 F
  normal : ∀ x x' : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → ∃ p q r, ∀ a b,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((F x).step a ⊓ (F x').step b) = IsAbsLePred114 p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : ConvexMeasureNs406 CombinatoricsGraphNs16), ξ ≠ 0 → x.CombinatoricsGraphNs34 → F (x.tensorLiouvilleDef_6 ξ) = ξ • F x
  add : ∀ I I' (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x
  convex_measure_eq_lem_3520 : ∀ (ϱ : ℝ≥0) I (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ), (∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) →
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i)
        ((F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i)))

namespace ConvexMeasureNs210
variable {K : Type} [Field K] (A : ConvexMeasureNs210 K)
def matrix_linear_eq_lem_120 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : A.M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (A.act.hom g) (A.prop_fld_1460 g Unit) y
theorem convex_measure_eq_lem_2926 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) (a : ℝ) : (A.matrix_linear_eq_lem_120 g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem submodule_eq_lem_66 (y : A.M.F) : A.matrix_linear_eq_lem_120 1 y = y := FilteredRingGrading.ext (funext fun _ => A.act.one Unit _)
theorem submodule_eq_lem_418 (g h : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : A.matrix_linear_eq_lem_120 (g * h) y = A.matrix_linear_eq_lem_120 g (A.matrix_linear_eq_lem_120 h y) :=
  FilteredRingGrading.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) A.M.F where
  smul := A.matrix_linear_eq_lem_120
  one_smul := A.submodule_eq_lem_66
  mul_smul := A.submodule_eq_lem_418
theorem convex_measure_eq_lem_14 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : g • y = A.matrix_linear_eq_lem_120 g y := rfl
theorem convex_measure_eq_lem_2734 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : Isometry (A.matrix_linear_eq_lem_120 g) := ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _
instance : IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) A.M.F := ⟨A.convex_measure_eq_lem_2734⟩
theorem convex_measure_eq_zero_lem_816 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : A.matrix_linear_eq_lem_120 g (A.F x) = A.F (x.move g.1) :=
  FilteredRingGrading.ext (funext fun a => A.core_arithmetic_eq_lem_21950 g x a h)
theorem convex_measure_eq_zero_lem_490 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : A.matrix_linear_eq_lem_120 g 0 = 0 := ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _
theorem convex_measure_eq_lem_4974 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) : A.matrix_linear_eq_lem_120 g (y ⊞₂ z) = A.matrix_linear_eq_lem_120 g y ⊞₂ A.matrix_linear_eq_lem_120 g z :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ y z
theorem convex_measure_eq_lem_4068 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (ξ : ℝ≥0) (y : A.M.F) : A.matrix_linear_eq_lem_120 g (ξ • y) = ξ • A.matrix_linear_eq_lem_120 g y :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ ξ y
theorem convex_measure_eq_lem_1200 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) (c : ℝ) : A.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 c) = (A.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 c := rfl
theorem convex_measure_eq_lem_6816 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : (A.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, matrix_linear_eq_lem_120, ConvexMeasureNs826.convex_measure_eq_lem_1608, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem]
theorem convex_measure_eq_lem_6266 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) : tensorLiouvilleDef_126 (A.matrix_linear_eq_lem_120 g y) (A.matrix_linear_eq_lem_120 g z) = tensorLiouvilleDef_126 y z := ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ y z
def IsAbsExistsPred4 : Set (A.M.Sub Unit) := {U | ∃ x a, ConvexMeasureNs406.CombinatoricsGraphNs34 x ∧ U = (A.F x).step a}
def ConvexMeasureNs104 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := CoreArithmeticNs170.ConvexMeasureNs104 A.IsAbsExistsPred4 ι S
theorem integral_ne_zero_lem_4 : A.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 := (ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).1
theorem convex_measure_mem_lem_316 : ⊤ ∈ A.IsAbsExistsPred4 :=
  ⟨.mvpoly_poly_eq_lem_20, 0, convex_measure_eq_lem_7592.zero, by rw [A.integral_ne_zero_lem_4, FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left le_rfl]⟩
theorem convex_measure_mem_lem_250 : ⊥ ∈ A.IsAbsExistsPred4 :=
  ⟨.mvpoly_poly_eq_lem_20, 1, convex_measure_eq_lem_7592.zero, by rw [A.integral_ne_zero_lem_4, FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right one_pos.not_ge]⟩
theorem ConvexMeasureNs104.arithmeticAction {A : ConvexMeasureNs210 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    A.ConvexMeasureNs104 ((A.act.hom g).app ι S) :=
  (A.act.hom g).abs_sum_exists_of_deg_lem (𝒰 := A.IsAbsExistsPred4) (𝒱 := A.IsAbsExistsPred4)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.core_arithmetic_eq_lem_21950 g x a hx⟩) h
theorem convex_measure_eq_zero_lem_364 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (A.F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (A.F x) = x.norm :=
  have facts := (ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem convex_measure_eq_lem_6322 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 ((A.F x).step b) = IsAbsLePred54 x.norm b :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.1 x h).2.2.1 b
theorem convex_measure_eq_lem_3688 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    tensorLiouvilleDef_126 (A.F x) (A.F x') = ConvexMeasureNs406.integralDef_18 I x x' :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem convex_measure_eq_zero_of_disjoint_lem_6 {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : tensorLiouvilleDef_126 (A.F x) (A.F x') = 0 := by
  have sum := convex_measure_le_lem_3988 (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.convex_measure_eq_zero_lem_364 ⟨_, h.add h' hd⟩).2, (A.convex_measure_eq_zero_lem_364 ⟨I, h⟩).2, (A.convex_measure_eq_zero_lem_364 ⟨I', h'⟩).2,
    ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem h h' hd] at sum
  linarith
theorem convex_measure_eq_lem_4324 (I : Finset CombinatoricsGraphNs16) : FilteredRingGrading.ConvexMeasureShiftNs (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) := by
  have lift := A.lift 1 I _ (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
  rw [NNReal.coe_one, ConvexMeasureNs406.disjoint_le_lem_20, A.integral_ne_zero_lem_4, one_smul] at lift
  exact lift.symm
theorem convex_measure_prop_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : FilteredRingGrading.WittSubspacePointsNs4 (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) (A.F (x.add x')) := by
  have top : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl
  have top' : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top
  have chain := (h.combinatorics_graph_prop_lem_1030 le_rfl le_rfl).2
  rw [h.val_eq_zero_of_mvpoly_poly_lem] at chain
  have par : ConvexMeasureNs1122 (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) (A.F x) := by
    rw [ConvexMeasureNs1122, A.convex_measure_eq_lem_3688 chain.1, A.convex_measure_eq_lem_3688 chain.2, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x (.ArtinGaloisNs2422 ⊤ I), ConvexMeasureNs406.combinatorics_graph_eq_lem_488 h,
      ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x, add_neg_cancel]
  have par' : ConvexMeasureNs1122 (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) (A.F x') := by
    rw [ConvexMeasureNs1122, A.convex_measure_eq_zero_of_disjoint_lem_6 h' top hd.symm, A.convex_measure_eq_zero_of_disjoint_lem_6 h' top' hd.symm, add_zero]
  rw [(A.convex_measure_eq_lem_4324 I).convex_measure_iff_lem_44, A.add I I' x x' h h' hd]
  exact par.box (A.convex_measure_eq_lem_4324 I) par'
private theorem convex_measure_le_lem_4244 {I : Finset CombinatoricsGraphNs16} {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) : norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.F Y)) ^ 2 = artinGaloisDef_934 I Y := by
  rw [(A.convex_measure_eq_zero_lem_364 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h⟩).2, (ConvexMeasureNs406.convex_measure_eq_lem_6660 h).combinatorics_graph_eq_lem, (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le_rfl).2]
private theorem convex_measure_eq_lem_6578 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ^ 2 = artinGaloisDef_934 I Y - artinGaloisDef_934 I Y' := by
  rw [abs_le_lem_16, A.convex_measure_le_lem_4244 h, A.convex_measure_le_lem_4244 (h.trans le), A.convex_measure_eq_lem_3688 (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le).1,
    (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le).2]
  ring
private theorem convex_measure_eq_zero_lem_202 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I)
    (e : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') : tensorLiouvilleDef_126 (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := CombinatoricsGraphNs1040.disjoint_exists_lem_22 h h' e
  rw [← A.convex_measure_eq_lem_6266 g, A.convex_measure_eq_zero_lem_816 g ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h⟩, A.convex_measure_eq_zero_lem_816 g ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h'⟩, ConvexMeasureNs406.convex_measure_eq_lem_6484, ConvexMeasureNs406.convex_measure_eq_lem_6484, keep,
    A.convex_measure_eq_zero_of_disjoint_lem_6 (ConvexMeasureNs406.convex_measure_eq_lem_6660 h) (ConvexMeasureNs406.convex_measure_eq_lem_6660 on) hd]
theorem convex_measure_le_of_abs_lem {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I) :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ≤
      √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y') + √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y) := by
  rw [← A.convex_measure_eq_lem_6578 (le_inf h h') inf_le_left, ← A.convex_measure_eq_lem_6578 (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem convex_measure_eq_lem_4746 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ^ 2 = 2 * artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y - artinGaloisDef_934 I Y' := by
  rcases hc with le | ge | e
  · rw [A.convex_measure_eq_lem_6578 h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.convex_measure_eq_lem_6578 h' ge, inf_eq_right.2 ge]
    ring
  · rw [abs_le_lem_16, A.convex_measure_le_lem_4244 h, A.convex_measure_le_lem_4244 h', A.convex_measure_eq_zero_lem_202 h h' e, e]
    ring
private def CoreArithmeticCopyNs (I : Finset CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) ι S
private theorem CoreArithmeticCopyNs.mono {A : ConvexMeasureNs210 K} {I J : Finset CombinatoricsGraphNs16} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.CoreArithmeticCopyNs I S) (le : I ⊆ J) : A.CoreArithmeticCopyNs J S :=
  CoreArithmeticNs170.ConvexMeasureNs104.mono (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) (𝒱 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.convex_measure_eq_lem_60 le, e⟩) h
private theorem ConvexMeasureNs104.convex_measure_exists_lem_58 {A : ConvexMeasureNs210 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    ∃ I, A.CoreArithmeticCopyNs I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.CoreArithmeticCopyNs I S) → (∃ I, A.CoreArithmeticCopyNs I T) →
      ∃ I, A.CoreArithmeticCopyNs I S ∧ A.CoreArithmeticCopyNs I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem matrix_linear_eventually_of_zmod_lem (prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (IsCombinatoricsGraphIffPred16 : ∀ a, A.ConvexMeasureNs104 (y.step a)) (mean : y.integrable_integral_eq_of_tendsto_lem = 0) : ∃ g, dist y (A.matrix_linear_eq_lem_120 g y) ^ 2 = 2 * norm_integral_eq_of_measurable_lem y ^ 2 := by
  choose! J matrix_eq_zero_lem_168 using fun (S : A.M.Sub Unit) (hS : A.ConvexMeasureNs104 S) => hS.convex_measure_exists_lem_58
  obtain ⟨I', g, hd, -, h_step_hyp_47612, h_ne_zero_hyp_1162⟩ := CombinatoricsGraphNs1040.disjoint_exists_lem_38 (fin.toFinset.biUnion J)
  have on : ∀ a, A.CoreArithmeticCopyNs (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (matrix_eq_zero_lem_168 _ (IsCombinatoricsGraphIffPred16 a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have val_fld_6358 : ∀ a, A.CoreArithmeticCopyNs I' ((A.matrix_linear_eq_lem_120 g y).step a) := fun a =>
    (A.act.hom g).abs_sum_exists_of_deg_lem (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_step_hyp_47612 h_ne_zero_hyp_1162, e ▸ A.core_arithmetic_eq_lem_21950 g x b hx⟩) (on a)
  have zero : ∀ I a, A.CoreArithmeticCopyNs I ((0 : A.M.F).step a) := fun I a => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    exacts [CoreArithmeticNs170.ConvexMeasureNs104.top _, CoreArithmeticNs170.ConvexMeasureNs104.bot _]
  have log_eventually_lem_8 := ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) A.mass on (zero _)
    (zero _) val_fld_6358 (mean.trans FilteredRingGrading.convex_measure_eq_zero_lem_854.symm)
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, dist_comm 0, ← norm_integral_eq_of_measurable_lem, ← norm_integral_eq_of_measurable_lem, ← convex_measure_eq_zero_lem_266 (A.matrix_linear_eq_lem_120 g y), A.convex_measure_eq_lem_6266, convex_measure_eq_zero_lem_266] at log_eventually_lem_8
  exact ⟨g, log_eventually_lem_8.trans (two_mul _).symm⟩
theorem prime_eq_zero_lem_10 (prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε)
    (y : A.M.F) (h : ∀ g : SchemesCurvesNs400 CombinatoricsGraphNs16, A.matrix_linear_eq_lem_120 g y = y) : y.matrix_linear_eq_lem_3254 = 0 := by
  have mass : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 = y.matrix_linear_eq_lem_3254 := fun g => by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, A.convex_measure_eq_lem_1200, h]
  refine convex_measure_iff_lem_82.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (convex_measure_eq_zero_lem_728 _))
  obtain ⟨z, sum_ne_zero_of_abs_lem, fin, IsCombinatoricsGraphIffPred16⟩ := Metric.dense_iff.1 (FilteredRingGrading.abs_mem_lem_246 (𝒟 := {S | CoreArithmeticNs170.ConvexMeasureNs104 A.IsAbsExistsPred4 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have mvpoly_poly_val_iff_lem_2 : dist z.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ ε / 3 := (FilteredRingGrading.abs_le_lem_1176 mass z y).trans (Metric.mem_ball.1 sum_ne_zero_of_abs_lem).le
  obtain ⟨g, log_eventually_lem_8⟩ := A.matrix_linear_eventually_of_zmod_lem prod (y := z.matrix_linear_eq_lem_3254) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => IsCombinatoricsGraphIffPred16 _) (FilteredRingGrading.convex_measure_eq_zero_lem_532 mass z)
  have close : dist z.matrix_linear_eq_lem_3254 (A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) ≤ 2 * (ε / 3) := by
    have IsSumEqZeroPred6 : dist (A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) y.matrix_linear_eq_lem_3254 = dist z.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 := by rw [← (A.convex_measure_eq_lem_2734 g).dist_eq z.matrix_linear_eq_lem_3254, fix]
    linarith [dist_triangle_right z.matrix_linear_eq_lem_3254 (A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) y.matrix_linear_eq_lem_3254]
  have small : norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ dist z.matrix_linear_eq_lem_3254 (A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254)]) dist_nonneg).2
  have convex_measure_eq_lem_3096 := dist_triangle_left y.matrix_linear_eq_lem_3254 0 z.matrix_linear_eq_lem_3254
  simp only [norm_integral_eq_of_measurable_lem] at small ⊢
  linarith
end ConvexMeasureNs210

end PlacedTensorLiouville
