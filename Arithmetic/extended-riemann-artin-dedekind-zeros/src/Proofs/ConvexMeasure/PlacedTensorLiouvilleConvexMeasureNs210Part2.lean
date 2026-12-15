module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.MatrixLinear.PlacedTensorLiouvilleClosed2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart88
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1040DisjointExists38Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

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
theorem convex_measure_eq_lem_2926 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) (a : ℝ) : (A.matrix_linear_eq_lem_120 g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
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
theorem convex_measure_eq_lem_1200 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) (c : ℝ) : A.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 c) = (A.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 c :=
  FilteredRingGrading.ext rfl
theorem convex_measure_eq_lem_6816 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) : (A.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by
  unfold matrix_linear_eq_lem_120 ConvexMeasureNs826.matrix_linear_prop_lem_2170; exact FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ y
theorem convex_measure_eq_lem_6266 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) : tensorLiouvilleDef_126 (A.matrix_linear_eq_lem_120 g y) (A.matrix_linear_eq_lem_120 g z) = tensorLiouvilleDef_126 y z :=
  ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ y z
def IsAbsExistsPred4 : Set (A.M.Sub Unit) := {U | ∃ x a, ConvexMeasureNs406.CombinatoricsGraphNs34 x ∧ U = (A.F x).step a}
def ConvexMeasureNs104 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := CoreArithmeticNs170.ConvexMeasureNs104 A.IsAbsExistsPred4 ι S
theorem integral_ne_zero_lem_4 : A.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 := (ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).1
theorem convex_measure_mem_lem_316 : ⊤ ∈ A.IsAbsExistsPred4 :=
  ⟨_, 0, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, by simp [A.integral_ne_zero_lem_4, FilteredRingGrading.convex_measure_ne_zero_lem_168]⟩
theorem convex_measure_mem_lem_250 : ⊥ ∈ A.IsAbsExistsPred4 :=
  ⟨_, 1, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, by simp [A.integral_ne_zero_lem_4, FilteredRingGrading.convex_measure_ne_zero_lem_168]⟩
private theorem convex_measure_prop_lem_662 {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toCoreArithmeticNs170.Hom A.M.toCoreArithmeticNs170)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]; exact .bot _
  | inf _ _ a b => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646]; exact a.inf b
  | sup _ _ a b => rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716]; exact a.sup b
  | map t _ a => rw [CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674]; exact a.map t
  | comap t _ a => rw [CoreArithmeticNs170.Hom.matrix_fld_26]; exact a.comap t
theorem ConvexMeasureNs104.arithmeticAction {A : ConvexMeasureNs210 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    A.ConvexMeasureNs104 ((A.act.hom g).app ι S) :=
  convex_measure_prop_lem_662 A (𝒰 := A.IsAbsExistsPred4) (𝒰' := A.IsAbsExistsPred4) _
    (fun _ ⟨x, a, hx, e⟩ => ⟨_, a, hx.move g.2, by rw [e]; exact A.core_arithmetic_eq_lem_21950 g x a hx⟩) h
private abbrev CoreArithmeticCopyNs (I : Finset CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) ι S
private theorem CoreArithmeticCopyNs.mono {A : ConvexMeasureNs210 K} {I J : Finset CombinatoricsGraphNs16} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.CoreArithmeticCopyNs I S) (le : I ⊆ J) : A.CoreArithmeticCopyNs J S :=
  convex_measure_prop_lem_662 A (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) (𝒰' := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F J) (CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _)
     (fun _ ⟨x, a, hx, hxI, e⟩ => ⟨x, a, hx, hxI.convex_measure_eq_lem_60 le, e⟩) h
private theorem ConvexMeasureNs104.convex_measure_exists_lem_58 {A : ConvexMeasureNs210 K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    ∃ I, A.CoreArithmeticCopyNs I S := by
  unfold ConvexMeasureNs104 at h
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, CoreArithmeticNs170.ConvexMeasureNs104.inf (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a; obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, CoreArithmeticNs170.ConvexMeasureNs104.sup (a.mono Finset.subset_union_left) (b.mono Finset.subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, CoreArithmeticNs170.ConvexMeasureNs104.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a; exact ⟨I, CoreArithmeticNs170.ConvexMeasureNs104.comap t a⟩
theorem convex_measure_eq_zero_lem_364 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (A.F x).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (A.F x) = x.norm :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.1 x h).imp_right And.left
theorem convex_measure_eq_lem_6322 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 ((A.F x).step b) = IsAbsLePred54 x.norm b :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.1 x h).2.2.1 b
theorem convex_measure_eq_lem_3688 {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    tensorLiouvilleDef_126 (A.F x) (A.F x') = ConvexMeasureNs406.integralDef_18 I x x' :=
  ((ConvexMeasureNs454.core_arithmetic_eq_lem_24 A.mass convex_measure_eq_lem_7592 A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem convex_measure_eq_zero_of_disjoint_lem_6 {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : tensorLiouvilleDef_126 (A.F x) (A.F x') = 0 := by
  have e := congrArg (norm_integral_eq_of_measurable_lem · ^ 2) (A.add I I' x x' h h' hd)
  simp only [convex_measure_le_lem_3988, (A.convex_measure_eq_zero_lem_364 ⟨_, h.add h' hd⟩).2, (A.convex_measure_eq_zero_lem_364 ⟨I, h⟩).2, (A.convex_measure_eq_zero_lem_364 ⟨I', h'⟩).2,
    ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem h h' hd] at e
  linarith
theorem convex_measure_eq_lem_4324 (I : Finset CombinatoricsGraphNs16) : FilteredRingGrading.ConvexMeasureShiftNs (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) := by
  have e := A.lift 1 I _ (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)
  rw [NNReal.coe_one, ConvexMeasureNs406.disjoint_le_lem_20, A.integral_ne_zero_lem_4, one_smul] at e
  exact e.symm
theorem convex_measure_prop_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : FilteredRingGrading.WittSubspacePointsNs4 (A.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) (A.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) (A.F (x.add x')) := by
  rw [(A.convex_measure_eq_lem_4324 I).convex_measure_iff_lem_44, A.add I I' x x' h h' hd]
  have c := h.combinatorics_graph_prop_lem_1030 (ϱ := 0) (h_step_hyp_29182 := 0) le_rfl le_rfl
  rw [h.val_eq_zero_of_mvpoly_poly_lem] at c
  refine ConvexMeasureNs1122.box (A.convex_measure_eq_lem_4324 I) ?_ ?_
  · show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0
    rw [A.convex_measure_eq_lem_3688 c.2.1, A.convex_measure_eq_lem_3688 c.2.2, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I x,
      ConvexMeasureNs406.combinatorics_graph_eq_lem_488 h, add_neg_cancel]
  · show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0
    rw [A.convex_measure_eq_zero_of_disjoint_lem_6 h' c.2.1.2.1 hd.symm, A.convex_measure_eq_zero_of_disjoint_lem_6 h' c.2.2.2.1 hd.symm, add_zero]
private theorem convex_measure_eq_lem_6578 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (le : Y ≤ Y') :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ^ 2 = artinGaloisDef_934 I Y - artinGaloisDef_934 I Y' := by
  have c := ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le
  have c₁ := ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le_rfl
  have c₂ := ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 (h.trans le) le_rfl
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, A.convex_measure_eq_lem_3688 c.1, A.convex_measure_eq_lem_3688 c₁.1, A.convex_measure_eq_lem_3688 c₂.1, c.2, c₁.2, c₂.2]
  ring
private theorem convex_measure_eq_zero_lem_202 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I)
    (e : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') : tensorLiouvilleDef_126 (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := CombinatoricsGraphNs1040.disjoint_exists_lem_22 h h' e
  rw [← A.convex_measure_eq_lem_6266 k, A.convex_measure_eq_zero_lem_816 k ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h⟩, A.convex_measure_eq_zero_lem_816 k ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h'⟩, ConvexMeasureNs406.convex_measure_eq_lem_6484, ConvexMeasureNs406.convex_measure_eq_lem_6484, e]
  exact A.convex_measure_eq_zero_of_disjoint_lem_6 (ConvexMeasureNs406.convex_measure_eq_lem_6660 h) (ConvexMeasureNs406.convex_measure_eq_lem_6660 on) hd
theorem convex_measure_le_of_abs_lem {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I) :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ≤
      √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y') + √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y) := by
  have IsConvexMeasureExistsPred82 : (Y ⊓ Y').ArtinGaloisNs2186 I := le_inf h h'
  calc _ ≤ dist (A.F (ConvexMeasureNs406.F (Y ⊓ Y'))) (A.F (ConvexMeasureNs406.F Y)) +
        dist (A.F (ConvexMeasureNs406.F (Y ⊓ Y'))) (A.F (ConvexMeasureNs406.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.convex_measure_eq_lem_6578 IsConvexMeasureExistsPred82 inf_le_left, ← A.convex_measure_eq_lem_6578 IsConvexMeasureExistsPred82 inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
theorem convex_measure_eq_lem_4746 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') :
    dist (A.F (ConvexMeasureNs406.F Y)) (A.F (ConvexMeasureNs406.F Y')) ^ 2 = 2 * artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y - artinGaloisDef_934 I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.convex_measure_eq_lem_6578 h le]; ring
  · rw [inf_eq_right.2 le, dist_comm, A.convex_measure_eq_lem_6578 h' le]; ring
  · rw [abs_le_lem_16, A.convex_measure_eq_zero_lem_202 h h' e, e, (A.convex_measure_eq_zero_lem_364 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h⟩).2,
      (A.convex_measure_eq_zero_lem_364 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 h'⟩).2, (ConvexMeasureNs406.convex_measure_eq_lem_6660 h).combinatorics_graph_eq_lem,
      (ConvexMeasureNs406.convex_measure_eq_lem_6660 h').combinatorics_graph_eq_lem, (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h le_rfl).2, (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 h' le_rfl).2]
    ring
private theorem matrix_linear_eventually_of_zmod_lem (prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (IsCombinatoricsGraphIffPred16 : ∀ a, A.ConvexMeasureNs104 (y.step a)) (mean : y.integrable_integral_eq_of_tendsto_lem = 0) : ∃ g, dist y (A.matrix_linear_eq_lem_120 g y) ^ 2 = 2 * norm_integral_eq_of_measurable_lem y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.CoreArithmeticCopyNs I U.1 := fun ⟨_, a, e⟩ => by subst e; exact (IsCombinatoricsGraphIffPred16 a).convex_measure_exists_lem_58
  choose J matrix_eq_zero_lem_168 using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := CombinatoricsGraphNs1040.disjoint_exists_lem_38 (Finset.univ.sup J)
  have hy (a : ℝ) : A.CoreArithmeticCopyNs (Finset.univ.sup J) (y.step a) :=
    (matrix_eq_zero_lem_168 ⟨_, a, rfl⟩).mono (Finset.le_sup (Finset.mem_univ _))
  have zero (I : Finset CombinatoricsGraphNs16) (a : ℝ) : A.CoreArithmeticCopyNs I ((0 : A.M.F).step a) := by
    rw [← A.integral_ne_zero_lem_4]; exact .gen ⟨_, a, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, rfl⟩
  have hz' (a : ℝ) : A.CoreArithmeticCopyNs I' ((A.matrix_linear_eq_lem_120 g y).step a) :=
    A.convex_measure_prop_lem_662 (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F (Finset.univ.sup J)) (𝒰' := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ => ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]; exact A.core_arithmetic_eq_lem_21950 g x b hx⟩) (hy a)
  have := ConvexMeasureNs826.Indep.convex_measure_eq_lem_2210 (z := 0) (y' := 0) (ConvexMeasureNs808.mvpoly_poly_val_le_lem prod hd) (CoreArithmeticNs170.abs_eq_lem_342 _)
    (CoreArithmeticNs170.abs_eq_lem_342 _) A.mass hy (zero _) (zero _) hz' (by rw [mean, FilteredRingGrading.convex_measure_eq_zero_lem_854])
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.matrix_linear_eq_lem_120 g y) = norm_integral_eq_of_measurable_lem y := by rw [dist_comm, ← A.convex_measure_eq_zero_lem_490 g]; exact (A.convex_measure_eq_lem_2734 g).dist_eq y 0
  rw [e]; show norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 = _; ring
theorem prime_eq_zero_lem_10 (prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε)
    (y : A.M.F) (h : ∀ g : SchemesCurvesNs400 CombinatoricsGraphNs16, A.matrix_linear_eq_lem_120 g y = y) : y.matrix_linear_eq_lem_3254 = 0 := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have fix (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : A.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 = y.matrix_linear_eq_lem_3254 := by
    show A.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 _) = y.convex_measure_eq_lem_126 _; rw [convex_measure_eq_lem_1200, h]
  have D := FilteredRingGrading.abs_mem_lem_246 (𝒟 := {S | A.ConvexMeasureNs104 S}) (.gen A.convex_measure_mem_lem_316) (.bot _) (fun _ a _ b => a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 < 3 * ε := by
    obtain ⟨z, hz, fin, IsCombinatoricsGraphIffPred16⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.matrix_linear_eventually_of_zmod_lem (y := z.matrix_linear_eq_lem_3254) prod
      (fin.subset (Set.range_subset_iff.2 fun a => Set.mem_range_self _)) (fun a => IsCombinatoricsGraphIffPred16 _) (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm z)
    have d : dist z.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 < ε := (FilteredRingGrading.abs_le_lem_1176 hm z y).trans_lt hz
    have e := (A.convex_measure_eq_lem_2734 g).dist_eq y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254
    rw [fix] at e
    have t := dist_triangle z.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 (A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254)
    have t' := dist_triangle y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 0
    have n : norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ 2 * dist z.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 := by
      nlinarith [dist_nonneg (x := z.matrix_linear_eq_lem_3254) (y := A.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254), dist_comm y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254,
        dist_nonneg (x := z.matrix_linear_eq_lem_3254) (y := 0)]
    linarith [dist_comm y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254, (show dist z.matrix_linear_eq_lem_3254 0 = norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 from rfl),
      (show dist y.matrix_linear_eq_lem_3254 0 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 from rfl)]
  refine convex_measure_iff_lem_82.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end ConvexMeasureNs210

end PlacedTensorLiouville
