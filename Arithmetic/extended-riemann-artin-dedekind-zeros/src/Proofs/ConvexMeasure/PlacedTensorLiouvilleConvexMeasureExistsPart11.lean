module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearExpansionPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart9
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1758
theorem convex_measure_exists_lem_148 (S : Set (ConvexMeasureNs1758 Λ M)) : ∃ b, IsLUB S b := CoreArithmeticNs976.core_arithmetic_exists_lem_18 S
instance : SupSet (ConvexMeasureNs1758 Λ M) := ⟨fun S => (convex_measure_exists_lem_148 S).choose⟩
instance : CompleteLattice (ConvexMeasureNs1758 Λ M) := completeLatticeOfSup _ fun S => (convex_measure_exists_lem_148 S).choose_spec
theorem core_arithmetic_eq_lem_23258 (x y : ConvexMeasureNs1758 Λ M) : artinGaloisDef_56 (x ⊔ y) + artinGaloisDef_56 (x ⊓ y) = artinGaloisDef_56 x + artinGaloisDef_56 y :=
  CoreArithmeticNs976.core_arithmetic_eq_lem_23258 isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem core_arithmetic_le_lem_5270 : StrictMono (artinGaloisDef_56 : ConvexMeasureNs1758 Λ M → ℝ) := CoreArithmeticNs976.core_arithmetic_le_lem_5270
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendsto_exists_of_mono_lem_8 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => artinGaloisDef_56 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => artinGaloisDef_56 (a n)) atTop (𝓝 (artinGaloisDef_56 b)) := CoreArithmeticNs976.tendsto_exists_of_mono_lem_8 a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendsto_exists_lem_46 (a : ℕ → ConvexMeasureNs1758 Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => artinGaloisDef_56 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => artinGaloisDef_56 (a n)) atTop (𝓝 (artinGaloisDef_56 b)) := CoreArithmeticNs976.tendsto_exists_lem_46 a h
private theorem convex_measure_eq_zero_lem_410 (s : OnePoint K) : (⊥ : ConvexMeasureNs1758 Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (ConvexMeasureNs1758 Λ M) _ _ ⟨fun _ => ⊥, CoreArithmeticNs976.core_arithmetic_eq_lem_2798 ⊥⟩ s) bot_le
theorem core_arithmetic_eq_zero_lem_786 : artinGaloisDef_56 (⊥ : ConvexMeasureNs1758 Λ M) = 0 :=
  (congrArg ConvexMeasureNs826.matrixLinearDef_900 (convex_measure_eq_zero_lem_410 _)).trans (CoreArithmeticExtendNs4.val_bot (L := M.Sub Unit))
instance : CoreArithmeticExtendNs4 (ConvexMeasureNs1758 Λ M) where
  val := artinGaloisDef_56
  matrix_linear_exists_of_matrix_lem_30 := core_arithmetic_eq_lem_23258
  strict := core_arithmetic_le_lem_5270
  up := tendsto_exists_of_mono_lem_8
  down := tendsto_exists_lem_46
  val_bot := core_arithmetic_eq_zero_lem_786

theorem core_arithmetic_eq_lem_11058 (s : OnePoint K) (x : ConvexMeasureNs1758 Λ M) : val (x.1 s) = val x := CoreArithmeticNs976.core_arithmetic_eq_lem_11058 x s
theorem convex_measure_eq_lem_468 (s : OnePoint K) : (⊤ : ConvexMeasureNs1758 Λ M).1 s = ⊤ :=
  le_antisymm le_top (@le_top (ConvexMeasureNs1758 Λ M) _ _ ⟨fun _ => ⊤, CoreArithmeticNs976.core_arithmetic_eq_lem_2798 ⊤⟩ s)
theorem convex_measure_eq_lem_3132 (s : OnePoint K) : (⊥ : ConvexMeasureNs1758 Λ M).1 s = ⊥ := convex_measure_eq_zero_lem_410 s
theorem sum_mem_lem_2074 : mass_2 (ConvexMeasureNs1758 Λ M) = M.mass_2 := congrArg ConvexMeasureNs826.matrixLinearDef_900 (convex_measure_eq_lem_468 OnePoint.infty)
def ev (s : OnePoint K) : ConvexMeasureNs1758 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_eq_lem_8 (x y : ConvexMeasureNs1758 Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  CoreArithmeticNs976.tendsto_eq_lem_286 (CoreArithmeticNs976.tendsto_eq_lem_638 isGLB_pair)
theorem convex_measure_iff_lem_326 (x y : ConvexMeasureNs1758 Λ M) (ε : ℝ) : ConvexMeasureNs2062.convexMeasureDef_34 x y ≤ ε ↔ ∀ s, ConvexMeasureNs2062.convexMeasureDef_34 (x.1 s) (y.1 s) ≤ ε :=
  by
  have e s : ConvexMeasureNs2062.convexMeasureDef_34 (x.1 s) (y.1 s) = val x + val y - 2 * val (x.1 s ⊓ y.1 s) := by
    rw [ConvexMeasureNs2062.core_arithmetic_eq_lem_2424, core_arithmetic_eq_lem_11058, core_arithmetic_eq_lem_11058]
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  simp only [ConvexMeasureNs2062.core_arithmetic_eq_lem_2424 x, e]
  refine ⟨fun h s => ?_, fun h => le_of_tendsto (((tendsto_eq_lem_8 x y).const_mul 2).const_sub _) (.of_forall h)⟩
  have := ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))
  rw [core_arithmetic_eq_lem_11058] at this
  linarith
theorem convex_measure_eq_lem_2384 (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : val (gen Λ f 𝔟 h) = 𝔟.artinGaloisDef_56 :=
  CoreArithmeticNs976.core_arithmetic_eq_lem_20372 (Λ := Λ) 𝔟 f OnePoint.infty
theorem convex_measure_eq_lem_492 (f : ℕ) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    gen Λ f (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) (h.convex_measure_prop_lem_8 h') = gen Λ f 𝔟 h ⊓ gen Λ f h_step_hyp_22880 h' :=
  (CoreArithmeticNs976.core_arithmetic_prop_of_tendsto_lem_22 (x := gen Λ f 𝔟 h) (y := gen Λ f h_step_hyp_22880 h') (m := gen Λ f _ (h.convex_measure_prop_lem_8 h'))
    (CoreArithmeticNs976.tendsto_eq_lem_22 h h' f)).unique isGLB_pair
theorem convex_measure_eq_lem_4150 (f : ℕ) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    gen Λ f (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880) (h.core_arithmetic_eq_lem_224 h') = gen Λ f 𝔟 h ⊔ gen Λ f h_step_hyp_22880 h' :=
  (CoreArithmeticNs976.core_arithmetic_prop_of_tendsto_lem_4 (x := gen Λ f 𝔟 h) (y := gen Λ f h_step_hyp_22880 h') (j := gen Λ f _ (h.core_arithmetic_eq_lem_224 h'))
    (CoreArithmeticNs976.tendsto_eq_lem_140 h h' f)).unique isLUB_pair
set_option linter.unusedSectionVars false in
theorem inj_eq_lem_528 (f : ℕ) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.combinatorics_graph_eq_lem_660 Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (CoreArithmeticNs976.core_arithmetic_exists_lem_958 𝔟 f)
set_option linter.unusedSectionVars false in
theorem core_arithmetic_eq_lem_2798 (S : M.Sub Unit) : IsConvexMeasureExistsPred124 Λ fun _ => S := CoreArithmeticNs976.core_arithmetic_eq_lem_2798 S
def IsAbelianHeightsLePred24 (Λ : ConvexMeasureNs412 K) (S : M.Sub Unit) : ConvexMeasureNs1758 Λ M := ⟨_, core_arithmetic_eq_lem_2798 S⟩
theorem convex_measure_eq_lem_7218 (S T : M.Sub Unit) : IsAbelianHeightsLePred24 Λ (S ⊓ T) = IsAbelianHeightsLePred24 Λ S ⊓ IsAbelianHeightsLePred24 Λ T :=
  (CoreArithmeticNs976.core_arithmetic_prop_of_tendsto_lem_22 (x := IsAbelianHeightsLePred24 Λ S) (y := IsAbelianHeightsLePred24 Λ T) (m := IsAbelianHeightsLePred24 Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_548 _).symm)).unique isGLB_pair
theorem convex_measure_eq_lem_870 (S T : M.Sub Unit) : IsAbelianHeightsLePred24 Λ (S ⊔ T) = IsAbelianHeightsLePred24 Λ S ⊔ IsAbelianHeightsLePred24 Λ T :=
  (CoreArithmeticNs976.core_arithmetic_prop_of_tendsto_lem_4 (x := IsAbelianHeightsLePred24 Λ S) (y := IsAbelianHeightsLePred24 Λ T) (j := IsAbelianHeightsLePred24 Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_548 _).symm)).unique isLUB_pair
theorem convex_measure_eq_lem_700 : IsAbelianHeightsLePred24 Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ => le_top
theorem convex_measure_eq_lem_7616 : IsAbelianHeightsLePred24 Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ => bot_le) bot_le
def convexMeasureDef_782 (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) : BoundedLatticeHom (M.Sub Unit) (ConvexMeasureNs1758 Λ M) where
  toFun := IsAbelianHeightsLePred24 Λ
  map_sup' := convex_measure_eq_lem_870
  map_inf' := convex_measure_eq_lem_7218
  map_top' := convex_measure_eq_lem_700
  map_bot' := convex_measure_eq_lem_7616

theorem core_arithmetic_le_of_tendsto_lem_10 {x y : ConvexMeasureNs1758 Λ M} (h : Tendsto (fun s => ConvexMeasureNs2062.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := CoreArithmeticNs976.core_arithmetic_le_of_tendsto_lem_10 h fun _ => le_rfl
theorem mvpoly_poly_eq_zero_lem_108 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ConvexMeasureNs1758 Λ M, ∀ᶠ s in cofinite, ConvexMeasureNs2062.convexMeasureDef_34 (c.1 s) (g s) ≤ ε) :
    ∃ c : ConvexMeasureNs1758 Λ M, Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 (c.1 s) (g s)) cofinite (𝓝 0) :=
  CoreArithmeticNs976.mvpoly_poly_eq_zero_lem_108 h
theorem convex_measure_exists_lem_326 (x y : ConvexMeasureNs1758 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ConvexMeasureNs2062.convexMeasureDef_34 x (gen Λ f 𝔞 ha) ≤ ε ∧ ConvexMeasureNs2062.convexMeasureDef_34 y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := CoreArithmeticNs976.core_arithmetic_exists_lem_706 x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (convex_measure_iff_lem_326 _ _ _).2 ha.2, (convex_measure_iff_lem_326 _ _ _).2 hb.2⟩

end ConvexMeasureNs1758
end ConvexMeasureNs2026
end PlacedTensorLiouville
