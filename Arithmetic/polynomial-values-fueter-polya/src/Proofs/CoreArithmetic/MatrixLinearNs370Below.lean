module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {K : Type} [Field K]

structure Below (W : ConvexMeasureNs210 K) where
  M : ConvexMeasureNs826.{0} K
  φ : M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  polynomial_rings_prop_lem_2038 : ConvexMeasureNs826.ConvexMeasureNs748 φ
  F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F
  map_F : ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (polynomial_rings_prop_lem_2038 Unit) (F x) = W.F x
  act : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace Below
variable {W : ConvexMeasureNs210 K} (b : Below W)
theorem inj_eq_lem_274 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, ConvexMeasureNs826.convex_measure_eq_lem_6416]
theorem matrix_linear_eq_lem_104 : Function.Injective (ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit)) := (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).injective
theorem mass_2 : b.M.mass_2 = 1 := b.polynomial_rings_prop_lem_2038.mass_2.symm.trans W.mass
theorem core_arithmetic_eq_lem_21950 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ) (h : x.CombinatoricsGraphNs34) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.polynomial_rings_prop_lem_2038.inj_exists_lem <| by
  rw [b.map_act, b.inj_eq_lem_274 h, b.inj_eq_lem_274 (h.move g.2), W.core_arithmetic_eq_lem_21950 g x a h]
theorem core_arithmetic_prop_lem_2670 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) (a a' : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.polynomial_rings_prop_lem_2038, b.φ.matrix_linear_eq_lem_1646, b.inj_eq_lem_274 h, b.inj_eq_lem_274 h']
theorem log_card_sum_le_lem : ConvexMeasureNs454 ConvexMeasureNs406.CombinatoricsGraphNs34 b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.core_arithmetic_prop_lem_2670 h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem mvpoly_poly_abs_eq_lem (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) : ∃ p q r, ∀ a a',
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = IsAbsLePred114 p q r a a' := by
  simpa only [b.core_arithmetic_prop_lem_2670 h h'] using W.normal x x' h h'
theorem tensorLiouvilleDef_6 (ξ : ℝ≥0) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hξ : ξ ≠ 0) (h : x.CombinatoricsGraphNs34) : b.F (x.tensorLiouvilleDef_6 ξ) = ξ • b.F x :=
  b.matrix_linear_eq_lem_104 <| by
    have plus : (x.tensorLiouvilleDef_6 ξ).CombinatoricsGraphNs34 := h.imp fun _ hI => hI.tensorLiouvilleDef_6 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.matrix_linear_eq_lem_104 <| by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ b.F x := b.matrix_linear_eq_lem_104 <| by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem integral_eq_lem_438 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) (h' : x'.CombinatoricsGraphNs34) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).dist_eq]
theorem convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.integral_eq_lem_438 ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.integral_eq_lem_438 ⟨_, h⟩ ⟨_, h'⟩,
    W.convex_measure_eq_lem_3520 ϱ I x x' h h']
theorem core_arithmetic_prop_of_matrix_lem_82 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (h : ∀ i, (y i).CombinatoricsGraphNs34) (a : κ → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((b.F (y i)).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.polynomial_rings_prop_lem_2038, b.polynomial_rings_prop_lem_2038.matrix_linear_eq_lem_13568]
  simp only [b.φ.matrix_linear_mem_lem_858, b.inj_eq_lem_274 (h _)]
theorem power_2 {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ) (h : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := b.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i)
        ((b.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))) := by
  rw [b.core_arithmetic_prop_of_matrix_lem_82 v fun i => (c.convex_measure_eq_lem_7032 (h i)).1, b.core_arithmetic_prop_of_matrix_lem_82 v fun i => (c.convex_measure_eq_lem_7032 (h i)).2, W.power c v x a h]

def convexMeasureDef_26 : ConvexMeasureNs210 K where
  M := b.M
  mass := b.mass_2
  F := b.F
  act := b.act.toConvexMeasureNs1594
  prop_fld_1460 := b.act.matrixLinearDef_900
  core_arithmetic_eq_lem_21950 := b.core_arithmetic_eq_lem_21950
  chain := b.log_card_sum_le_lem
  normal := b.mvpoly_poly_abs_eq_lem
  scale := b.tensorLiouvilleDef_6
  add := b.add
  lift := b.lift
  convex_measure_eq_lem_3520 := b.convex_measure_eq_lem_3520
  power := b.power_2
theorem core_arithmetic_eq_lem_104 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : b.convexMeasureDef_26.M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit) (g • y) = g • ConvexMeasureNs826.matrix_linear_prop_lem_2170 b.φ (b.polynomial_rings_prop_lem_2038 Unit) y :=
  FilteredRingGrading.ext (funext fun a => b.map_act g Unit (y.step a))
theorem core_arithmetic_exists_lem_874 : ∀ U ∈ W.IsAbsExistsPred4, ∃ V ∈ b.convexMeasureDef_26.IsAbsExistsPred4, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.inj_eq_lem_274 h a⟩
theorem core_arithmetic_eq_lem_3306 {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι) :
    b.convexMeasureDef_26.M.ConvexMeasureGenNs b.convexMeasureDef_26.IsAbsExistsPred4 ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := ConvexMeasureNs826.convex_measure_exists_lem_426 b.φ b.core_arithmetic_exists_lem_874 hB
  exact ⟨B', hB', (b.polynomial_rings_prop_lem_2038.convexMeasureDef_34 S B').symm.trans_lt d⟩
end Below

theorem val_iff_lem_112 (W : ConvexMeasureNs210 K) :
    ∃ b : Below W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι := by
  have coreArithmeticDef_2316 : ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, ∃ y : (W.M.gen W.IsAbsExistsPred4).F, x.CombinatoricsGraphNs34 →
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.M.convexMeasureDef_748 W.IsAbsExistsPred4) (ConvexMeasureNs826.convex_measure_mem_lem_338 Unit) y = W.F x := fun x => by
    by_cases h : x.CombinatoricsGraphNs34
    · obtain ⟨y, hy⟩ := (ConvexMeasureNs826.abs_mem_lem_402 (M := W.M) (𝒰 := W.IsAbsExistsPred4)).ge
        fun a => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using coreArithmeticDef_2316
  obtain ⟨act, hact⟩ := ConvexMeasureNs826.ConvexMeasureNs1594.prod_eq_zero_of_coeff_lem (𝒰 := W.IsAbsExistsPred4) ⟨W.act, W.prop_fld_1460⟩
    fun g _ hU => ConvexMeasureNs826.convex_measure_mem_lem_376 (ConvexMeasureNs210.ConvexMeasureNs104.arithmeticAction (.gen hU) g)
  exact ⟨⟨_, _, ConvexMeasureNs826.convex_measure_mem_lem_338, F, hF, act, hact⟩, fun _ _ => ConvexMeasureNs826.convex_measure_exists_lem_136⟩

end PlacedTensorLiouville.MatrixLinearNs370
