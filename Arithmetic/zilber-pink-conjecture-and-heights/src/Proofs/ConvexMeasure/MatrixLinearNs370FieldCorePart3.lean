module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart53
import Proofs.CoreArithmetic.MatrixLinearNs370BelowPart2
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (val_iff_lem_112 convex_measure_eq_lem_3392)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.ConvexMeasureNs210.IsDense
export _root_.PlacedTensorLiouville.ConvexMeasureNs210.IsDense (dense)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.ConvexMeasureNs210.IsDense
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

structure Core {K : Type} [Field K] (W : ConvexMeasureNs210 K) where
  W' : ConvexMeasureNs210 K
  dense : W'.IsDense
  φ : W'.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  matrixLinearDef_900 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (φ.app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι
  F : ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (matrixLinearDef_900 Unit) (W'.F x) = W.F x
  g : ∀ (g : convexMeasureDef_312) (y : W'.M.F), ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (matrixLinearDef_900 Unit) (g • y) = g • ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (matrixLinearDef_900 Unit) y
attribute [instance] Core.dense

theorem convex_measure_eq_lem_3720 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : ConvexMeasureNs210 K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := val_iff_lem_112 W
  exact ⟨⟨b.convexMeasureDef_26, ⟨fun ι _ => b.core_arithmetic_eq_lem_3306 fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.polynomial_rings_prop_lem_2038,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.core_arithmetic_eq_lem_104⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {Γ : Type}
def convexMeasureDef_4 (y : c.W'.M.F) : W.M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 c.φ (c.matrixLinearDef_900 Unit) y
theorem convex_measure_eq_lem_1636 : Isometry c.convexMeasureDef_4 := ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _
theorem convex_measure_eq_lem_510 (x y : c.W'.M.F) : c.convexMeasureDef_4 (x ⊞₂ y) = c.convexMeasureDef_4 x ⊞₂ c.convexMeasureDef_4 y := ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y
theorem convex_measure_eq_zero_lem_566 (t : ℝ≥0) (x : c.W'.M.F) : c.convexMeasureDef_4 (t • x) = t • c.convexMeasureDef_4 x := ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ t x
theorem convex_measure_eq_zero_lem_332 : c.convexMeasureDef_4 0 = 0 := ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _
theorem convex_measure_eq_lem_6734 (x y : c.W'.M.F) : tensorLiouvilleDef_126 (c.convexMeasureDef_4 x) (c.convexMeasureDef_4 y) = tensorLiouvilleDef_126 x y ∧ norm_integral_eq_of_measurable_lem (c.convexMeasureDef_4 x) = norm_integral_eq_of_measurable_lem x :=
  ⟨ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ x y, by simpa [norm_integral_eq_of_measurable_lem, c.convex_measure_eq_zero_lem_332] using c.convex_measure_eq_lem_1636.dist_eq x 0⟩
theorem convex_measure_eq_lem_6380 (x : c.W'.M.F) : (c.convexMeasureDef_4 x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 ∧ (c.convexMeasureDef_4 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem :=
  ⟨ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ x, ConvexMeasureNs826.convex_measure_iff_lem_26 _ _ x⟩
theorem convex_measure_eq_lem_3386 (g : convexMeasureDef_312) (x : c.W'.M.F) : c.convexMeasureDef_4 (g • x) = g • c.convexMeasureDef_4 x := c.g g x
theorem convex_measure_eq_lem_3000 (A : ℝ≥0) (x : c.W'.M.F) : c.convexMeasureDef_4 (x.convex_measure_le_lem_8 A) = (c.convexMeasureDef_4 x).convex_measure_le_lem_8 A :=
  ConvexMeasureNs826.convex_measure_eq_lem_4680 _ _ A x
theorem convex_measure_iff_lem_276 {Z : towerBound → Γ} (h : Loc Z) : c.convexMeasureDef_4 (IsMvpolyPolyIdealEqZeroPred12 c.W' Z) = IsMvpolyPolyIdealEqZeroPred12 W Z := c.F _ (convex_measure_eq_lem_3392 h)
theorem convex_measure_iff_lem_302 (y : W.M.F) : y ∈ Set.range c.convexMeasureDef_4 ↔ IsConvexMeasureMemPred12 W y := by
  refine ⟨?_, fun h => ConvexMeasureNs826.convex_measure_eq_lem_1350 c.φ (c.matrixLinearDef_900 Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem convex_measure_iff_lem_258 (Z : towerBound → Γ) (x : c.W'.M.F) : ConvexMeasureConeNs2 Z (c.convexMeasureDef_4 x) ↔ ConvexMeasureConeNs2 Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.convex_measure_eq_lem_3386, c.convex_measure_eq_lem_1636.injective.eq_iff]
private theorem prime_iff_lem_38 (x y : c.W'.M.F) : dist (c.convexMeasureDef_4 x) (c.convexMeasureDef_4 y) = dist x y :=
  c.convex_measure_eq_lem_1636.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W)
private theorem convex_measure_iff_lem_50 {Γ : Type} {Z : towerBound → Γ} {y : W.M.F} :
    IsConvexMeasureEqPred234 W Z y ↔ ∃ x, IsConvexMeasureEqPred234 c.W' Z x ∧ c.convexMeasureDef_4 x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.convex_measure_iff_lem_302 _).2 hX
    exact ⟨x, ⟨fun t => by simp [ConvexMeasureNs210.IsDense.dense], (c.convex_measure_iff_lem_258 Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.convex_measure_iff_lem_302 _).1 ⟨x, rfl⟩, (c.convex_measure_iff_lem_258 Z x).2 hx⟩
private def convexMeasureDef_490 [NeZero p] {n η Λ} (𝒥 : ConvexMeasureNs280 c.W' n η Λ) : ConvexMeasureNs280 W n η Λ where
  comb E a := c.convexMeasureDef_4 (𝒥.comb E a)
  combinatorics_graph_eq_lem_6112 E a b h := by rw [𝒥.combinatorics_graph_eq_lem_6112 E a b h, c.convex_measure_eq_lem_510]
  convex_measure_eq_of_zmod_lem_578 E t a h := by rw [𝒥.convex_measure_eq_of_zmod_lem_578 E t a h, c.convex_measure_eq_zero_lem_566]
  gram E a b h := by rw [(c.convex_measure_eq_lem_6734 _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  zmod_eq_lem_226 E a g h := by rw [← c.convex_measure_eq_lem_3386, 𝒥.zmod_eq_lem_226 E a g h]
  matrix_linear_prop_of_submodule_lem_4 E E' a h h' hd := by rw [𝒥.matrix_linear_prop_of_submodule_lem_4 E E' a h h' hd]
  wittSubspaceDef_454 E a α γ β χ i coeff_ne_zero_of_val_lem h hl := by rw [𝒥.wittSubspaceDef_454 E a α γ β χ i coeff_ne_zero_of_val_lem h hl]
  zmod_fld_2 E Z κ a ϱ h IsConvexMeasureExistsPred82 h_lt_hyp_82 := by
    rw [← c.convex_measure_iff_lem_276 IsConvexMeasureExistsPred82.2.1, ← c.convex_measure_eq_zero_lem_566, ← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510,
      𝒥.zmod_fld_2 E Z κ a ϱ h IsConvexMeasureExistsPred82 h_lt_hyp_82]
  mass E a h := by rw [← c.convex_measure_iff_lem_276 h.1, (c.convex_measure_eq_lem_6734 _ _).1, 𝒥.mass E a h]
  zmod_fld_4 E Z a h IsConvexMeasureExistsPred82 := by rw [← c.convex_measure_iff_lem_276 (h.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.2.1), (c.convex_measure_eq_lem_6734 _ _).1, 𝒥.zmod_fld_4 E Z a h IsConvexMeasureExistsPred82]
  matrix_linear_mem_lem_128 E a _ := (c.convex_measure_iff_lem_302 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h IsConvexMeasureExistsPred82 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.convex_measure_iff_lem_50.1 hy
    obtain ⟨x', hx', rfl⟩ := c.convex_measure_iff_lem_50.1 hy'
    rw [← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510, c.prime_iff_lem_38, c.prime_iff_lem_38, c.prime_iff_lem_38,
      𝒥.prod E Z a b x x' h IsConvexMeasureExistsPred82 hx hx']
  pos E Z a y h IsConvexMeasureExistsPred82 hy := by
    obtain ⟨x, hx, rfl⟩ := c.convex_measure_iff_lem_50.1 hy
    rw [(c.convex_measure_eq_lem_6734 _ _).1]
    exact 𝒥.pos E Z a x h IsConvexMeasureExistsPred82 hx
  moment E a k h := by
    rw [(c.convex_measure_eq_lem_6380 _).1, (c.convex_measure_eq_lem_6734 _ 0).2]
    exact 𝒥.moment E a k h
  coprime_prod_exists_lem E E' a ϱ h h' h_lt_hyp_82 := by
    rw [c.prime_iff_lem_38]
    exact 𝒥.coprime_prod_exists_lem E E' a ϱ h h' h_lt_hyp_82
  mean E a h := by rw [(c.convex_measure_eq_lem_6380 _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem convex_measure_eq_lem_1000 [NeZero p] {n η Λ} (𝒥 : ConvexMeasureNs280 c.W' n η Λ) (l j E₁ E₂ s) :
    (c.convexMeasureDef_490 𝒥).MatrixLinearNs1182 l j E₁ E₂ s = c.convexMeasureDef_4 (𝒥.MatrixLinearNs1182 l j E₁ E₂ s) := rfl
theorem zmod_eq_lem_188 [NeZero p] {n η Λ} (𝒥 : ConvexMeasureNs280 c.W' n η Λ) (h : 𝒥.IsCardZmodLePred) :
    ∃ h_step_hyp_55064 : ConvexMeasureNs280 W n η Λ, h_step_hyp_55064.IsCardZmodLePred ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) a, h_step_hyp_55064.comb E a = c.convexMeasureDef_4 (𝒥.comb E a) := by
  refine ⟨c.convexMeasureDef_490 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, convexMeasureDef_844 p (N.map (linear_recurrence_le_lem p)) (fun v => c.convexMeasureDef_4 (z v)) (linear_recurrence_le_lem p s) =
      c.convexMeasureDef_4 (convexMeasureDef_844 p (N.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s)) := (convex_measure_prop_lem_1358 p _ · _ c.φ (c.matrixLinearDef_900 Unit))
  simp only [convex_measure_eq_lem_1000, ← c.convex_measure_eq_zero_lem_566, hh, c.prime_iff_lem_38]
  exact ⟨(c.convex_measure_eq_lem_6734 _ 0).2 ▸ h₁, h₂⟩
end Core

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
