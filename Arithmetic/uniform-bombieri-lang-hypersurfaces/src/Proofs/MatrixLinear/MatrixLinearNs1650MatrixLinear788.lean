module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCore
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearIff
import all Proofs.ConvexMeasure.MatrixLinearNs370FieldCore

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_lem_788 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs2222 m κ ζ)
    (inv : MatrixLinearNs2544.IsMatrixEqZeroPred8 (fun N : {N : CoreArithmeticNs3798 p m // MatrixLinearNs1468 N} => ζ N.1) fun (g : MatrixLinearNs806 p m) N => ⟨matrix_linear_eq_lem_120 g N.1, N.2.matrix_linear_eq_lem_120 g⟩)
    (core_arithmetic_eq_lem_13686 : ∀ l j, j ≤ m + 1 → ∃ o, FilteredRingGrading.ConvexMeasureShiftNs (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j') ∨ MatrixLinearNs2552 1 l N →
        FilteredRingGrading.WittSubspacePointsNs4 (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o (ζ N)) :
    ∃ (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 m Ω κ) (φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := MatrixLinearNs2544.convex_measure_exists_lem_480
    (σ := fun (g : MatrixLinearNs806 p m) (N : {N : CoreArithmeticNs3798 p m // MatrixLinearNs1468 N}) => ⟨matrix_linear_eq_lem_120 g N.1, N.2.matrix_linear_eq_lem_120 g⟩)
    (fun N => Subtype.ext (submodule_eq_lem_66 N.1)) (fun g g' N => Subtype.ext (submodule_eq_lem_418 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [submodule_eq_lem_124] using h.bot
  let h_step_hyp_11688 : CoreArithmeticNs3798 p m → Ω.F := fun N => if hN : MatrixLinearNs1468 N then x₀ ⟨N, hN⟩ else 0
  have h_step_hyp_55006 : ∀ {N} (hN : MatrixLinearNs1468 N), h_step_hyp_11688 N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (h_step_hyp_11688 N) = ζ N := fun N hN => by rw [h_step_hyp_55006 hN, hx]
  have zmod_eq_lem_226 : ∀ g N, MatrixLinearNs1468 N → a.convexMeasureDef_370 g (h_step_hyp_11688 N) = h_step_hyp_11688 (matrix_linear_eq_lem_120 g N) := fun g N hN => by
    rw [h_step_hyp_55006 hN, h_step_hyp_55006 (hN.matrix_linear_eq_lem_120 g), move]
  refine ⟨Ω, ⟨⟨a.toConvexMeasureNs1594, a.matrixLinearDef_900⟩, h_step_hyp_11688, h.pull φ (hφ Unit) e mass, zmod_eq_lem_226, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have matrixLinearDef_900 : ConvexMeasureNs826.ConvexMeasureNs748 (φ.comp (a.hom g⁻¹)) := ConvexMeasureNs826.ConvexMeasureNs748.comp (a.matrixLinearDef_900 g⁻¹) hφ
  have back : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 (φ.comp (a.hom g⁻¹)) (matrixLinearDef_900 Unit) (h_step_hyp_11688 N) = ζ (matrix_linear_eq_lem_120 g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.matrix_linear_eq_lem_120 g⁻¹), ← zmod_eq_lem_226 g⁻¹ N hN]
    rfl
  have line : ∀ i, matrix_linear_eq_lem_120 g⁻¹ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i) = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) i := fun i => by
    rw [matrix_linear_eq_lem_4340, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := core_arithmetic_eq_lem_13686 l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), matrixLinearDef_900, o, by rwa [back _ (.inl (submodule_eq_lem_286 _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (submodule_eq_lem_286 _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (submodule_eq_lem_286 _ _)), line]
    exact polynomial_rings_prop_lem_2038 _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.abs_eq_lem_368]
    exact polynomial_rings_prop_lem_2038 _ (.inr (by simpa only [inv_mul_cancel] using hN.matrix_linear_eq_lem_120 g⁻¹))

variable [NeZero p] {W : primeZmodDef_40 p} (c : Core W) {n : ℕ}

def zmodDef_350 (ζ : Heights.SchemesCurvesNs758 c.W' n) : Heights.SchemesCurvesNs758 W n := fun E a => c.convexMeasureDef_4 (ζ E a)

omit [NeZero p] in
private theorem matrix_linear_eq_of_zmod_lem_46 (ζ : Heights.SchemesCurvesNs758 c.W' n) {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) (a) :
    zmodDef_350 c ζ E a = c.convexMeasureDef_4 (ζ E a) := rfl

omit [NeZero p] in
private theorem matrix_linear_eq_lem_10306 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom c.W'.M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 φ) (x : Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (c.φ.comp φ) (h.comp c.matrixLinearDef_900 Unit) x = c.convexMeasureDef_4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) := FilteredRingGrading.ext rfl

omit [NeZero p] in
private theorem matrix_linear_eq_lem_12946 (l : ℝ≥0) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) : c.convexMeasureDef_4 (Heights.convexMeasureDef_462 c.W' l Z) = Heights.convexMeasureDef_462 W l Z :=
  (c.convex_measure_eq_zero_lem_566 l (IsMvpolyPolyIdealEqZeroPred12 c.W' Z)).trans (congrArg (l • ·) (c.convex_measure_iff_lem_276 h))

theorem matrix_linear_prop_lem_278 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : Heights.ZmodZmodStruct ζ κ κ₁ l) :
    Heights.ZmodZmodStruct (zmodDef_350 c ζ) κ κ₁ l where
  add E a b hE := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, h.add E a b hE, c.convex_measure_eq_lem_510]
  smul E t a hE := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, h.smul E t a hE, c.convex_measure_eq_zero_lem_566]
  gram E a b hE := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, (c.convex_measure_eq_lem_6734 _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, h.sub E i a hE h0]
  zmod_eq_lem_226 E a g hE := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, ← c.convex_measure_eq_lem_3386, h.zmod_eq_lem_226 E a g hE]
  wittSubspaceDef_454 E a α γ β χ ne hβ hE hl := by rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, h.wittSubspaceDef_454 E a α γ β χ ne hβ hE hl]
  zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 ha := by
    rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, ← matrix_linear_eq_lem_12946 c l IsConvexMeasureExistsPred82.2.1, ← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510, h.zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 ha]
  mod E E' a hE h_exp_le_hyp_114 := by
    rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, c.convex_measure_eq_lem_1636.dist_eq]
    exact h.mod E E' a hE h_exp_le_hyp_114
  zmod_fld E Z a hE IsConvexMeasureExistsPred82 := by
    rw [matrix_linear_eq_of_zmod_lem_46, ← matrix_linear_eq_lem_12946 c 1 (hE.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.2.1), (c.convex_measure_eq_lem_6734 _ _).1, h.zmod_fld E Z a hE IsConvexMeasureExistsPred82]
  matrix_linear_mem_lem_128 E a _ := (c.convex_measure_iff_lem_302 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE IsConvexMeasureExistsPred82 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.convex_measure_iff_lem_50.1 hy
    obtain ⟨x', hx', rfl⟩ := c.convex_measure_iff_lem_50.1 hy'
    rw [matrix_linear_eq_of_zmod_lem_46, matrix_linear_eq_of_zmod_lem_46, ← c.convex_measure_eq_lem_510, ← c.convex_measure_eq_lem_510, c.convex_measure_eq_lem_1636.dist_eq, c.convex_measure_eq_lem_1636.dist_eq,
      c.convex_measure_eq_lem_1636.dist_eq, h.prod E Z a b x x' hE IsConvexMeasureExistsPred82 hx hx']
  mean E a hE := by rw [matrix_linear_eq_of_zmod_lem_46, (c.convex_measure_eq_lem_6380 _).2, h.mean E a hE]
  tail E a A hE := by
    rw [matrix_linear_eq_of_zmod_lem_46, ← c.convex_measure_eq_lem_3000, c.convex_measure_eq_lem_1636.dist_eq, (c.convex_measure_eq_lem_6734 _ 0).2]
    exact h.tail E a A hE

private def zmodDef_322 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}
    (b : CoreArithmeticNs168 ζ κ j E) : CoreArithmeticNs168 (zmodDef_350 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  matrixLinearDef_900 β := (b.matrixLinearDef_900 β).comp c.matrixLinearDef_900
  matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN' := by
    rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β'), (c.convex_measure_eq_lem_6734 _ _).1, b.matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN']
  zmod_le_fld_2 β y i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.zmod_le_fld_2 β y i hi, matrix_linear_eq_of_zmod_lem_46]
  abelianHeightsDef_790 β i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.abelianHeightsDef_790 β i hi, matrix_linear_eq_of_zmod_lem_46]

theorem PolynomialRingsNs34.convexMeasureDef_4 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ : ℝ} (h : PolynomialRingsNs34 ζ κ) : PolynomialRingsNs34 (zmodDef_350 c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, matrix_linear_prop_lem_278 c z⟩
  normal E a hE := (matrix_linear_iff_lem_40 c.φ (c.matrixLinearDef_900 Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (zmodDef_322 c)

end PlacedTensorLiouville.MatrixLinearNs1650
