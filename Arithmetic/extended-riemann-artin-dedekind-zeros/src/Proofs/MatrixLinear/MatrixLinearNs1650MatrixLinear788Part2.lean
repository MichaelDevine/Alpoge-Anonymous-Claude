module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs2544MatrixEqPred40Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearIffPart2
import all Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_lem_788 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {ζ : CoreArithmeticNs3798 p m → M.F} (h : MatrixLinearNs2222 m κ ζ)
    (inv : MatrixLinearNs2544.IsMatrixEqZeroPred8 (fun N : {N : CoreArithmeticNs3798 p m // MatrixLinearNs1468 N} => ζ N.1)
      fun (g : MatrixLinearNs806 p m) N => ⟨matrix_linear_eq_lem_120 g N.1, N.2.matrix_linear_eq_lem_120 g⟩)
    (core_arithmetic_eq_lem_13686 : ∀ l j, j ≤ m + 1 → ∃ o, FilteredRingGrading.ConvexMeasureShiftNs (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j') ∨ MatrixLinearNs2552 1 l N →
        FilteredRingGrading.WittSubspacePointsNs4 (ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) j)) o (ζ N)) :
    ∃ (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 m Ω κ) (φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := MatrixLinearNs2544.convex_measure_exists_lem_480
    (fun N => Subtype.ext (submodule_eq_lem_66 N.1)) (fun g g' N => Subtype.ext (submodule_eq_lem_418 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [submodule_eq_lem_124] using h.bot
  classical
  let h_step_hyp_11688 : CoreArithmeticNs3798 p m → Ω.F := fun N => if hN : MatrixLinearNs1468 N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : MatrixLinearNs1468 N), h_step_hyp_11688 N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (h_step_hyp_11688 N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.toConvexMeasureNs1594, a.matrixLinearDef_900⟩, h_step_hyp_11688, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.matrix_linear_eq_lem_120 g)]; exact move g _
  obtain ⟨o, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := core_arithmetic_eq_lem_13686 l j hj
  have kl : ConvexMeasureNs826.ConvexMeasureNs748 (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.matrixLinearDef_900 g⁻¹ ι S)
  have back : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ (kl Unit) (h_step_hyp_11688 N) = ζ (matrix_linear_eq_lem_120 g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.matrix_linear_eq_lem_120 g⁻¹), e₀ N hN, e₀ _ (hN.matrix_linear_eq_lem_120 g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have h_cont_hyp_126 : ∀ i, matrix_linear_eq_lem_120 g⁻¹ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i) = mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 l) i := fun i => by
    rw [matrix_linear_eq_lem_4340, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, MatrixLinearNs1468 (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) i) := fun _ => submodule_prime_zmod_eq_lem (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), h_cont_hyp_126]; exact matrix_linear_eq_lem_3368, fun N hN => ?_⟩
  have hN' : MatrixLinearNs1468 N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) MatrixLinearNs2552.abs_eq_lem_368
  rw [back _ (hg j), back _ hN', h_cont_hyp_126]
  refine polynomial_rings_prop_lem_2038 _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, h_cont_hyp_126]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.matrix_linear_eq_lem_120 g⁻¹

variable [NeZero p] {W : primeZmodDef_40 p} (c : Core W) {n : ℕ}

def zmodDef_350 (ζ : Heights.SchemesCurvesNs758 c.W' n) : Heights.SchemesCurvesNs758 W n := fun E a => c.convexMeasureDef_4 (ζ E a)

omit [NeZero p] in
private theorem matrix_linear_eq_lem_12946 (l : ℝ≥0) {Γ : Type} {Z : towerBound → Γ} (h : Loc Z) :
    c.convexMeasureDef_4 (Heights.convexMeasureDef_462 c.W' l Z) = Heights.convexMeasureDef_462 W l Z := by
  rw [Heights.convexMeasureDef_462, c.convex_measure_eq_zero_lem_566]
  exact congrArg (l • ·) (c.convex_measure_iff_lem_276 h)

omit [NeZero p] in
private theorem matrix_linear_eq_lem_10306 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom c.W'.M.toCoreArithmeticNs170}
    (h : ConvexMeasureNs826.ConvexMeasureNs748 φ) (x : Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (c.φ.comp φ) (h.comp c.matrixLinearDef_900 Unit) x = c.convexMeasureDef_4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) := rfl

theorem matrix_linear_prop_lem_278 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : Heights.ZmodZmodStruct ζ κ κ₁ l) :
    Heights.ZmodZmodStruct (zmodDef_350 c ζ) κ κ₁ l where
  add E a b hE := by simp only [zmodDef_350, h.add E a b hE, c.convex_measure_eq_lem_510]
  smul E t a hE := by simp only [zmodDef_350, h.smul E t a hE, c.convex_measure_eq_zero_lem_566]
  gram E a b hE := by simp only [zmodDef_350, (c.convex_measure_eq_lem_6734 _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [zmodDef_350, h.sub E i a hE ha]
  zmod_eq_lem_226 E a g hE := by simp only [zmodDef_350, ← c.convex_measure_eq_lem_3386, h.zmod_eq_lem_226 E a g hE]
  wittSubspaceDef_454 E a α γ β χ ne hβ hE hl := by simp only [zmodDef_350, h.wittSubspaceDef_454 E a α γ β χ ne hβ hE hl]
  zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 ha := by
    simp only [zmodDef_350, ← matrix_linear_eq_lem_12946 c l IsConvexMeasureExistsPred82.2.1, ← c.convex_measure_eq_lem_510, h.zmod_fld_2 E Z f a hE IsConvexMeasureExistsPred82 ha]
  mod E E' a hE h_exp_le_hyp_114 := by simpa only [zmodDef_350, c.convex_measure_eq_lem_1636.dist_eq] using h.mod E E' a hE h_exp_le_hyp_114
  zmod_fld E Z a hE IsConvexMeasureExistsPred82 := by
    show tensorLiouvilleDef_126 (c.convexMeasureDef_4 _) _ = _
    rw [← matrix_linear_eq_lem_12946 c 1 (IsConvexMeasureExistsPred82.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.2.1), (c.convex_measure_eq_lem_6734 _ _).1]
    exact h.zmod_fld E Z a hE IsConvexMeasureExistsPred82
  matrix_linear_mem_lem_128 E a _ := (c.convex_measure_iff_lem_302 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE IsConvexMeasureExistsPred82 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.convex_measure_iff_lem_50.1 hy
    obtain ⟨x', hx', rfl⟩ := c.convex_measure_iff_lem_50.1 hy'
    simpa only [zmodDef_350, ← c.convex_measure_eq_lem_510, c.convex_measure_eq_lem_1636.dist_eq] using h.prod E Z a b x x' hE IsConvexMeasureExistsPred82 hx hx'
  mean E a hE := by simp only [zmodDef_350, (c.convex_measure_eq_lem_6380 _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [zmodDef_350, ← c.convex_measure_eq_lem_3000, c.convex_measure_eq_lem_1636.dist_eq, (c.convex_measure_eq_lem_6734 (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def zmodDef_322 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → towerBound → ZMod (p ^ n)} (b : CoreArithmeticNs168 ζ κ j E) : CoreArithmeticNs168 (zmodDef_350 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  matrixLinearDef_900 β := (b.matrixLinearDef_900 β).comp c.matrixLinearDef_900
  matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN' := by
    rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β'), (c.convex_measure_eq_lem_6734 _ _).1]
    exact b.matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN'
  zmod_le_fld_2 β y i hi := congrArg c.convexMeasureDef_4 (b.zmod_le_fld_2 β y i hi)
  abelianHeightsDef_790 β i hi := congrArg c.convexMeasureDef_4 (b.abelianHeightsDef_790 β i hi)

theorem PolynomialRingsNs34.convexMeasureDef_4 {ζ : Heights.SchemesCurvesNs758 c.W' n} {κ : ℝ} (h : PolynomialRingsNs34 ζ κ) : PolynomialRingsNs34 (zmodDef_350 c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, matrix_linear_prop_lem_278 c hz⟩
  normal E a hE := by
    show PolynomialRingsNs74 (c.convexMeasureDef_4 (ζ E a))
    rw [PolynomialRingsNs74, (c.convex_measure_eq_lem_6380 _).1, (c.convex_measure_eq_lem_6734 (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨zmodDef_322 c b⟩

end PlacedTensorLiouville.MatrixLinearNs1650
