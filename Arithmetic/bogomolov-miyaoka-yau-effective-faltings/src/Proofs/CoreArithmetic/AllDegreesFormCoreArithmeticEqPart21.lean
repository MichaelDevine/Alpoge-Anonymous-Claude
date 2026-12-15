import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40 Core)

namespace CoreArithmeticNs1094
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W) {n : ℕ}

theorem core_arithmetic_eq_lem_17418 : ConvexMeasureNs826.ConvexMeasureNs748 c.φ := c.matrixLinearDef_900

theorem core_arithmetic_eq_lem_18752 (N : ConvexMeasureCellNs8 c.W'.M) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (x : c.W'.M.F) :
    c.convexMeasureDef_4 (convexMeasureDef_274 (N.tor p D t) • x) = convexMeasureDef_274 ((N.map (core_arithmetic_eq_lem_17418 c)).tor p D t) • c.convexMeasureDef_4 x := by
  rw [← N.convex_measure_eq_lem_3018 (core_arithmetic_eq_lem_17418 c)]
  exact convex_measure_eq_lem_1438 (core_arithmetic_eq_lem_17418 c) _ x

theorem core_arithmetic_iff_lem_888 {x y : c.W'.M.F} {δ : ℝ} : MatrixLinearExpansionNs (c.convexMeasureDef_4 x) (c.convexMeasureDef_4 y) δ ↔ MatrixLinearExpansionNs x y δ := convex_measure_iff_lem_46 (core_arithmetic_eq_lem_17418 c)

theorem zmod_eq_lem_134 (N : ConvexMeasureCellNs8 c.W'.M) {x : c.W'.M.F} (h : N.WittSubspacePointsNs4 x) : (N.map (core_arithmetic_eq_lem_17418 c)).WittSubspacePointsNs4 (c.convexMeasureDef_4 x) :=
  (MatrixLinearNs370.convex_measure_prop_lem_716 c.φ ((core_arithmetic_eq_lem_17418 c) Unit)).2 h

theorem core_arithmetic_eq_of_zmod_lem_234 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → towerBound → ZMod (p ^ n)} {l : A} {N : ConvexMeasureCellNs8 c.W'.M} (h : IsZmodPropPred24 ζ ξ Z l N) :
    IsZmodPropPred24 (zmodDef_350 c ζ) (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) Z l (N.map (core_arithmetic_eq_lem_17418 c)) := by
  refine ⟨fun a => zmod_eq_lem_134 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← core_arithmetic_eq_lem_18752]
  exact (core_arithmetic_iff_lem_888 c).2 hD

variable [NeZero p]

theorem core_arithmetic_eq_lem_21824 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} (h : MatrixSumZmodStruct4 ζ ξ) :
    MatrixSumZmodStruct4 (zmodDef_350 c ζ) fun Z w a => c.convexMeasureDef_4 (ξ Z w a) where
  base E a hE := congrArg c.convexMeasureDef_4 (h.base E a hE)
  pull Z L w a IsConvexMeasureExistsPred82 hL hw := congrArg c.convexMeasureDef_4 (h.pull Z L w a IsConvexMeasureExistsPred82 hL hw)
  zmod_eq_lem_226 Z w a g IsConvexMeasureExistsPred82 hw := (c.convex_measure_eq_lem_3386 g _).symm.trans (congrArg c.convexMeasureDef_4 (h.zmod_eq_lem_226 Z w a g IsConvexMeasureExistsPred82 hw))
  congr Z w w' a IsConvexMeasureExistsPred82 hw hd := congrArg c.convexMeasureDef_4 (h.congr Z w w' a IsConvexMeasureExistsPred82 hw hd)
  convexMeasureDef_208 Z l IsConvexMeasureExistsPred82 := by
    obtain ⟨_, hN⟩ := h.convexMeasureDef_208 Z l IsConvexMeasureExistsPred82
    exact ⟨_, core_arithmetic_eq_of_zmod_lem_234 c hN⟩
  core_arithmetic_eq_lem_5888 := by
    intro _ B _ _ _ _ Z Z' IsConvexMeasureExistsPred82 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.core_arithmetic_eq_lem_5888 (B := B) Z Z' IsConvexMeasureExistsPred82 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, core_arithmetic_eq_of_zmod_lem_234 c k, core_arithmetic_eq_of_zmod_lem_234 c k'⟩
  wittSubspaceDef_454 E a α γ i χ ne hE hl := congrArg c.convexMeasureDef_4 (h.wittSubspaceDef_454 E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem matrix_linear_eq_lem_10306 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom c.W'.M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 φ) (x : Ω.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (c.φ.comp φ) (h.comp (core_arithmetic_eq_lem_17418 c) Unit) x = c.convexMeasureDef_4 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) := FilteredRingGrading.ext rfl

def zmodDef_322 {ζ : SchemesCurvesNs758 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}
    (b : CoreArithmeticNs168 ζ κ j E) : CoreArithmeticNs168 (zmodDef_350 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  matrixLinearDef_900 β := (b.matrixLinearDef_900 β).comp (core_arithmetic_eq_lem_17418 c)
  matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN' := by
    rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β'), (c.convex_measure_eq_lem_6734 _ _).1, b.matrix_linear_eq_zero_lem_1342 β β' N N' ne hN hN']
  zmod_le_fld_2 β y i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.zmod_le_fld_2 β y i hi]; rfl
  abelianHeightsDef_790 β i hi := by rw [matrix_linear_eq_lem_10306 c (b.matrixLinearDef_900 β), b.abelianHeightsDef_790 β i hi]; rfl

theorem core_arithmetic_eq_lem_19944 {ζ : SchemesCurvesNs758 c.W' n} {ξ : MatrixZmodStruct10 c.W' n} {κ : ℝ} (h : WittZmodStruct ζ ξ κ) :
    WittZmodStruct (zmodDef_350 c ζ) (fun Z w a => c.convexMeasureDef_4 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨zmodDef_322 c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (convex_measure_iff_lem_46 (core_arithmetic_eq_lem_17418 c)).2 (hD x hx)
  rw [convex_measure_eq_lem_1438 (core_arithmetic_eq_lem_17418 c), witt_subspace_eq_of_witt_lem_50 _ _ (core_arithmetic_eq_lem_17418 c)] at key
  exact key

end CoreArithmeticNs1094

theorem core_arithmetic_eq_lem_3744 : CoreArithmeticNs1094 := fun _ _ _ _ c _ _ _ _ =>
  ⟨CoreArithmeticNs1094.core_arithmetic_eq_lem_21824 c, CoreArithmeticNs1094.core_arithmetic_eq_lem_19944 c⟩

end Arithmetic2.AllDegreesForm
