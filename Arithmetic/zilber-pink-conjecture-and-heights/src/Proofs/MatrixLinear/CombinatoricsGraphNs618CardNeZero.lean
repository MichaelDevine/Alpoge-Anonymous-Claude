module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixLinearNs2562
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem card_ne_zero_lem_54 (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem matrix_linear_eq_lem_7182 (b : Module.Basis D ℚ L) {A : MatrixLinearNs110} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : CoreArithmeticNs50 b A (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U) := by
  intro a
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hx ⊢
  intro c
  have key : (fun k => arithmeticAction A.M.W (matrixDef_8 b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, matrixDef_8, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace MatrixLinearNs2562

variable {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (H : MatrixLinearNs2562 L b A)

theorem matrix_linear_iff_lem_472 {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def matrixLinearDef_1308 (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.prop_fld_246 _ (matrix_linear_eq_lem_7182 b U)).choose

theorem matrix_linear_eq_lem_12760 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.matrixLinearDef_1308 κ U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U :=
  letI := Classical.decEq κ
  (H.prop_fld_246 _ (matrix_linear_eq_lem_7182 b U)).choose_spec

theorem matrix_linear_eq_lem_5598 {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.matrixLinearDef_1308 κ (U ⊓ V) = H.matrixLinearDef_1308 κ U ⊓ H.matrixLinearDef_1308 κ V :=
  H.e_inj κ (by
    rw [map_inf, H.matrix_linear_eq_lem_12760, H.matrix_linear_eq_lem_12760, H.matrix_linear_eq_lem_12760]
    exact CoreArithmeticNs170.Sub.submodule_eq_lem_58 (fun _ => U) (fun _ => V))

theorem matrix_linear_eq_lem_13464 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (H.matrixLinearDef_1308 κ U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  have h := H.card_eq_fld (H.matrixLinearDef_1308 κ U)
  rw [H.matrix_linear_eq_lem_12760, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (card_ne_zero_lem_54 b) h).symm

def matrixLinearDef_1536 (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.matrixLinearDef_1308 κ, fun U V h => H.matrix_linear_iff_lem_472.mp (by
    rw [H.matrix_linear_eq_lem_12760, H.matrix_linear_eq_lem_12760]
    exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun _ => h)⟩

theorem matrix_linear_prop_lem_1068 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    CoreArithmeticNs50 b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).core_arithmetic_eq_lem_4674]
  exact (A.act.hom g).mono (H.matrix_le_lem_252 X a)

def matrixLinearDef_598 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.prop_fld_246 _ (H.matrix_linear_prop_lem_1068 g X)).choose

theorem matrix_linear_eq_lem_8006 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.matrixLinearDef_598 g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.prop_fld_246 _ (H.matrix_linear_prop_lem_1068 g X)).choose_spec

def matrixLinearDef_1446 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : H.M.toCoreArithmeticNs170.Hom H.M.toCoreArithmeticNs170 where
  app κ _ :=
    { toFun := H.matrixLinearDef_598 g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, matrix_linear_eq_lem_8006])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, matrix_linear_eq_lem_8006])
      map_top' := H.e_inj κ (by simp only [map_top, matrix_linear_eq_lem_8006])
      map_bot' := H.e_inj κ (by simp only [map_bot, matrix_linear_eq_lem_8006]) }
  core_arithmetic_eq_lem_4674 t X := H.e_inj _ (by
    show H.e _ (H.matrixLinearDef_598 g _ (X.map t)) = H.e _ ((H.matrixLinearDef_598 g _ X).map t)
    rw [matrix_linear_eq_lem_8006, H.e_map, H.e_map, matrix_linear_eq_lem_8006, (A.act.hom g).core_arithmetic_eq_lem_4674])
  matrix_fld_26 t X := H.e_inj _ (by
    show H.e _ (H.matrixLinearDef_598 g _ (X.tensorLiouvilleDef_10 t)) = H.e _ ((H.matrixLinearDef_598 g _ X).tensorLiouvilleDef_10 t)
    rw [matrix_linear_eq_lem_8006, H.matrix_fld_14, H.matrix_fld_14, matrix_linear_eq_lem_8006, (A.act.hom g).matrix_fld_26])

def matrixLinearDef_340 : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) H.M where
  hom := H.matrixLinearDef_1446
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.matrixLinearDef_598 1 ι X) = H.e ι X
    rw [matrix_linear_eq_lem_8006, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.matrixLinearDef_598 (g * h) ι X) = H.e ι (H.matrixLinearDef_598 g ι (H.matrixLinearDef_598 h ι X))
    rw [matrix_linear_eq_lem_8006, matrix_linear_eq_lem_8006, matrix_linear_eq_lem_8006, A.act.mul])
  matrixLinearDef_900 g ι _ X := by
    show ConvexMeasureNs826.matrixLinearDef_900 (H.matrixLinearDef_598 g ι X) = ConvexMeasureNs826.matrixLinearDef_900 X
    have h := H.card_eq_fld (H.matrixLinearDef_598 g ι X)
    rw [matrix_linear_eq_lem_8006, A.prop_fld_1460, H.card_eq_fld] at h
    exact (mul_left_cancel₀ (card_ne_zero_lem_54 b) h).symm

theorem matrix_linear_eq_lem_8668 {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem matrix_eq_lem_2110 {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (CoreArithmeticNs170.Sub.suppSumDef w (H.matrixLinearDef_1308 Unit U)) =
      ⨆ c : D, CoreArithmeticNs170.Sub.suppSumDef (fun k : ρ × D => matrixDef_8 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.matrixLinearDef_1308 Unit U).map _) = _
  rw [H.e_map, H.matrix_linear_eq_lem_12760]
  exact (ConvexMeasureNs826.matrix_eq_lem_654 (fun k c => matrixDef_8 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem matrix_linear_eq_of_matrix_lem_766 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (H.matrixLinearDef_1308 Unit (U i))) =
      ⨆ p : κ × D, CoreArithmeticNs170.Sub.suppSumDef (fun k => matrixDef_8 b v k p) (U p.1) := by
  rw [H.matrix_linear_eq_lem_8668, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.matrix_eq_lem_2110]
  rfl

theorem card_eq_of_matrix_lem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (H.matrixLinearDef_1308 Unit (U i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (⨆ p : κ × D, CoreArithmeticNs170.Sub.suppSumDef (fun k => matrixDef_8 b v k p) (U p.1)) := by
  rw [← H.card_eq_fld, H.matrix_linear_eq_of_matrix_lem_766]

theorem matrix_linear_prop_lem_1338 : A.toConvexMeasureNs210.ConvexMeasureNs68 H.M (H.matrixLinearDef_1536 Unit) H.matrixLinearDef_340 where
  matrixLinearDef_900 U := H.matrix_linear_eq_lem_13464 U
  top := H.e_inj Unit (by
    show H.e Unit (H.matrixLinearDef_1308 Unit ⊤) = H.e Unit ⊤
    rw [H.matrix_linear_eq_lem_12760, map_top, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_288])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.matrixLinearDef_598 g Unit (H.matrixLinearDef_1308 Unit U)) = H.e Unit (H.matrixLinearDef_1308 Unit ((A.act.hom g).app Unit U))
    rw [matrix_linear_eq_lem_8006, H.matrix_linear_eq_lem_12760, H.matrix_linear_eq_lem_12760, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9818])
  pair x x' _ _ a a' := by
    show val (H.matrixLinearDef_1308 Unit _ ⊓ H.matrixLinearDef_1308 Unit _) = val (_ ⊓ _)
    rw [← H.matrix_linear_eq_lem_5598, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, H.matrix_linear_eq_lem_13464]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (card_ne_zero_lem_54 b)
    exact (H.card_eq_of_matrix_lem_2 v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (matrixDef_8 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.card_eq_of_matrix_lem_2 v fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i)).symm)

end MatrixLinearNs2562

theorem WittSubspaceNs622.schemes_curves_nonempty_of_mvpoly_poly_lem (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : MatrixLinearNs110) : Nonempty (WittSubspaceNs622 L b A) := by
  obtain ⟨H⟩ := MatrixLinearNs2562.schemes_curves_nonempty_of_mvpoly_poly_lem L b A
  exact ⟨{
    W := H.matrix_linear_prop_lem_1338.convexMeasureDef_26
    e := H.e
    e_inj := H.e_inj
    card_eq_fld := H.card_eq_fld
    e_map := H.e_map
    matrix_fld_14 := H.matrix_fld_14
    matrix_le_lem_252 := H.matrix_le_lem_252
    prop_fld_246 := H.prop_fld_246
    complex_analytic_mem_lem_154 := fun g κ _ X => H.matrix_linear_eq_lem_8006 g κ X
    ext := H.matrixLinearDef_1536
    matrix_linear_eq_lem_2918 := fun U => H.matrix_linear_eq_lem_12760 U
    prop_fld_1536 := fun x a _ => FilteredRingGrading.convex_measure_eq_lem_466 _ H.matrix_linear_prop_lem_1338.matrixLinearDef_900 H.matrix_linear_prop_lem_1338.top _ _ }⟩

end AnalyticZeroFree.Field
