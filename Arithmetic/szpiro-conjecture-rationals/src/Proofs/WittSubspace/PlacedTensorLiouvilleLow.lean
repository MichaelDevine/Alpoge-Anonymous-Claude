module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs576
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

namespace WittSubspaceNs538
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed2) (ι : Type) [Fintype ι] : T.Sub ι := T.tensorPower 1 (T.o.pow ι)

theorem core_arithmetic_mem_of_matrix_lem_40 : low T ι ∈ T.C ι := T.submodule_lt_lem_10 1 _ Closed2.convex_measure_le_lem_3976
theorem abs_le_lem_1646 : low T ι ≤ T.o.pow ι := T.polynomial_rings_le_lem_388 1 zero_le_one _ Closed2.convex_measure_le_lem_3976
theorem matrix_mem_lem_52 : T.o ∈ T.C Unit := matrix_mem_lem_262 T.o ▸ Closed2.convex_measure_le_lem_3976
theorem matrix_le_lem_70 : low T ι = (T.tensorPower 1 T.o).pow ι := Closed2.convex_measure_eq_lem_7308 1 matrix_mem_lem_52
theorem witt_subspace_le_of_matrix_lem_34 (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [matrix_le_lem_70, matrix_le_lem_70]
  exact sum_le_of_matrix_lem_28 t _
theorem witt_subspace_ne_lem_30 : low T (ι ⊕ κ) = (low T ι).convex_measure_eq_lem_4092 (low T κ) := by
  rw [matrix_le_lem_70, matrix_le_lem_70, matrix_le_lem_70, matrix_eq_lem_128]
theorem matrix_ne_lem_6 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.tendsto_mem_lem_8 1 (T.matrix_mem_lem_52 ι))).2 (T.convex_measure_le_lem_2076 ho _)
theorem core_arithmetic_le_of_matrix_lem_12 (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (matrix_le_lem_6 t ho).trans (sum_le_of_matrix_lem_28 t _)
theorem witt_subspace_le_lem_466 {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.convex_measure_eq_lem_4092 B ≤ T.o.pow (ι ⊕ κ) := (matrix_linear_le_lem_498 ho ho').trans (matrix_eq_lem_128 _).ge
theorem core_arithmetic_le_lem_2632 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 1 S ∈ T.C ι := (T.C ι).sup_mem hS core_arithmetic_mem_of_matrix_lem_40
theorem convex_measure_prop_of_matrix_lem_32 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.coreArithmeticDef_804 1 S ≤ T.o.pow ι := sup_le ho abs_le_lem_1646
theorem witt_subspace_eq_lem_1362 {S : T.Sub ι} (h : low T ι ≤ S) : T.coreArithmeticDef_804 1 S = S := sup_eq_left.2 h

structure Lift (T : Closed2) (R : Type) [CommRing R] where
  M : ConvexMeasureNs826.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  matrixLinearDef_900 : ∀ {ι} [Fintype ι] (X : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 X = T.artinGaloisDef_56 (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (matrixMatrixDef_262 R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 R t)) = (above X).tensorLiouvilleDef_10 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem convex_measure_mem_lem_12 (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem abs_le_lem_1646 (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem convex_measure_le_lem_2962 (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem core_arithmetic_eq_lem_11518 : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨Closed2.convex_measure_le_lem_3976, WittSubspaceNs538.abs_le_lem_1646, le_rfl⟩
  exact le_antisymm (l.convex_measure_le_lem_2962 ⊤) (hX ▸ l.above.monotone le_top)
theorem matrix_eq_lem_1676 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨core_arithmetic_mem_of_matrix_lem_40, le_rfl, WittSubspaceNs538.abs_le_lem_1646⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.abs_le_lem_1646 ⊥)
theorem matrix_eq_lem_2522 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.convex_measure_mem_lem_12 X) (l.convex_measure_mem_lem_12 Y), le_sup_of_le_left (l.abs_le_lem_1646 X), sup_le (l.convex_measure_le_lem_2962 X) (l.convex_measure_le_lem_2962 Y)⟩
  refine le_antisymm (IsConvexMeasureExistsPred82 ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (IsConvexMeasureExistsPred82 ▸ le_sup_left), l.above.le_iff_le.1 (IsConvexMeasureExistsPred82 ▸ le_sup_right)]
theorem core_arithmetic_eq_lem_19672 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.convex_measure_mem_lem_12 X) (l.convex_measure_mem_lem_12 Y), le_inf (l.abs_le_lem_1646 X) (l.abs_le_lem_1646 Y), inf_le_of_left_le (l.convex_measure_le_lem_2962 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (IsConvexMeasureExistsPred82 ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (IsConvexMeasureExistsPred82 ▸ inf_le_left), l.above.le_iff_le.1 (IsConvexMeasureExistsPred82 ▸ inf_le_right)]
theorem witt_subspace_eq_lem_242 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.convex_measure_eq_lem_4092 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).convex_measure_eq_lem_4092 (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), IsCoreArithmeticExistsPred526 R f = matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) := fun f =>
    (submodule_iff_lem_204 (Int.castRingHom R) f).symm
  rw [matrix_linear_eq_lem_10700, core_arithmetic_eq_lem_19672, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← matrix_linear_eq_lem_10700,
    inf_eq_left.2 (witt_subspace_le_lem_466 (l.convex_measure_le_lem_2962 X) (l.convex_measure_le_lem_2962 Y))]
theorem mass_2 : l.M.mass_2 = 1 := by
  rw [ConvexMeasureNs826.mass_2, l.matrixLinearDef_900, core_arithmetic_eq_lem_11518, Closed2.card_eq_zero_lem_52.2, Fintype.card_unit, Nat.cast_one]

def core_arithmetic_prop_lem_1400 (l : Lift T ℤ) {N : ConvexMeasureNs826.{0} R} (B : ConvexMeasureNs826.ArtinGaloisNs748 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  matrixLinearDef_900 X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.prop_fld_1656] using l.matrixLinearDef_900 A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.core_arithmetic_eq_lem_4674, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.tensorLiouvilleDef_10 (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).tensorLiouvilleDef_10 t ⊓ _
    rw [← B.matrix_fld_26, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem witt_subspace_ne_lem_22 : T.tensorPower 1 T.o ≤ T.o := T.polynomial_rings_le_lem_388 1 zero_le_one _ matrix_mem_lem_52
theorem tendsto_ne_lem_8 : T.rel T.o (T.tensorPower 1 T.o) ≠ ∞ := by
  simpa only [low, matrix_mem_lem_262] using matrix_ne_lem_6 (le_refl (T.o.pow Unit))

abbrev coreArithmeticDef_8 (T : Closed2) : ConvexMeasureNs826.{0} ℤ := T.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem T.o (T.tensorPower 1 T.o) witt_subspace_ne_lem_22 tendsto_ne_lem_8

def SchemesCurvesNs32 : (coreArithmeticDef_8 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.lift X)) fun _ _ =>
    (CoreArithmeticNs926.up ι).symm.le_iff_le.trans CoreArithmeticNs3872.inj_iff_lem

theorem witt_subspace_eq_lem_704 (X : (coreArithmeticDef_8 T).Sub ι) : CoreArithmeticNs926.up ι (SchemesCurvesNs32 X) = CoreArithmeticNs3872.lift X := (CoreArithmeticNs926.up ι).apply_symm_apply _
theorem witt_subspace_eq_lem_786 (X Y : (coreArithmeticDef_8 T).Sub ι) : SchemesCurvesNs32 (X ⊓ Y) = SchemesCurvesNs32 X ⊓ SchemesCurvesNs32 Y :=
  (congrArg (CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.submodule_eq_lem_6 X Y)).trans ((CoreArithmeticNs926.up ι).symm.map_inf _ _)
theorem witt_subspace_eq_lem_1692 (X Y : (coreArithmeticDef_8 T).Sub ι) : SchemesCurvesNs32 (X ⊔ Y) = SchemesCurvesNs32 X ⊔ SchemesCurvesNs32 Y :=
  (congrArg (CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.convex_measure_eq_lem_76 X Y)).trans ((CoreArithmeticNs926.up ι).symm.map_sup _ _)
theorem abs_lt_lem_412 : SchemesCurvesNs32 (⊥ : (coreArithmeticDef_8 T).Sub ι) = low T ι :=
  (CoreArithmeticNs926.up ι).symm_apply_eq.2 <| CoreArithmeticNs3872.convex_measure_eq_lem_102.trans <| by rw [matrix_le_lem_70, CoreArithmeticNs926.core_arithmetic_le_lem_4890]
theorem matrix_abs_lt_lem_48 : SchemesCurvesNs32 (⊤ : (coreArithmeticDef_8 T).Sub ι) = T.o.pow ι :=
  (CoreArithmeticNs926.up ι).symm_apply_eq.2 <| CoreArithmeticNs3872.matrix_linear_eq_lem_76.trans <| by rw [CoreArithmeticNs926.core_arithmetic_le_lem_4890]
theorem witt_subspace_eq_of_matrix_lem_28 (t : Matrix κ ι ℤ) (X : (coreArithmeticDef_8 T).Sub ι) :
    SchemesCurvesNs32 (X.map t : (coreArithmeticDef_8 T).Sub κ) = (SchemesCurvesNs32 X).map t ⊔ low T κ :=
  (CoreArithmeticNs926.up κ).symm_apply_eq.2 <| (CoreArithmeticNs3872.matrix_eq_lem_4 t X).trans <| by
    rw [OrderIso.map_sup, CoreArithmeticNs926.matrix_eq_lem_1210, matrix_le_lem_70, CoreArithmeticNs926.core_arithmetic_le_lem_4890, witt_subspace_eq_lem_704]
theorem witt_subspace_eq_of_matrix_lem_114 (t : Matrix κ ι ℤ) (X : (coreArithmeticDef_8 T).Sub κ) :
    SchemesCurvesNs32 (X.tensorLiouvilleDef_10 t : (coreArithmeticDef_8 T).Sub ι) = (SchemesCurvesNs32 X).tensorLiouvilleDef_10 t ⊓ T.o.pow ι :=
  (CoreArithmeticNs926.up ι).symm_apply_eq.2 <| (CoreArithmeticNs3872.matrix_eq_lem_2056 t X).trans <| by
    rw [OrderIso.map_inf, CoreArithmeticNs926.core_arithmetic_eq_of_matrix_lem_592, CoreArithmeticNs926.core_arithmetic_le_lem_4890, witt_subspace_eq_lem_704]
theorem witt_subspace_exists_lem_186 (X Y : (coreArithmeticDef_8 T).Sub ι) : T.rel (SchemesCurvesNs32 X) (SchemesCurvesNs32 Y) = (coreArithmeticDef_8 T).rel X Y := by
  rw [← CoreArithmeticNs926.core_arithmetic_eq_lem_6136 T.toCoreArithmeticNs3730, witt_subspace_eq_lem_704, witt_subspace_eq_lem_704]
  rfl
theorem core_arithmetic_prop_lem_2340 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (coreArithmeticDef_8 T).Sub ι, SchemesCurvesNs32 X = S :=
  ⟨CoreArithmeticNs3872.tensor_liouville_le_lem_2 witt_subspace_ne_lem_22 tendsto_ne_lem_8 (CoreArithmeticNs926.up ι S), (CoreArithmeticNs926.up ι).symm_apply_eq.2 <| (CoreArithmeticNs926.core_arithmetic_eq_lem_3990 witt_subspace_ne_lem_22 S).trans <|
    by rw [inf_eq_left.2 ho, ← matrix_le_lem_70, sup_eq_left.2 h]⟩

private theorem core_arithmetic_exists_lem_82 {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem abs_mem_lem_48 : CoreArithmeticNs576 (M := (coreArithmeticDef_8 T).toCoreArithmeticNs170) fun ι _ => {X | SchemesCurvesNs32 X ∈ T.C ι} where
  bot _ _ := core_arithmetic_exists_lem_82 abs_lt_lem_412 core_arithmetic_mem_of_matrix_lem_40
  inf {ι} _ X Y hX hY := core_arithmetic_exists_lem_82 (witt_subspace_eq_lem_786 X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := core_arithmetic_exists_lem_82 (witt_subspace_eq_lem_1692 X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := core_arithmetic_exists_lem_82 (witt_subspace_eq_of_matrix_lem_28 t X) ((T.C κ).sup_mem (T.matrix_mem_fld_2 t _ hX) core_arithmetic_mem_of_matrix_lem_40)
  comap t X hX :=
    core_arithmetic_exists_lem_82 ((witt_subspace_eq_of_matrix_lem_114 t X).trans (inf_comm _ _)) (T.convex_measure_prop_of_matrix_lem_4 t _ Closed2.convex_measure_le_lem_3976 _ hX)

theorem witt_subspace_prop_lem_1038 (ι : Type) [Fintype ι] :
    ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := (coreArithmeticDef_8 T).Sub ι) {X | SchemesCurvesNs32 X ∈ T.C ι} ⊆ {X | SchemesCurvesNs32 X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.prop_fld_1106 ι (T.closed (fun n => SchemesCurvesNs32 (Y n)) _ (fun n => ?_) ?_)
  · have h := T.prop_fld_1992 1 _ (hY n)
    rwa [sup_eq_left.2 (abs_lt_lem_412.ge.trans (SchemesCurvesNs32.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ConvexMeasureNs2062.convex_measure_le_lem_3026 X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [witt_subspace_exists_lem_186, witt_subspace_exists_lem_186, ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_le_lem_906,
      ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..) (ConvexMeasureNs2062.convex_measure_le_lem_3808 ..)]

theorem convex_measure_prop_lem_20 (T : Closed2) : Nonempty (Lift T ℤ) := by
  refine ⟨ConvexMeasureNs826.convexMeasureDef_16 _ (ConvexMeasureNs826.core_arithmetic_eq_lem_3664 abs_mem_lem_48 witt_subspace_prop_lem_1038), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => SchemesCurvesNs32 (abs_mem_lem_48.IsTensorLiouvilleEqPred10.app ι X)) fun _ _ => SchemesCurvesNs32.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => witt_subspace_eq_of_matrix_lem_28 t (abs_mem_lem_48.IsTensorLiouvilleEqPred10.app _ X), fun t X => witt_subspace_eq_of_matrix_lem_114 t (abs_mem_lem_48.IsTensorLiouvilleEqPred10.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨abs_mem_lem_48.core_arithmetic_mem_lem_28.le ⟨X, rfl⟩, abs_lt_lem_412.ge.trans (SchemesCurvesNs32.monotone bot_le),
      (SchemesCurvesNs32.monotone le_top).trans matrix_abs_lt_lem_48.le⟩
  · obtain ⟨X, rfl⟩ := core_arithmetic_prop_lem_2340 h ho
    obtain ⟨Y, rfl⟩ := abs_mem_lem_48.core_arithmetic_mem_lem_28.ge (show X ∈ {X | SchemesCurvesNs32 X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [Closed2.artinGaloisDef_56, ← low, ← abs_lt_lem_412]
    exact congrArg ENNReal.toReal (witt_subspace_exists_lem_186 _ _).symm

theorem Lift.matrix_eq_lem_2476 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.core_arithmetic_eq_lem_11518]
  exact l.map _ ⊤

theorem witt_subspace_eq_lem_204 (h : T.MatrixStruct90) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := convex_measure_prop_lem_20 T
  obtain ⟨N, ⟨B⟩⟩ := ConvexMeasureNs826.matrix_linear_nonempty_of_matrix_lem l.M fun q hq => by
    have combinatorics_graph_eq_lem_462 : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.matrix_eq_lem_2476, h _ Closed2.convex_measure_le_lem_3976 q hq, l.core_arithmetic_eq_lem_11518, sup_eq_left.2 abs_le_lem_1646]
    have e := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [combinatorics_graph_eq_lem_462, top_inf_eq, left_eq_add] at e
    exact (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (e.trans ConvexMeasureNs826.convex_measure_eq_zero_lem_754.symm).le).symm
  exact ⟨l.core_arithmetic_prop_lem_1400 B⟩

theorem zmod_eq_of_prime_lem_16 (P : ℕ) [hP : Fact P.Prime] (h : T.MatrixLinearNs P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := convex_measure_prop_lem_20 T
  obtain ⟨N, ⟨B⟩⟩ := ConvexMeasureNs826.zmod_nonempty_of_matrix_lem l.M P <| l.above.injective <| by
    rw [l.matrix_eq_lem_2476, h _ Closed2.convex_measure_le_lem_3976 P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.matrix_eq_lem_1676, sup_idem]
  exact ⟨l.core_arithmetic_prop_lem_1400 B⟩
end WittSubspaceNs538

end PlacedTensorLiouville
