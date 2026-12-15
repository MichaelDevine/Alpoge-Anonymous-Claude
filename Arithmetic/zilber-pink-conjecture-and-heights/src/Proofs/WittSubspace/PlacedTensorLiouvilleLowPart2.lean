module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs576Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11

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
theorem matrix_mem_lem_52 : T.o ∈ T.C Unit := Closed2.matrix_mem_lem_262 T.o ▸ Closed2.convex_measure_le_lem_3976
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
    S.convex_measure_eq_lem_4092 B ≤ T.o.pow (ι ⊕ κ) :=
  (matrix_linear_le_lem_498 ho ho').trans_eq (matrix_eq_lem_128 _).symm
theorem core_arithmetic_le_lem_2632 {S : T.Sub ι} (hS : S ∈ T.C ι) : T.coreArithmeticDef_804 1 S ∈ T.C ι := (T.C ι).sup_mem hS core_arithmetic_mem_of_matrix_lem_40
theorem convex_measure_prop_of_matrix_lem_32 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.coreArithmeticDef_804 1 S ≤ T.o.pow ι := sup_le ho abs_le_lem_1646
theorem witt_subspace_eq_lem_1362 {S : T.Sub ι} (h : low T ι ≤ S) : T.coreArithmeticDef_804 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem matrix_eq_lem_2326 (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℤ t = t := Matrix.ext fun _ _ => by simp [matrixMatrixDef_262]

omit [Fintype ι] [Fintype κ] in
private theorem witt_subspace_eq_of_matrix_lem_60 {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (matrixMatrixDef_262 ℤ t).map (algebraMap ℤ R) = matrixMatrixDef_262 R t := Matrix.ext fun _ _ => by simp [matrixMatrixDef_262]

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
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨Closed2.convex_measure_le_lem_3976, WittSubspaceNs538.abs_le_lem_1646, le_rfl⟩
  refine (l.convex_measure_le_lem_2962 ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem matrix_eq_lem_1676 : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨core_arithmetic_mem_of_matrix_lem_40, le_rfl, WittSubspaceNs538.abs_le_lem_1646⟩
  refine le_antisymm ?_ (l.abs_le_lem_1646 ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem matrix_eq_lem_2522 (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.convex_measure_mem_lem_12 X) (l.convex_measure_mem_lem_12 Y), le_sup_of_le_left (l.abs_le_lem_1646 X),
    sup_le (l.convex_measure_le_lem_2962 X) (l.convex_measure_le_lem_2962 Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem core_arithmetic_eq_lem_19672 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.convex_measure_mem_lem_12 X) (l.convex_measure_mem_lem_12 Y), le_inf (l.abs_le_lem_1646 X) (l.abs_le_lem_1646 Y),
    inf_le_of_left_le (l.convex_measure_le_lem_2962 X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem witt_subspace_eq_lem_242 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.convex_measure_eq_lem_4092 Y : l.M.Sub (ι ⊕ κ)) = (l.above X).convex_measure_eq_lem_4092 (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 R f := fun f =>
    Matrix.ext fun _ _ => by simp only [matrixMatrixDef_262, IsCoreArithmeticExistsPred526, Matrix.map_apply]; split_ifs <;> simp
  rw [matrix_linear_eq_lem_10700, ← hs, ← hs, l.core_arithmetic_eq_lem_19672, l.comap, l.comap, inf_inf_inf_comm, inf_idem, matrix_linear_eq_lem_10700,
    inf_eq_left.2 (matrix_linear_eq_lem_10700 (l.above X) (l.above Y) ▸ witt_subspace_le_lem_466 (l.convex_measure_le_lem_2962 X) (l.convex_measure_le_lem_2962 Y))]
theorem mass_2 : l.M.mass_2 = 1 := by
  rw [ConvexMeasureNs826.mass_2, l.matrixLinearDef_900, l.core_arithmetic_eq_lem_11518, Closed2.card_eq_zero_lem_52.2]
  simp

def core_arithmetic_prop_lem_1400 (l : Lift T ℤ) {N : ConvexMeasureNs826.{0} R} (B : ConvexMeasureNs826.ArtinGaloisNs748 l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  matrixLinearDef_900 X := by
    have e := B.prop_fld_1656 _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.matrixLinearDef_900 _)
  map t X := by
    have e := B.core_arithmetic_eq_lem_4674 (matrixMatrixDef_262 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, witt_subspace_eq_of_matrix_lem_60] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.matrix_fld_26 (matrixMatrixDef_262 ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, witt_subspace_eq_of_matrix_lem_60] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem witt_subspace_ne_lem_22 : T.tensorPower 1 T.o ≤ T.o := T.polynomial_rings_le_lem_388 1 zero_le_one _ matrix_mem_lem_52
theorem tendsto_ne_lem_8 : T.rel T.o (T.tensorPower 1 T.o) ≠ ∞ := by
  have h := matrix_ne_lem_6 (T := T) (S := T.o.pow Unit) le_rfl
  rwa [matrix_le_lem_70, Closed2.matrix_mem_lem_262, Closed2.matrix_mem_lem_262] at h

abbrev coreArithmeticDef_8 (T : Closed2) : ConvexMeasureNs826.{0} ℤ := T.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem T.o (T.tensorPower 1 T.o) witt_subspace_ne_lem_22 tendsto_ne_lem_8

def SchemesCurvesNs32 : (coreArithmeticDef_8 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (CoreArithmeticNs926.up ι).symm (CoreArithmeticNs3872.lift X)) fun _ _ =>
    (CoreArithmeticNs926.up ι).symm.le_iff_le.trans CoreArithmeticNs3872.inj_iff_lem

theorem witt_subspace_eq_lem_704 (X : (coreArithmeticDef_8 T).Sub ι) : CoreArithmeticNs926.up ι (SchemesCurvesNs32 X) = CoreArithmeticNs3872.lift X :=
  (CoreArithmeticNs926.up ι).apply_symm_apply _
theorem witt_subspace_eq_lem_786 (X Y : (coreArithmeticDef_8 T).Sub ι) : SchemesCurvesNs32 (X ⊓ Y) = SchemesCurvesNs32 X ⊓ SchemesCurvesNs32 Y :=
  (CoreArithmeticNs926.up ι).injective (by rw [OrderIso.map_inf, witt_subspace_eq_lem_704, witt_subspace_eq_lem_704, witt_subspace_eq_lem_704, CoreArithmeticNs3872.submodule_eq_lem_6])
theorem witt_subspace_eq_lem_1692 (X Y : (coreArithmeticDef_8 T).Sub ι) : SchemesCurvesNs32 (X ⊔ Y) = SchemesCurvesNs32 X ⊔ SchemesCurvesNs32 Y :=
  (CoreArithmeticNs926.up ι).injective (by rw [OrderIso.map_sup, witt_subspace_eq_lem_704, witt_subspace_eq_lem_704, witt_subspace_eq_lem_704, CoreArithmeticNs3872.convex_measure_eq_lem_76])
theorem abs_lt_lem_412 : SchemesCurvesNs32 (⊥ : (coreArithmeticDef_8 T).Sub ι) = low T ι :=
  (CoreArithmeticNs926.up ι).injective (by rw [witt_subspace_eq_lem_704, CoreArithmeticNs3872.convex_measure_eq_lem_102, matrix_le_lem_70, CoreArithmeticNs926.core_arithmetic_le_lem_4890])
theorem matrix_abs_lt_lem_48 : SchemesCurvesNs32 (⊤ : (coreArithmeticDef_8 T).Sub ι) = T.o.pow ι :=
  (CoreArithmeticNs926.up ι).injective (by rw [witt_subspace_eq_lem_704, CoreArithmeticNs3872.matrix_linear_eq_lem_76, CoreArithmeticNs926.core_arithmetic_le_lem_4890])
theorem witt_subspace_eq_of_matrix_lem_28 (t : Matrix κ ι ℤ) (X : (coreArithmeticDef_8 T).Sub ι) :
    SchemesCurvesNs32 (X.map t : (coreArithmeticDef_8 T).Sub κ) = (SchemesCurvesNs32 X).map t ⊔ low T κ :=
  (CoreArithmeticNs926.up κ).injective (by
    rw [witt_subspace_eq_lem_704, CoreArithmeticNs3872.matrix_eq_lem_4, OrderIso.map_sup, CoreArithmeticNs926.matrix_eq_lem_1210, witt_subspace_eq_lem_704, matrix_le_lem_70, CoreArithmeticNs926.core_arithmetic_le_lem_4890])
theorem witt_subspace_eq_of_matrix_lem_114 (t : Matrix κ ι ℤ) (X : (coreArithmeticDef_8 T).Sub κ) :
    SchemesCurvesNs32 (X.tensorLiouvilleDef_10 t : (coreArithmeticDef_8 T).Sub ι) = (SchemesCurvesNs32 X).tensorLiouvilleDef_10 t ⊓ T.o.pow ι :=
  (CoreArithmeticNs926.up ι).injective (by
    rw [witt_subspace_eq_lem_704, CoreArithmeticNs3872.matrix_eq_lem_2056, OrderIso.map_inf, CoreArithmeticNs926.core_arithmetic_eq_of_matrix_lem_592, witt_subspace_eq_lem_704, CoreArithmeticNs926.core_arithmetic_le_lem_4890])
theorem witt_subspace_exists_lem_186 (X Y : (coreArithmeticDef_8 T).Sub ι) : T.rel (SchemesCurvesNs32 X) (SchemesCurvesNs32 Y) = (coreArithmeticDef_8 T).rel X Y := by
  rw [← CoreArithmeticNs926.core_arithmetic_eq_lem_6136 T.toCoreArithmeticNs3730 (SchemesCurvesNs32 X) (SchemesCurvesNs32 Y), witt_subspace_eq_lem_704, witt_subspace_eq_lem_704]
  rfl
theorem core_arithmetic_prop_lem_2340 {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (coreArithmeticDef_8 T).Sub ι, SchemesCurvesNs32 X = S := by
  refine ⟨CoreArithmeticNs3872.tensor_liouville_le_lem_2 (M := T.toCoreArithmeticNs3872) witt_subspace_ne_lem_22 tendsto_ne_lem_8 (CoreArithmeticNs926.up ι S), (CoreArithmeticNs926.up ι).injective ?_⟩
  rw [witt_subspace_eq_lem_704, CoreArithmeticNs3872.convex_measure_le_lem_1126, inf_eq_left.2, sup_eq_left.2]
  · rw [← CoreArithmeticNs926.core_arithmetic_le_lem_4890, ← matrix_le_lem_70]
    exact (CoreArithmeticNs926.up ι).monotone h
  · rw [← CoreArithmeticNs926.core_arithmetic_le_lem_4890]
    exact (CoreArithmeticNs926.up ι).monotone ho

theorem abs_mem_lem_48 : CoreArithmeticNs576 (M := (coreArithmeticDef_8 T).toCoreArithmeticNs170) fun ι _ => {X | SchemesCurvesNs32 X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, abs_lt_lem_412]; exact core_arithmetic_mem_of_matrix_lem_40
  inf hA hB := by rw [Set.mem_ofPred_eq, witt_subspace_eq_lem_786]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, witt_subspace_eq_lem_1692]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, witt_subspace_eq_of_matrix_lem_28]; exact (T.C _).sup_mem (T.matrix_mem_fld_2 t _ hA) core_arithmetic_mem_of_matrix_lem_40
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, witt_subspace_eq_of_matrix_lem_114, inf_comm]
    exact T.convex_measure_prop_of_matrix_lem_4 t _ Closed2.convex_measure_le_lem_3976 _ hB

theorem witt_subspace_prop_lem_1038 (ι : Type) [Fintype ι] :
    ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (L := (coreArithmeticDef_8 T).Sub ι) {X | SchemesCurvesNs32 X ∈ T.C ι} ⊆ {X | SchemesCurvesNs32 X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.prop_fld_1106 ι (T.closed (fun n => SchemesCurvesNs32 (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.prop_fld_1992 1 _ (hY n)
    rwa [sup_eq_left.2 (abs_lt_lem_412.symm.trans_le (SchemesCurvesNs32.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (ConvexMeasureNs2062.convexMeasureDef_34 X (Y n)) =
        T.rel (SchemesCurvesNs32 (Y n)) (SchemesCurvesNs32 X) + T.rel (SchemesCurvesNs32 X) (SchemesCurvesNs32 (Y n)) := fun n => by
      rw [witt_subspace_exists_lem_186, witt_subspace_exists_lem_186, ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs826.convex_measure_eq_lem_6992,
        ← ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _), ConvexMeasureNs2062.convex_measure_le_lem_906, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ConvexMeasureNs2062.convex_measure_le_lem_3026 X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem convex_measure_prop_lem_20 (T : Closed2) : Nonempty (Lift T ℤ) := by
  let h := abs_mem_lem_48 (T := T)
  refine ⟨{ M := ConvexMeasureNs826.convexMeasureDef_16 _ (ConvexMeasureNs826.core_arithmetic_eq_lem_3664 h witt_subspace_prop_lem_1038)
            above := OrderEmbedding.ofMapLEIff (fun X => SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ X)) fun _ _ =>
              SchemesCurvesNs32.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            matrixLinearDef_900 := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.core_arithmetic_mem_lem_28.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← abs_lt_lem_412]
      exact SchemesCurvesNs32.monotone bot_le
    · rw [← matrix_abs_lt_lem_48]
      exact SchemesCurvesNs32.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := core_arithmetic_prop_lem_2340 hl ho
    obtain ⟨X, e⟩ := h.core_arithmetic_mem_lem_28.ge (show Y ∈ {X | SchemesCurvesNs32 X ∈ T.C _} from hS)
    exact ⟨X, congrArg SchemesCurvesNs32 e⟩
  · have e := witt_subspace_exists_lem_186 (h.IsTensorLiouvilleEqPred10.app _ X) ⊥
    rw [abs_lt_lem_412] at e
    show ((coreArithmeticDef_8 T).rel (h.IsTensorLiouvilleEqPred10.app _ X) (h.IsTensorLiouvilleEqPred10.app _ ⊥)).toReal = (T.rel (SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ X)) (low T _)).toReal
    rw [e, h.IsTensorLiouvilleEqPred10.matrix_linear_eq_lem_9968]
  · show SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ (X.map (matrixMatrixDef_262 ℤ t))) = (SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ X)).map t ⊔ low T _
    rw [h.IsTensorLiouvilleEqPred10.core_arithmetic_eq_lem_4674, matrix_eq_lem_2326, witt_subspace_eq_of_matrix_lem_28]
  · show SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℤ t))) = (SchemesCurvesNs32 (h.IsTensorLiouvilleEqPred10.app _ X)).tensorLiouvilleDef_10 t ⊓ T.o.pow _
    rw [h.IsTensorLiouvilleEqPred10.matrix_fld_26, matrix_eq_lem_2326, witt_subspace_eq_of_matrix_lem_114]

theorem Lift.matrix_eq_lem_2476 (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = matrixMatrixDef_262 ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.core_arithmetic_eq_lem_11518]

theorem witt_subspace_eq_lem_204 (h : T.MatrixStruct90) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := convex_measure_prop_lem_20 T
  obtain ⟨N, ⟨B⟩⟩ := ConvexMeasureNs826.matrix_linear_nonempty_of_matrix_lem l.M fun n hn => by
    have combinatorics_graph_eq_lem_462 : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.matrix_eq_lem_2476, h _ (Closed2.convex_measure_le_lem_3976 (ι := Unit)) n hn, sup_eq_left.2 WittSubspaceNs538.abs_le_lem_1646, l.core_arithmetic_eq_lem_11518])
    have split := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [combinatorics_graph_eq_lem_462, top_inf_eq] at split
    exact (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (by rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]; linarith)).symm
  exact ⟨l.core_arithmetic_prop_lem_1400 B⟩

theorem zmod_eq_of_prime_lem_16 (P : ℕ) [hP : Fact P.Prime] (h : T.MatrixLinearNs P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := convex_measure_prop_lem_20 T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := ConvexMeasureNs826.zmod_nonempty_of_matrix_lem l.M P (l.above.injective (by
    rw [l.matrix_eq_lem_2476, h _ (Closed2.convex_measure_le_lem_3976 (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.matrix_eq_lem_1676]
    exact sup_idem _))
  exact ⟨l.core_arithmetic_prop_lem_1400 B⟩
end WittSubspaceNs538

end PlacedTensorLiouville
