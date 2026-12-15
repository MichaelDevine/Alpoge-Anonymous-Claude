import Proofs.CoreArithmetic.AllDegreesFormEquivCardNeZero

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs170

section Closed
variable (T : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed2.core_arithmetic_mem_lem_580 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.matrix_linear_eq_of_matrix_lem_1352 (convex_measure_mem_lem_58 e) (by simpa using convex_measure_mem_lem_58 e.symm)]
  exact T.matrix_mem_fld_2 _ X hX

def coreArithmeticDef_2456 (ι : Type) [Fintype ι] : Sublattice ((T.toCoreArithmeticNs170.power_2 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def IsCoreArithmeticIffPred94 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) : (T.toCoreArithmeticNs170.power_2 n).Sub ι :=
  flat.symm (T.tensorPower t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_iff_lem_220 {A : (T.toCoreArithmeticNs170.power_2 n).Sub ι} : A ∈ coreArithmeticDef_2456 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_6772 (t : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) : flat (IsCoreArithmeticIffPred94 T n t A) = T.tensorPower t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_17882 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (IsCoreArithmeticIffPred94 T n t ((coreArithmeticDef_2718 n T.o).pow ι)) = T.tensorPower t (T.o.pow (ι × n)) := by
  rw [core_arithmetic_eq_lem_6772, core_arithmetic_mem_lem_1228]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_le_lem_5384 (ι : Type) [Fintype ι] : coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι ≤ coreArithmeticDef_2456 T n ι :=
  fun _ hA => T.prop_fld_1106 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem matrix_mem_lem_66 (ι : Type) [Fintype ι] : ⊥ ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_4 (t : Matrix κ ι ℤ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    A.map t ∈ coreArithmeticDef_2456 T n κ := by
  rw [core_arithmetic_iff_lem_220, matrix_linear_eq_of_matrix_lem_1364]
  exact T.matrix_mem_fld_2 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_62 (t : Matrix κ ι ℤ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι)
    (B : (T.toCoreArithmeticNs170.power_2 n).Sub κ) (hB : B ∈ coreArithmeticDef_2456 T n κ) : A ⊓ B.tensorLiouvilleDef_10 t ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, OrderIso.map_inf, matrix_linear_eq_of_matrix_lem_894]
  exact T.convex_measure_prop_of_matrix_lem_4 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_224 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) (B : (T.toCoreArithmeticNs170.power_2 n).Sub κ)
    (hB : B ∈ coreArithmeticDef_2456 T n κ) : A.convex_measure_eq_lem_4092 B ∈ coreArithmeticDef_2456 T n (ι ⊕ κ) := by
  rw [core_arithmetic_iff_lem_220, core_arithmetic_eq_lem_1484]
  exact Closed2.core_arithmetic_mem_lem_580 T _ (T.prop_fld_1370 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_694 (t : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ∈ coreArithmeticDef_2456 T n ι := by
  rw [core_arithmetic_iff_lem_220, core_arithmetic_eq_lem_6772]
  exact T.submodule_lt_lem_10 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_16800 (t : ℝ) (A : coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι) :
    IsCoreArithmeticIffPred94 T n t A.1 = (coreArithmeticDef_2236 T.toConvexMeasureNs1682 n (-t) ι A).1 := flat.injective <| by
  rw [core_arithmetic_eq_lem_6772, core_arithmetic_eq_lem_12574]
  exact T.prop_fld_156 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_le_lem_3338 (t : ℝ) (ht : 0 ≤ t) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ≤ A := by
  rw [← flat.le_iff_le, core_arithmetic_eq_lem_6772]
  exact T.polynomial_rings_le_lem_388 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_10808 (t φ : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    IsCoreArithmeticIffPred94 T n t A ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι) =
      IsCoreArithmeticIffPred94 T n t (A ⊔ IsCoreArithmeticIffPred94 T n (φ - t) ((coreArithmeticDef_2718 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, core_arithmetic_eq_lem_6772, core_arithmetic_eq_lem_17882, core_arithmetic_eq_lem_6772, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  exact T.core_arithmetic_eq_lem_20178 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_1184 (φ : ℝ) (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) :
    A ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι) ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι := by
  rw [core_arithmetic_iff_lem_506, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  exact T.prop_fld_1992 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_prop_lem_1668 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_2456 T n ι) (B : (T.toCoreArithmeticNs170.power_2 n).Sub ι)
    (hB : B ∈ coreArithmeticDef_2456 T n ι) : cardDef_14 T.toCoreArithmeticNs3872 n A B = ⨆ φ : ℕ, cardDef_14 T.toCoreArithmeticNs3872 n
      (A ⊔ B ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι)) (B ⊔ IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι)) := by
  simp only [cardDef_14, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  rw [← ENNReal.iSup_div, T.card_eq_of_matrix_lem_10 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_488 (A : ℕ → (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : ∀ k, A k ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ IsCoreArithmeticIffPred94 T n k ((coreArithmeticDef_2718 n T.o).pow ι)) :
    ∃ B ∈ coreArithmeticDef_2456 T n ι, ∀ k : ℕ, B ⊔ IsCoreArithmeticIffPred94 T n k ((coreArithmeticDef_2718 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, core_arithmetic_eq_lem_17882]
  refine ⟨flat.symm B, by rw [core_arithmetic_iff_lem_220, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, core_arithmetic_eq_lem_17882]
  exact hk k

omit [DecidableEq n] in
theorem tendsto_eq_lem_408 (A : (T.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 T.toConvexMeasureNs1682 n ι) :
    Tendsto (fun φ : ℝ => cardDef_14 T.toCoreArithmeticNs3872 n A (IsCoreArithmeticIffPred94 T n (-φ) ((coreArithmeticDef_2718 n T.o).pow ι)) +
      cardDef_14 T.toCoreArithmeticNs3872 n (IsCoreArithmeticIffPred94 T n φ ((coreArithmeticDef_2718 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [cardDef_14, core_arithmetic_eq_lem_17882, ← ENNReal.add_div]
  exact (tendsto_card_iff_lem_2 (n := n)).2 (T.tails _ hA)

def Closed2.power_2 : Closed2 where
  toConvexMeasureNs1682 := ConvexMeasureNs1682.power_2 T.toConvexMeasureNs1682 n
  C := coreArithmeticDef_2456 T n
  prop_fld_1106 := core_arithmetic_le_lem_5384 T n
  bot_mem' := matrix_mem_lem_66 T n
  matrix_mem_fld_2 := fun {_ _} [_] [_] t A hA => core_arithmetic_mem_of_matrix_lem_4 T n t A hA
  convex_measure_prop_of_matrix_lem_4 := fun {_ _} [_] [_] t A hA B hB => core_arithmetic_mem_of_matrix_lem_62 T n t A hA B hB
  prop_fld_1370 := fun {_ _} [_] [_] A hA B hB => core_arithmetic_mem_lem_224 T n A hA B hB
  tensorPower := IsCoreArithmeticIffPred94 T n
  submodule_lt_lem_10 := fun t {_} [_] A hA => core_arithmetic_mem_lem_694 T n t A hA
  prop_fld_156 := fun t {_} [_] A => core_arithmetic_eq_lem_16800 T n t A
  polynomial_rings_le_lem_388 := fun t ht {_} [_] A hA => core_arithmetic_le_lem_3338 T n t ht A hA
  core_arithmetic_eq_lem_20178 := fun t φ {_} [_] A hA => core_arithmetic_eq_lem_10808 T n t φ A hA
  prop_fld_1992 := fun φ {_} [_] A hA => core_arithmetic_mem_lem_1184 T n φ A hA
  card_eq_of_matrix_lem_10 := fun {_} [_] A hA B hB => core_arithmetic_prop_lem_1668 T n A hA B hB
  limit := fun {_} [_] A hA h => core_arithmetic_eq_lem_488 T n A hA h
  tails := fun {_} [_] A hA => tendsto_eq_lem_408 T n A hA

def Closed2.coreArithmeticDef_1342 : WittSubspaceNs156 T (Closed2.power_2 T n) n where
  e _ _ := flat
  map t S := by rw [matrix_eq_lem_444]; exact matrix_linear_eq_of_matrix_lem_1364 t S
  comap t S := by rw [matrix_eq_lem_444]; exact matrix_linear_eq_of_matrix_lem_894 t S
  rel S S' := tendsto_card_iff_lem _
  o ι _ := core_arithmetic_mem_lem_1228 ι
  mem _ := Iff.rfl
  tensorPower t _ _ S := core_arithmetic_eq_lem_6772 T n t S
end Closed

theorem core_arithmetic_eq_lem_12676 : IsWittSubspaceExistsPred208 := fun T n _ _ _ => ⟨Closed2.power_2 T n, ⟨Closed2.coreArithmeticDef_1342 T n⟩⟩

end Arithmetic2.AllDegreesForm
