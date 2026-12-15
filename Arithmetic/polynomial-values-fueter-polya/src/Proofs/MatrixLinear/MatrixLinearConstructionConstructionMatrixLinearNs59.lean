module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {κ : Type} [Fintype κ]

structure MatrixLinearNs598 (A : M.Sub κ) (c : ℝ) where
  N : ConvexMeasureNs826.{0} K
  rep : N.toCoreArithmeticNs170.W →ₗ[K] (κ → M.toCoreArithmeticNs170.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  convex_measure_le_lem_2854 : ∀ S, matrixLinearDef_900 (lift S) = c * matrixLinearDef_900 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282, A.matrixMatrixDef_174 t ≤ A → ∃ g : N.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ y, rep (g.1 y) = matrixSumMatrixDef_36 t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev tendsto_norm_eq_lem_4 : ConvexMeasureNs826.{0} K := M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A ⊥ bot_le (core_arithmetic_ne_of_matrix_lem _ _)

def IsSubmoduleExistsPred84 : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W →ₗ[K] (κ → M.toCoreArithmeticNs170.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem submodule_inj_eq_lem (y : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem inj_eq_lem_288 : Function.Injective (IsSubmoduleExistsPred84 A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := submodule_inj_eq_lem A y
  obtain ⟨x', rfl⟩ := submodule_inj_eq_lem A y'
  exact congrArg _ (Subtype.ext e)

def matrixLinearDef_496 (S : M.Sub Unit) : (tendsto_norm_eq_lem_4 A).Sub Unit := CoreArithmeticNs3872.tensor_liouville_le_lem_2 bot_le (core_arithmetic_ne_of_matrix_lem _ _) ((S.pow κ).polynomial_rings_eq_lem_4394 Unit)

theorem matrix_linear_le_lem_1880 (S : M.Sub Unit) : CoreArithmeticNs3872.lift (matrixLinearDef_496 A S) = (S.pow κ ⊓ A).polynomial_rings_eq_lem_4394 Unit := by
  have bot : (⊥ : M.Sub κ).polynomial_rings_eq_lem_4394 Unit ≤ (S.pow κ).polynomial_rings_eq_lem_4394 Unit ⊓ A.polynomial_rings_eq_lem_4394 Unit := fun x hx =>
    ⟨Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.core_arithmetic_iff_of_matrix_lem_14.1 hx i),
      Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => (bot_le : ⊥ ≤ A) (Sub.core_arithmetic_iff_of_matrix_lem_14.1 hx i)⟩
  rw [matrixLinearDef_496, CoreArithmeticNs3872.convex_measure_le_lem_1126, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.core_arithmetic_iff_of_matrix_lem_14, forall_and]

theorem matrix_linear_iff_lem_496 (S : M.Sub Unit) (y : Unit → (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W) :
    y ∈ (matrixLinearDef_496 A S).1 ↔ ∀ k, (fun _ : Unit => IsSubmoduleExistsPred84 A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := submodule_inj_eq_lem A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (matrixLinearDef_496 A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (CoreArithmeticNs3872.lift (matrixLinearDef_496 A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [matrix_linear_le_lem_1880, Sub.core_arithmetic_iff_of_matrix_lem_14]
  exact ⟨fun h => Sub.submodule_iff_lem_6.1 (h ()).1, fun h _ => ⟨Sub.submodule_iff_lem_6.2 h, x.2⟩⟩

theorem matrix_exists_lem_162 (S : M.Sub Unit) : matrixLinearDef_900 (matrixLinearDef_496 A S) = matrixLinearDef_900 (S.pow κ ⊓ A) := by
  rw [CoreArithmeticNs3872.convex_measure_eq_lem_2124, matrix_linear_le_lem_1880, M.card_eq_lem_262, matrixLinearDef_900]
  simp

theorem matrix_linear_eq_of_matrix_lem_1200 (t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282) (ht : A.matrixMatrixDef_174 t ≤ A) :
    ∃ g : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ y, IsSubmoduleExistsPred84 A (g.1 y) = matrixSumMatrixDef_36 t (IsSubmoduleExistsPred84 A y) := by
  have bot : (⊥ : M.Sub κ).matrixMatrixDef_174 t ≤ ⊥ := (Submodule.map_bot (matrixSumMatrixDef_36 t)).le
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem_2 bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := submodule_inj_eq_lem A y
  exact congrArg (IsSubmoduleExistsPred84 A) (hg x)

theorem matrix_linear_eq_lem_13172 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (MatrixLinearNs598 A c) :=
  ⟨{ N := (tendsto_norm_eq_lem_4 A).mvpolyPolyDegDef c hc
     rep := IsSubmoduleExistsPred84 A
     inj := inj_eq_lem_288 A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := submodule_inj_eq_lem A y
       exact x.2
     lift := matrixLinearDef_496 A
     mem_lift := matrix_linear_iff_lem_496 A
     convex_measure_le_lem_2854 S := (convex_measure_prop_lem_1324 _ c hc _).trans (congrArg _ (matrix_exists_lem_162 A S))
     op := matrix_linear_eq_of_matrix_lem_1200 A }⟩
end Construction

namespace MatrixLinearNs598
variable {A : M.Sub κ} {c : ℝ} (Z : MatrixLinearNs598 A c)

theorem submodule_eq_lem_6 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem matrix_linear_eq_lem_76 : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem card_le_lem_842 {g g' : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem inj_card_eq_zero_lem_2 (hc : 0 ≤ c) (S : M.Sub Unit) : matrixLinearDef_900 (Z.lift S) ≤ c * (Fintype.card κ * matrixLinearDef_900 S) := by
  rw [Z.convex_measure_le_lem_2854, ← card_eq_lem_550]
  exact mul_le_mul_of_nonneg_left (tendsto_mono_exists_lem_2.monotone inf_le_left) hc

theorem card_le_of_inj_lem_6 (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * matrixLinearDef_900 S) ≤ matrixLinearDef_900 (Z.lift S) := by
  have combinatorics_graph_eq_lem_462 : S.pow ι ≤ (S.pow κ ⊓ A).map (IsCoreArithmeticExistsPred526 K f) := fun x hx => by
    refine Sub.matrix_linear_iff_lem_948.2 ⟨Function.extend f x 0, ⟨Sub.submodule_iff_lem_6.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.submodule_iff_lem_6.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.convex_measure_le_lem_2854, ← card_eq_lem_550]
  exact mul_le_mul_of_nonneg_left ((tendsto_mono_exists_lem_2.monotone combinatorics_graph_eq_lem_462).trans (matrix_le_lem_96 _ _)) hc
end MatrixLinearNs598

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
