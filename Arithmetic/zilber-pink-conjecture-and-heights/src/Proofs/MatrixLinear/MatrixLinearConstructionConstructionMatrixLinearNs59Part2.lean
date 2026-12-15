module

public import Proofs.MatrixLinear.ConvexMeasureNs1770MatrixLinearNs1280Part2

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
  op : ∀ t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282, A.matrixMatrixDef_174 t ≤ A →
    ∃ g : N.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ y, rep (g.1 y) = matrixSumMatrixDef_36 t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev tendsto_norm_eq_lem_4 : ConvexMeasureNs826.{0} K := M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A ⊥ bot_le (core_arithmetic_ne_of_matrix_lem _ _)

def IsSubmoduleExistsPred84 : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W →ₗ[K] (κ → M.toCoreArithmeticNs170.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem submodule_inj_eq_lem (y : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W) : ∃ x : A.1, Submodule.Quotient.mk x = y := by
  exact Submodule.Quotient.mk_surjective _ y

theorem inj_eq_lem_288 : Function.Injective (IsSubmoduleExistsPred84 A) := by
  rintro ⟨x⟩ ⟨_⟩ e
  exact congrArg _ (Subtype.ext e)

def matrixLinearDef_496 (S : M.Sub Unit) : (tendsto_norm_eq_lem_4 A).Sub Unit :=
  CoreArithmeticNs3872.tensor_liouville_le_lem_2 bot_le (core_arithmetic_ne_of_matrix_lem _ _) ((S.pow κ).polynomial_rings_eq_lem_4394 Unit)

theorem matrix_linear_le_lem_1880 (S : M.Sub Unit) : CoreArithmeticNs3872.lift (matrixLinearDef_496 A S) = (S.pow κ ⊓ A).polynomial_rings_eq_lem_4394 Unit := by
  have e : (S.pow κ).polynomial_rings_eq_lem_4394 Unit ⊓ A.polynomial_rings_eq_lem_4394 Unit = (S.pow κ ⊓ A).polynomial_rings_eq_lem_4394 Unit :=
    Sub.ext fun x => by simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.core_arithmetic_iff_of_matrix_lem_14, forall_and]
  rw [matrixLinearDef_496, CoreArithmeticNs3872.convex_measure_le_lem_1126, e, sup_eq_left.2 fun _ hx =>
    Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => bot_le (a := S.pow κ ⊓ A) (Sub.core_arithmetic_iff_of_matrix_lem_14.1 hx i)]

theorem matrix_linear_iff_lem_496 (S : M.Sub Unit) (y : Unit → (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.W) :
    y ∈ (matrixLinearDef_496 A S).1 ↔ ∀ k, (fun _ : Unit => IsSubmoduleExistsPred84 A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := submodule_inj_eq_lem A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have e : (fun p : Unit × κ => x.1 p.2) ∈ (CoreArithmeticNs3872.lift (matrixLinearDef_496 A S)).1 ↔
      (fun _ : Unit => Submodule.Quotient.mk x) ∈ (matrixLinearDef_496 A S).1 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => x.2, h⟩⟩
  refine e.symm.trans ?_
  rw [matrix_linear_le_lem_1880, Sub.core_arithmetic_iff_of_matrix_lem_14]
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.submodule_iff_lem_6, x.2, and_true, forall_const]
  rfl

theorem matrix_exists_lem_162 (S : M.Sub Unit) : matrixLinearDef_900 (matrixLinearDef_496 A S) = matrixLinearDef_900 (S.pow κ ⊓ A) := by
  rw [CoreArithmeticNs3872.convex_measure_eq_lem_2124, matrix_linear_le_lem_1880, CoreArithmeticNs3730.card_eq_lem_262, Fintype.card_unit, Nat.cast_one, one_mul]
  rfl

theorem matrix_linear_eq_of_matrix_lem_1200 (t : Matrix κ κ M.toCoreArithmeticNs170.matrixLinearDef_1282) (ht : A.matrixMatrixDef_174 t ≤ A) :
    ∃ g : (tendsto_norm_eq_lem_4 A).toCoreArithmeticNs170.matrixLinearDef_1282, ∀ y, IsSubmoduleExistsPred84 A (g.1 y) = matrixSumMatrixDef_36 t (IsSubmoduleExistsPred84 A y) := by
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem_2 bot_le t ht (by rintro _ ⟨x, rfl : x = 0, rfl⟩; exact map_zero _)
  exact ⟨g, by rintro ⟨x⟩; exact congrArg (IsSubmoduleExistsPred84 A) (hg x)⟩

theorem matrix_linear_eq_lem_13172 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (MatrixLinearNs598 A c) := by
  refine ⟨{
    N := (tendsto_norm_eq_lem_4 A).mvpolyPolyDegDef c hc
    rep := IsSubmoduleExistsPred84 A
    inj := inj_eq_lem_288 A
    rep_mem := fun y => ?_
    lift := matrixLinearDef_496 A
    mem_lift := matrix_linear_iff_lem_496 A
    convex_measure_le_lem_2854 := fun S => (ConvexMeasureNs826.convex_measure_prop_lem_1324 _ c hc _).trans (by rw [matrix_exists_lem_162])
    op := matrix_linear_eq_of_matrix_lem_1200 A }⟩
  obtain ⟨x, rfl⟩ := submodule_inj_eq_lem A y
  exact x.2
end Construction

namespace MatrixLinearNs598
variable {A : M.Sub κ} {c : ℝ} (Z : MatrixLinearNs598 A c)

theorem submodule_eq_lem_6 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' := by
  exact Sub.ext fun y => by simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem matrix_linear_eq_lem_76 : Z.lift ⊤ = ⊤ := by
  exact Sub.ext fun y => by simp [Z.mem_lift]

theorem card_le_lem_842 {g g' : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' := by
  exact Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem inj_card_eq_zero_lem_2 (hc : 0 ≤ c) (S : M.Sub Unit) : matrixLinearDef_900 (Z.lift S) ≤ c * (Fintype.card κ * matrixLinearDef_900 S) := by
  rw [Z.convex_measure_le_lem_2854, ← card_eq_lem_550]
  exact mul_le_mul_of_nonneg_left (tendsto_mono_exists_lem_2.monotone inf_le_left) hc

theorem card_le_of_inj_lem_6 (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * matrixLinearDef_900 S) ≤ matrixLinearDef_900 (Z.lift S) := by
  rw [Z.convex_measure_le_lem_2854, ← card_eq_lem_550]
  refine mul_le_mul_of_nonneg_left ((tendsto_mono_exists_lem_2.monotone fun y hy =>
    (Sub.matrix_linear_iff_lem_948 (A := S.pow κ ⊓ A)).2
    ⟨Function.extend f y 0, ⟨Sub.submodule_iff_lem_6.2 fun k => ?_, hA _ fun k => Function.extend_apply' _ _ _⟩,
      funext (hf.extend_apply y 0)⟩).trans (matrix_le_lem_96 (IsCoreArithmeticExistsPred526 K f) _)) hc
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hk
    rw [hf.extend_apply]
    exact Sub.submodule_iff_lem_6.1 hy i
  · rw [Function.extend_apply' _ _ _ hk]
    exact S.1.zero_mem
end MatrixLinearNs598

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
