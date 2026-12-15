module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart5
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure CoreArithmeticNs170.Closed2 {M : CoreArithmeticNs170.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.tensorLiouvilleDef_10 t ∈ 𝒲 ι
theorem CoreArithmeticNs170.abs_eq_lem_342 {M : CoreArithmeticNs170.{u} R} (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs170.Closed2 fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem ConvexMeasureNs826.convex_measure_iff_lem_240 {M : ConvexMeasureNs826.{u} R} (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs170.Closed2 fun ι _ => M.ConvexMeasureGenNs 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.ConvexMeasureGenNs 𝒰 ι ↔ ∃ B, (M.convexMeasureDef_748 𝒰).app ι B = A :=
    (M.convex_measure_iff_lem_78 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646 _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716 _ A B⟩
  · exact lift.2 ⟨_, CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674 _ t A⟩
  · exact lift.2 ⟨_, CoreArithmeticNs170.Hom.matrix_fld_26 _ t A⟩

namespace CoreArithmeticNs170.Closed2
variable {M : CoreArithmeticNs170.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : CoreArithmeticNs170.Closed2 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem coreArithmeticDef_34 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ 𝒲 (ι × J) := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def submodule_eq_lem_8 : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end CoreArithmeticNs170.Closed2

namespace CoreArithmeticNs170.Sub
variable {M : CoreArithmeticNs170.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem matrix_linear_iff_lem_1110 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans ?_)
  rw [matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact matrix_linear_iff_lem_6
open Classical in
theorem abs_lt_lem_558 (S : M.Sub ι) (T : M.Sub κ) :
    T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  submodule_iff_lem_212 fun x => by
    refine Iff.trans ?_ matrix_linear_iff_of_matrix_lem.symm
    rw [matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact matrix_linear_iff_lem_1110.trans (and_comm.trans (matrix_linear_iff_lem_1110 (x := fun k => x k.swap)).symm)
open Classical in
theorem convex_measure_eq_lem_4938 (S : M.Sub ι) (U : M.Sub Unit) :
    S.convexMeasureDef_624 U = (S ⊓ U.pow ι).tensorLiouvilleDef_10 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  submodule_iff_lem_212 fun x => by
    refine Iff.trans ?_ matrix_linear_iff_of_matrix_lem.symm
    rw [matrix_linear_eq_of_matrix_lem_370 (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact matrix_linear_iff_lem_1110.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (submodule_iff_lem_6 (x := fun i => x (i, ()))).symm)

private theorem convex_measure_eq_lem_7278 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (coreArithmeticDef_34 fun i => V i ⊓ U) = coreArithmeticDef_34 V ⊓ U.pow (Unit × κ) :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_6, submodule_iff_lem_6, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem core_arithmetic_eq_lem_11262 (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 t) = matrixLinearDef_900 X := by
  have combinatorics_graph_eq_lem_462 : (X.tensorLiouvilleDef_10 t).map t = X := CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => by
    simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_370 e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.tensorLiouvilleDef_10 t ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := bot_unique fun x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 <| by
    have := CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hx.2)
    rw [matrix_linear_eq_of_matrix_lem_370 e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [convex_measure_eq_of_matrix_lem_64 t, combinatorics_graph_eq_lem_462, ker, convex_measure_eq_zero_lem_754, add_zero]
open Classical in
private theorem matrix_linear_eq_lem_11374 (S : M.Sub ι) (T : M.Sub κ) : matrixLinearDef_900 (M := M) (T.convexMeasureDef_624 S) = matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) := by
  rw [CoreArithmeticNs170.Sub.abs_lt_lem_558]
  exact core_arithmetic_eq_lem_11262 (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem convex_measure_prop_lem_72 (S : M.Sub ι) (U : M.Sub Unit) :
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 U) = matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_lem_4938]
  exact core_arithmetic_eq_lem_11262 (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end ConvexMeasureNs826

def ConvexMeasureNs826.Indep (M : ConvexMeasureNs826.{u} R) (𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_step_hyp_38994 κ,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T

namespace ConvexMeasureNs826.Indep
variable {M : ConvexMeasureNs826.{u} R} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_step_hyp_38994) : M.Indep h_step_hyp_38994 𝒲 := fun T hT S hS => by
  rw [matrix_linear_eq_lem_11374, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem convex_measure_prop_lem_448 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 U := by
  rw [← convex_measure_prop_lem_72, h S hS U hU]
theorem convex_measure_eq_of_matrix_lem_114 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_step_hyp_38994 Unit) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => V i ⊓ U) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V ⊓ U.pow ι := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, CoreArithmeticNs170.Sub.convex_measure_eq_lem_7278]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.coreArithmeticDef_34 hV
  refine core_arithmetic_le_lem_3452 (le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_left)
    ((CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_right).trans (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t U))) ?_
  have h₁ := convex_measure_eq_of_matrix_lem_64 (M := M) t (CoreArithmeticNs170.Sub.coreArithmeticDef_34 V ⊓ U.pow _)
  rw [inf_right_comm, h.convex_measure_prop_lem_448 c c' hS hU, h.convex_measure_prop_lem_448 c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    convex_measure_eq_of_matrix_lem_64 t (CoreArithmeticNs170.Sub.coreArithmeticDef_34 V)] at h₁
  rw [h.convex_measure_prop_lem_448 c c' (c.map t _ hS) hU]
  linarith
private theorem convex_measure_mem_lem_52 : ConvexMeasureNs778 (L := M.Sub Unit) c.submodule_eq_lem_8 c'.submodule_eq_lem_8 :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262, convex_measure_eq_lem_1920] using h.convex_measure_prop_lem_448 c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.mass_2 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h_step_hyp_38994 Unit)
include hm hy hz
theorem measurable_eq_lem_184 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_hyp_38994 Unit) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (y ⊞₂ z) (y' ⊞₂ z') = ((FilteredRingGrading.complex_analytic_eq_lem_698 y y').prod (FilteredRingGrading.complex_analytic_eq_lem_698 z z')).map fun p => p.1 + p.2 :=
  (h.convex_measure_mem_lem_52 c c').measurable_eq_lem_184 hy hz hy' hz'
theorem convex_measure_eq_lem_2210 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_hyp_38994 Unit)
    (h0 : y.integrable_integral_eq_of_tendsto_lem = y'.integrable_integral_eq_of_tendsto_lem) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.convex_measure_mem_lem_52 c c').convex_measure_eq_lem_2210 hy hz hy' hz' hm h0
end ConvexMeasureNs826.Indep

theorem ConvexMeasureNs808.mvpoly_poly_val_le_lem {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K}
    {Q : ConvexMeasureNs406 N → Prop} {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs808 Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I) ι S}) fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end PlacedTensorLiouville
