module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart4
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13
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
theorem CoreArithmeticNs170.abs_eq_lem_342 {M : CoreArithmeticNs170.{u} R} (𝒰 : Set (M.Sub Unit)) :
    CoreArithmeticNs170.Closed2 fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S} :=
  ⟨fun ι _ => CoreArithmeticNs170.ConvexMeasureNs104.bot ι, fun _ a _ b => CoreArithmeticNs170.ConvexMeasureNs104.inf a b, fun _ a _ b => CoreArithmeticNs170.ConvexMeasureNs104.sup a b,
    fun t _ a => CoreArithmeticNs170.ConvexMeasureNs104.map t a, fun t _ b => CoreArithmeticNs170.ConvexMeasureNs104.comap t b⟩
theorem ConvexMeasureNs826.convex_measure_iff_lem_240 {M : ConvexMeasureNs826.{u} R} (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs170.Closed2 fun ι _ => M.ConvexMeasureGenNs 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.ConvexMeasureGenNs 𝒰 ι ↔ ∃ B, (M.convexMeasureDef_748 𝒰).app ι B = A :=
    (M.convex_measure_iff_lem_78 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.convexMeasureDef_748 𝒰).matrix_linear_eq_lem_9968⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.convexMeasureDef_748 𝒰).matrix_linear_eq_lem_1646 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.convexMeasureDef_748 𝒰).matrix_linear_eq_lem_1716 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.convexMeasureDef_748 𝒰).core_arithmetic_eq_lem_4674 t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.convexMeasureDef_748 𝒰).matrix_fld_26 t B⟩

namespace CoreArithmeticNs170.Closed2
variable {M : CoreArithmeticNs170.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : CoreArithmeticNs170.Closed2 𝒲)
include c
private theorem matrix_mem_lem_78 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem matrix_linear_mem_lem_966 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 A ∈ 𝒲 (ι × J) := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (matrix_mem_lem_78 c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def submodule_eq_lem_8 : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end CoreArithmeticNs170.Closed2

namespace CoreArithmeticNs170.Sub
variable {M : CoreArithmeticNs170.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem matrix_linear_eq_lem_13478 {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = IsCoreArithmeticExistsPred526 R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [IsCoreArithmeticExistsPred526]
    · simp [IsCoreArithmeticExistsPred526, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem matrix_linear_eq_lem_480 :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = IsCoreArithmeticExistsPred526 R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [IsCoreArithmeticExistsPred526]
    · simp [IsCoreArithmeticExistsPred526, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem matrix_linear_iff_lem_1110 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.convexMeasureDef_624 T = coreArithmeticDef_34 (fun _ : κ => S) ⊓ (coreArithmeticDef_34 fun _ : ι => T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap) := by
    rw [convexMeasureDef_624, matrix_linear_eq_lem_13478]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_lem_450.trans matrix_linear_iff_lem_6)))
private theorem convex_measure_eq_lem_7278 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (coreArithmeticDef_34 fun i => V i ⊓ U) = coreArithmeticDef_34 V ⊓ U.pow (Unit × κ) := by
  rw [submodule_eq_lem_58 V fun _ => U]
  congr 1
  refine Sub.ext fun x => (matrix_linear_iff_lem_6.trans ?_).trans submodule_iff_lem_6.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem abs_lt_lem_558 (S : M.Sub ι) (T : M.Sub κ) :
    T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [matrix_linear_eq_lem_13478]
  exact Sub.ext fun x =>
    matrix_linear_iff_lem_1110.trans (and_comm.trans ((matrix_linear_iff_lem_450 (f := Prod.swap)).trans matrix_linear_iff_lem_1110).symm)
open Classical in
theorem convex_measure_eq_lem_4938 (S : M.Sub ι) (U : M.Sub Unit) :
    S.convexMeasureDef_624 U = (S ⊓ U.pow ι).tensorLiouvilleDef_10 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [matrix_linear_eq_lem_480]
  refine Sub.ext fun x => matrix_linear_iff_lem_1110.trans (Iff.trans ?_
    (matrix_linear_iff_lem_450.trans (Submodule.mem_inf.trans (and_congr Iff.rfl submodule_iff_lem_6))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end CoreArithmeticNs170.Sub

namespace ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem matrix_linear_prop_lem_2532 (e : κ ≃ ι) (X : M.Sub κ) :
    matrixLinearDef_900 (M := M) (X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R e)) = matrixLinearDef_900 X := by
  classical
  have a : IsCoreArithmeticExistsPred526 R e.symm * IsCoreArithmeticExistsPred526 R e = 1 := by rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
  have b : IsCoreArithmeticExistsPred526 R e * IsCoreArithmeticExistsPred526 R e.symm = 1 := by rw [matrix_eq_lem_2946, e.symm_comp_self, matrix_eq_lem_1206]
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 a b]
  refine le_antisymm (matrix_le_lem_96 _ X) ?_
  calc matrixLinearDef_900 X = matrixLinearDef_900 ((X.map (IsCoreArithmeticExistsPred526 R e.symm)).map (IsCoreArithmeticExistsPred526 R e)) := by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, b, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ _ := matrix_le_lem_96 _ _
private theorem matrix_linear_eq_lem_11374 (S : M.Sub ι) (T : M.Sub κ) :
    matrixLinearDef_900 (M := M) (T.convexMeasureDef_624 S) = matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) := by
  rw [CoreArithmeticNs170.Sub.abs_lt_lem_558, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_13478]
  exact matrix_linear_prop_lem_2532 (Equiv.prodComm ι κ) _
private theorem convex_measure_prop_lem_72 (S : M.Sub ι) (U : M.Sub Unit) :
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 U) = matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_lem_4938, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_480]
  exact matrix_linear_prop_lem_2532 (Equiv.prodPUnit ι).symm _
end ConvexMeasureNs826

def ConvexMeasureNs826.Indep (M : ConvexMeasureNs826.{u} R) (𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_step_hyp_38994 κ,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T

namespace ConvexMeasureNs826.Indep
variable {M : ConvexMeasureNs826.{u} R} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_step_hyp_38994) : M.Indep h_step_hyp_38994 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← matrix_linear_eq_lem_11374, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem convex_measure_prop_lem_448 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_hyp_38994 Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ U.pow ι) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 U := by
  rw [← convex_measure_prop_lem_72]
  exact h S hS U hU
private theorem matrix_linear_eq_of_matrix_lem_908 {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ h_step_hyp_38994 Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    have hx' := CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 (Submodule.mem_inf.1 hx).2
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  refine core_arithmetic_le_lem_3452 le (le_of_eq ?_)
  have e1 := convex_measure_eq_of_matrix_lem_64 t (A ⊓ U.pow μ)
  have e2 := convex_measure_eq_of_matrix_lem_64 t A
  rw [inf_right_comm, convex_measure_prop_lem_448 h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    convex_measure_prop_lem_448 h c c' hA hU] at e1
  rw [convex_measure_prop_lem_448 h c c' (c.map t A hA) hU]
  linear_combination e1 - ConvexMeasureNs826.matrixLinearDef_900 U * e2
private theorem convex_measure_mem_lem_52 : ConvexMeasureNs778 (CoreArithmeticNs170.Closed2.submodule_eq_lem_8 c) (CoreArithmeticNs170.Closed2.submodule_eq_lem_8 c') := by
  refine ⟨c.bot Unit, CoreArithmeticNs170.Closed2.matrix_mem_lem_78 c Unit, c'.bot Unit, CoreArithmeticNs170.Closed2.matrix_mem_lem_78 c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    CoreArithmeticNs170.Sub.ext fun x => CoreArithmeticNs170.Sub.submodule_iff_lem_6.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, ConvexMeasureNs826.convex_measure_eq_lem_1920] using convex_measure_prop_lem_448 h c c' hU hV
theorem convex_measure_eq_of_matrix_lem_114 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_step_hyp_38994 Unit) : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun i => V i ⊓ U) = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v V ⊓ U.pow ι := by
  rw [CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, CoreArithmeticNs170.Sub.convex_measure_eq_of_matrix_lem_92, CoreArithmeticNs170.Sub.convex_measure_eq_lem_7278]
  exact matrix_linear_eq_of_matrix_lem_908 h c c' (CoreArithmeticNs170.Closed2.matrix_linear_mem_lem_966 c hV) hU _
variable {y y' z z' : M.F} (hm : M.mass_2 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ h_step_hyp_38994 Unit)
include hm hy hz
theorem measurable_eq_lem_184 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_hyp_38994 Unit) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (y ⊞₂ z) (y' ⊞₂ z') = ((FilteredRingGrading.complex_analytic_eq_lem_698 y y').prod (FilteredRingGrading.complex_analytic_eq_lem_698 z z')).map fun p => p.1 + p.2 :=
  (convex_measure_mem_lem_52 h c c').measurable_eq_lem_184 hy hz hy' hz'
theorem convex_measure_eq_lem_2210 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_hyp_38994 Unit)
    (h0 : y.integrable_integral_eq_of_tendsto_lem = y'.integrable_integral_eq_of_tendsto_lem) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (convex_measure_mem_lem_52 h c c').convex_measure_eq_lem_2210 hy hz hy' hz' hm h0
end ConvexMeasureNs826.Indep

theorem ConvexMeasureNs808.mvpoly_poly_val_le_lem {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {K : Type} [Field K]
    {M : ConvexMeasureNs826.{u} K} {Q : ConvexMeasureNs406 N → Prop} {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs808 Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I) ι S})
      fun ι _ => {S | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end PlacedTensorLiouville
