import Proofs.Measure.MeasurableMeasureIntegralDefs12
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyMatrix194
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : AuxStruct54) {r : ℕ} [Fact r.Prime]
end
def AuxNs1020 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 32)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∃ (p : ℕ → aux_sym_3583 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ i, 0 < m i ∧ aux_sym_995 D 1 (aux_sym_47 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, aux_sym_995 D 1 y (p i) → m i ≤ {γ ∈ D.aux_sym_5807 3 | aux_sym_995 D c (aux_sym_47 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem AuxNs1020.aux_sym_6542 : AuxNs1020  → auxDef_4962  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1020.coe : Coe (AuxNs1020 ) (auxDef_4962 ) := ⟨AuxNs1020.aux_sym_6542⟩
end aux_sym_6671.aux_sym_10278
