import Proofs.MvPolynomial.MvpolyMatrixFinrank21
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyMatrix194
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open scoped Classical
def AuxNs2645 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 48)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, aux_sym_6166 D (D.aux_sym_5807 3) k₀ u₀ ∧ (∀ y ∈ D.X, aux_sym_2804 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, AuxNs5727 D Γ Y → aux_sym_10258 D B (t i) l → aux_sym_4509 D Γ l k f → (∃ C', ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (aux_sym_2804 D k f '' aux_sym_4831 D (aux_sym_1372 l)) C → ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * aux_sym_2804 D (k₀ + k) (u₀ * f) y)
theorem AuxNs2645.aux_sym_6542 : AuxNs2645  → expLogDef_13  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2645.coe : Coe (AuxNs2645 ) (expLogDef_13 ) := ⟨AuxNs2645.aux_sym_6542⟩
def AuxNs5313 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 16)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X y t => aux_sym_6058 D ∧ AuxNs5263 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0) ∧
  ∀ i, D.AuxNs199 D (t i) ∧ t i * t i = 1 ∧ aux_sym_816 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, aux_sym_10258 D B (t i) l → D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 ((X + B + 2) ^ c) l
theorem AuxNs5313.aux_sym_6542 : AuxNs5313  → submoduleDef_12  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5313.coe : Coe (AuxNs5313 ) (submoduleDef_12 ) := ⟨AuxNs5313.aux_sym_6542⟩
def AuxNs3180 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 8)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ B α y T, D.AuxNs199 D α → matrixDef_334 B α → aux_sym_4497 D (aux_sym_1372 α) ∧ D.AuxNs199 D α⁻¹ ∧ matrixDef_334 ((X + B + 2) ^ c) α⁻¹ ∧
  (AuxNs5263 D T y → AuxNs5263 D ((X + B + T + 2) ^ c) (aux_sym_816 α y)) ∧ (aux_sym_5458 D T y → aux_sym_5458 D ((X + B + T + 2) ^ c) (aux_sym_816 α y)) ∧
    (B = 1 → matrixDef_334 1 α⁻¹ → (AuxNs5263 D T y → AuxNs5263 D T (aux_sym_816 α y)) ∧ (aux_sym_5458 D T y → aux_sym_5458 D T (aux_sym_816 α y)))
theorem AuxNs3180.aux_sym_6542 : AuxNs3180  → auxDef_5151  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3180.coe : Coe (AuxNs3180 ) (auxDef_5151 ) := ⟨AuxNs3180.aux_sym_6542⟩
end aux_sym_6671.aux_sym_6529
