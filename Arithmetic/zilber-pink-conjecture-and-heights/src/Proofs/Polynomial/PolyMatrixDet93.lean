import Proofs.Polynomial.PolyMatrixDet100
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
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
open aux_sym_9078 (aux_sym_3628 AuxNs196)
section
variable {D : AuxStruct54} {m : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ) (z : aux_sym_5046 m ℝ)
end
def auxDef_346 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → ∀ (D : AuxStruct54) {m : ℕ}, (Fin D.n → aux_sym_5046 m ℚ) → aux_sym_5046 m ℚ → aux_sym_5046 m ℚ → aux_sym_5046 m ℝ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) →
    (Fin 2 → aux_sym_5046 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 m).aux_decl_400 (Sₜ))) h_step_10426 aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D : AuxStruct54) ρ ψ a z y t e X q, D.n ≤ n →
  aux_sym_8586 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def AuxNs1398 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ → AuxNs11 ρ₀ h_step_36782 z₀ y₀ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 24) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 24) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (q : ℚ) =>
  ∀ D ι X t, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → ∃ m ρ ψ a z e, aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e ((X + 2) ^ c) q ∧
    aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e ((X + 2) ^ c)
theorem AuxNs1398.aux_sym_6542 : AuxNs1398  → aux_sym_5883  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1398.coe : Coe (AuxNs1398 ) (aux_sym_5883 ) := ⟨AuxNs1398.aux_sym_6542⟩
def AuxNs3838 : Prop := auxDef_346 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 48)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ aux_sym_11009 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, AuxNs11 ρ ψ z y) ∧
  (∀ B α i, AuxNs2478 D B α → ∃ e', aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e' ∧ matrixDef_334 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.aux_sym_5807 3,
    aux_sym_3395 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * aux_sym_3395 γ → aux_sym_1065 ρ ψ a (aux_sym_1372 (aux_sym_3395 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.aux_sym_5807 3, ∃ A : aux_sym_5046 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (aux_sym_7836.aux_sym_3395 A)ᵀ * ψ * aux_sym_7836.aux_sym_3395 A).trace ≤ (X + 2) ^ c ∧ aux_sym_7836.aux_sym_3395 A * a = a * aux_sym_7836.aux_sym_3395 A ∧
    ∀ x, aux_sym_1372 (aux_sym_7836.aux_sym_3395 A) * aux_sym_248 ρ x = aux_sym_248 ρ (aux_sym_47 γ x) * aux_sym_1372 (aux_sym_7836.aux_sym_3395 A)
theorem AuxNs3838.aux_sym_6542 : AuxNs3838  → AuxNs3713  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs3838.coe : Coe (AuxNs3838 ) (AuxNs3713 ) := ⟨AuxNs3838.aux_sym_6542⟩
def auxDef_8851 : Prop := auxDef_144 → AuxNs3008 → AuxNs2779 → AuxNs600 → AuxNs2640 → auxDef_4023 → AuxNs3838
def AuxNs2695 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ → aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_9554 fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q → aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, AuxNs2478 D B (α i) ∧ l i * α i = α i * t i ∧ aux_sym_1065 ρ ψ a (aux_sym_1372 (α i)) (e i) (e' i)) →
    auxDef_11276 D (aux_sym_816 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem AuxNs2695.aux_sym_6542 : AuxNs2695  → polyDef_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2695.coe : Coe (AuxNs2695 ) (polyDef_3 ) := ⟨AuxNs2695.aux_sym_6542⟩
def AuxNs1856 : Prop := ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 16) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (ψ a : aux_sym_5046 m ℚ) (X : ℕ) (u : Fin 2 → aux_sym_5046 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → matrixDef_334 X ψ → matrixDef_334 X ψ⁻¹ → matrixDef_334 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ u i ^ 2 = -1) → (∃ Q : aux_sym_5046 m ℝ, Q.PosDef ∧ (aux_sym_1372 a)ᵀ * Q = -(Q * aux_sym_1372 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → aux_sym_3628 g) (Z : Fin 2 → Set (AuxNs196 g ℤ)), (∀ i, τ i ∈ aux_sym_9078.aux_sym_5808 g ∧
    aux_sym_9078.aux_sym_822 (τ i) ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' Z i) ∧ ∀ A ∈ Z i, aux_decl_777 A ≤ (X + 2) ^ c ∧ aux_sym_9078.aux_sym_2941 A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : aux_sym_5046 m ℝ) (e : Fin 2 → aux_sym_5046 m ℚ) (B : ℕ), Q.PosDef → j * aux_sym_1372 a = aux_sym_1372 a * j → jᵀ * aux_sym_1372 ψ + aux_sym_1372 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ matrixDef_334 B (e i) ∧ j * aux_sym_1372 (e i) = aux_sym_1372 (e i) * j ∧
        j ^ 2 * aux_sym_1372 (e i) = -aux_sym_1372 (e i) ∧ Q * aux_sym_1372 (e i) = aux_sym_1372 ψ * j * aux_sym_1372 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → aux_sym_6522 a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ aux_sym_9078.aux_sym_6975 g) (Fin m ⊕ aux_sym_9078.aux_sym_6975 g) ℚ, aux_sym_9049 ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (aux_sym_9078.aux_sym_822 (τ 0)) =
          fromBlocks j 0 0 (aux_sym_9078.aux_sym_822 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem AuxNs1856.aux_sym_6542 : AuxNs1856  → auxDef_11075  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1856.coe : Coe (AuxNs1856 ) (auxDef_11075 ) := ⟨AuxNs1856.aux_sym_6542⟩
end aux_sym_6671.aux_sym_6529
