import Proofs.Matrix.MatrixMod34
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_6529
def AuxNs1328 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct4 D₀ (t₀ i) H₀ φ₀ c₀ → AuxNs200 H₀ y' s₀ → MatrixStruct4 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ AuxNs4985 ρ₀ a₀ φ₀, b * aux_sym_9701 e₁ = aux_sym_9701 e₁ * b) →
  AuxNs882 ρ₀ h_step_36782 a₀ (aux_sym_816 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_9732 ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_1100 H₀ y' s₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₁).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₁).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_7681 ρ₀ h_step_36782 a₀ (φ₀*φ₁) e₁).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 72) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q → aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X → AuxNs2478 D X α →
    l * α = α * t i → aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e' → matrixDef_334 X e' → MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) → matrixDef_334 1 φ → φ * ι' = α * ι * φ₀ →
    aux_sym_8415 H₀ H ι' X X → aux_sym_2678 H ι' s₀ s → aux_sym_10258 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : aux_sym_5046 m ℤ) A, 0 < N →
      A = (fun x => aux_sym_816 φ x + aux_sym_816 (α * ι) c₀) '' aux_sym_4831 H (aux_sym_1372 l') → ∀ x ∈ A, ∀ x' ∈ A, aux_sym_2711 (d * N) g 1 → (aux_sym_7836.aux_sym_3395 g)ᵀ * ψ * aux_sym_7836.aux_sym_3395 g = ψ →
      aux_sym_7836.aux_sym_3395 g * (1 - e') = 1 - e' → aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) * (aux_sym_3313 ρ z x * aux_sym_1372 e') = aux_sym_3313 ρ z x' * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) →
      ∃ γ ∈ D.aux_sym_5807 N, aux_sym_3395 γ * l = l * aux_sym_3395 γ ∧ aux_sym_47 γ '' A = A ∧ aux_sym_47 γ x = x' ∧
        ∀ y, aux_sym_816 l y = y → aux_sym_1372 (aux_sym_7836.aux_sym_3395 g) * (aux_sym_3313 ρ z y * aux_sym_1372 e') = aux_sym_3313 ρ z (aux_sym_47 γ y) * aux_sym_1372 e' * aux_sym_1372 (aux_sym_7836.aux_sym_3395 g)
theorem AuxNs1328.aux_sym_6542 : AuxNs1328  → auxDef_9314  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1328.coe : Coe (AuxNs1328 ) (auxDef_9314 ) := ⟨AuxNs1328.aux_sym_6542⟩
end aux_sym_6671.aux_sym_532
