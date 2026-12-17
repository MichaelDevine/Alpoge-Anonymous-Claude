import Proofs.MvPolynomial.MvpolyMatrixDet193
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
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
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9136 aux_sym_9036 toR aux_sym_345 aux_sym_2941 AuxNs1460)
open MvPolynomial
section
variable {g : ℕ}
variable (D : AuxStruct54) (l : aux_sym_5046 D.n ℚ) (r : Fin D.n → AuxNs196 g ℚ) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g)
end
def detDef_19 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.aux_sym_10314.AuxStruct232) (P : ℕ → ℚ → ∀ (D : AuxStruct54) {g : ℕ}, aux_sym_5046 D.n ℚ → (Fin D.n → AuxNs196 g ℚ) → (aux_sym_3583 D.n ℝ → aux_sym_3628 g) → ℕ → Prop) : Prop :=
  ∀ n g q, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 (Sₜ)))) h_step_10426 aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D : AuxStruct54) l r τ B, D.n ≤ n → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ (B : ℕ) → aux_sym_8690 (g := g) D l r τ B q → P c q D l r τ B
def AuxNs1692 : Prop := ∀ g, aux_sym_4729.aux_sym_10314.AuxNs1460 (aux_sym_4729.aux_sym_10314.aux_sym_326 8) (aux_sym_4729.aux_sym_10314.aux_sym_10453 g) fun M => (aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 M)) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun b => b > 0 ∧ aux_sym_8984 g M b) ∧ ∀ δ : aux_sym_9078.aux_sym_5458 g, aux_sym_9078.AuxNs1940 (2 * M ^ 2) δ.1 1 → δ ∈ aux_sym_9078.aux_sym_472 g M
theorem AuxNs1692.aux_sym_6542 : AuxNs1692  → auxDef_3514  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1692.coe : Coe (AuxNs1692 ) (auxDef_3514 ) := ⟨AuxNs1692.aux_sym_6542⟩
def AuxNs6013 : Prop := ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (ψ e : aux_sym_5046 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → matrixDef_334 B ψ → matrixDef_334 B ψ⁻¹ → matrixDef_334 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (aux_sym_6975 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (aux_sym_6975 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ aux_sym_9049 ((B + 2) ^ c) σ ∧ aux_sym_9049 ((B + 2) ^ c) σ'
theorem AuxNs6013.aux_sym_6542 : AuxNs6013  → auxDef_3028  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6013.coe : Coe (AuxNs6013 ) (auxDef_3028 ) := ⟨AuxNs6013.aux_sym_6542⟩
def AuxNs2074 : Prop := ∀ m, aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (Q A : aux_sym_5046 m ℝ) (U : Set (aux_sym_5046 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (aux_sym_9078.matrixDef_73 u)ᵀ * Q = -(Q * aux_sym_9078.matrixDef_73 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, aux_sym_1830 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem AuxNs2074.aux_sym_6542 : AuxNs2074  → submoduleRingHomComplexDef_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs2074.coe : Coe (AuxNs2074 ) (submoduleRingHomComplexDef_3 ) := ⟨AuxNs2074.aux_sym_6542⟩
def AuxNs6345 : Prop := detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 24)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c _ D g l r τ B => (∀ i j, ∃ f, D.aux_sym_8435 f ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ y i j = f y) ∧
  Set.InjOn τ (aux_sym_4831 D (aux_sym_1372 l)) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), (∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ Λ : aux_sym_3628 g, Λ.det ≠ 0 ∧
    aux_sym_9036 (τ x) * (1 + ∑ k, D.co y x k • aux_sym_9701 (r k)) = Λ * aux_sym_9036 (τ y)) ∧ ∀ Z, AuxNs5263 D Z y → (∃ δ : aux_sym_9078.aux_sym_5458 g, ∀ i j,
      |aux_sym_822 (aux_sym_9078.aux_sym_47 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (aux_sym_5458 D Z y → ∃ U : Set (AuxNs196 g ℤ), aux_sym_822 (τ y) ∈ Submodule.span ℝ (aux_sym_9078.matrixDef_73 '' U) ∧
        ∀ A ∈ U, aux_sym_2941 A ∧ aux_decl_777 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
theorem AuxNs6345.aux_sym_6542 : AuxNs6345  → detSubmoduleSumDef  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6345.coe : Coe (AuxNs6345 ) (detSubmoduleSumDef ) := ⟨AuxNs6345.aux_sym_6542⟩
def auxDef_9816 : Prop := aux_sym_4729.aux_sym_10314.auxDef_12687 → AuxNs3008 → AuxNs2779 → AuxNs600 → AuxNs6345
def AuxNs4903 : Prop := ∀ n g q, aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q))) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (p : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q))) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (b : ℕ) => 0 < p ∧ 0 < b ∧ ∀ (D : AuxStruct54) l r τ B, D.n ≤ n → auxDef_194 D → aux_sym_8690 (g := g) D l r τ B q →
  ∃ 𝒥, D.aux_sym_8435 𝒥 ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = ((τ y).map im).det ^ b
theorem AuxNs4903.aux_sym_6542 : AuxNs4903  → auxDef_3082  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4903.coe : Coe (AuxNs4903 ) (auxDef_3082 ) := ⟨AuxNs4903.aux_sym_6542⟩
def AuxNs5039 : Prop := detDef_19 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, AuxNs5727 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : aux_sym_9078.aux_sym_5458 g,
  aux_sym_9078.AuxNs1940 N δ.1 1 ∧ ∀ y ∈ D.X, τ (aux_sym_47 γ y) = aux_sym_9078.aux_sym_47 δ.1 (τ y)
theorem AuxNs5039.aux_sym_6542 : AuxNs5039  → auxDef_9595  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5039.coe : Coe (AuxNs5039 ) (auxDef_9595 ) := ⟨AuxNs5039.aux_sym_6542⟩
def AuxNs6007 : Prop := ∀ g, aux_sym_4729.aux_sym_10314.AuxNs1460 (aux_sym_4729.aux_sym_10314.aux_sym_326 48) (aux_sym_4729.aux_sym_10314.aux_sym_10453 g) fun M => ∀ (D : AuxStruct54) r τ B q p b 𝒥, auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (aux_sym_9136 (M * N) (τ y)) P) ∈ D.aux_sym_4913) ∧
    ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖aux_sym_5955 D τ M b 𝒥 y‖ ^ k
theorem AuxNs6007.aux_sym_6542 : AuxNs6007  → auxDef_9806  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs6007.coe : Coe (AuxNs6007 ) (auxDef_9806 ) := ⟨AuxNs6007.aux_sym_6542⟩
section
variable {g : ℕ} (D : AuxStruct54) (τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g) (M p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (Γ : Subgroup (aux_sym_5527 D.n)) (B c : ℕ)
end
end aux_sym_6671.aux_sym_10278
