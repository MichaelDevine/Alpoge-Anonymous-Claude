import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.MvPolynomial.MvpolyPolyMatrix162

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 Matrix
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_9136 AuxNs1940 aux_sym_822)
open aux_sym_3620 (E aux_sym_8606)
open aux_sym_4729.B (auxDef_6406 aux_decl_789)
open aux_sym_6671.aux_sym_10278 (aux_sym_8690 aux_decl_777)
open Module (finrank)
def aux_sym_3296 {g : ℕ} (τ : aux_sym_3628 g) (N : ℕ) : Prop := τ ∈ aux_sym_5808 g ∧ ∃ U : Set (AuxNs196 g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  aux_sym_822 τ * A.map Int.cast = A.map Int.cast * aux_sym_822 τ ∧ aux_decl_777 A ≤ N) ∧ aux_sym_822 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def aux_sym_3618 : Prop := ∀ g M, 0 < M → aux_sym_3620.aux_sym_5807 g ∣ M → aux_sym_8606 g M (E 90 M) ∧ aux_sym_3620.AuxNs4246 g M (E 90 M)
def finrankDef_46 : Prop := ∀ g M b, aux_sym_8606 g M b → aux_sym_3620.AuxNs4246 g M b → ∃ c ≤ A 30 b, ∀ (τ : aux_sym_3628 g) N, aux_sym_3296 τ N →
  ∃ k, aux_sym_9078.aux_sym_7320.AuxStruct101 M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ aux_sym_9078.aux_sym_7320.AuxNs211 M k τ ((N + 2) ^ c)
def intermediateFieldFinrankComplexDef_5 : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, aux_sym_6058 R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.aux_sym_1830 R z → aux_sym_1701 (A 3 R) z
def normDef_26 : Prop := ∀ g M 𝒯, aux_sym_9078.AuxNs5727 g M 𝒯 → ∀ (D : AuxStruct54) r τ B q p b 𝒥, W.auxDef_194 D → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_10278.aux_sym_4578 D 1 τ p b 𝒥 →
  ∀ Γ Y k f, aux_sym_10278.AuxNs5727 D Γ Y → aux_sym_10278.aux_sym_4509 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖aux_sym_10278.aux_sym_5955 D τ M b 𝒥 y‖ ^ k
def auxDef_5091 : Prop := B.auxDef_3007 fun D g _ c R => auxDef_6406 g R → ∀ τ, B.aux_sym_10258 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : aux_sym_9078.aux_sym_5458 g,
  AuxNs1940 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = aux_sym_9078.aux_sym_47 δ.1 (τ x) → ∃ γ ∈ D.aux_sym_5807 M, aux_decl_789 τ γ δ
def auxDef_663 : Prop := B.auxDef_3007 fun D _ _ c R => ∀ τ, B.aux_sym_10258 c τ → ∀ y, aux_sym_6445.aux_sym_1951 D R y → aux_sym_3296 (τ y) (A 30 R)
def auxDef_10081 (F : ℕ → ℕ) : Prop := ∀ D R, aux_sym_2788 D R → W.auxDef_194 D → (∃ g m, Nonempty (aux_sym_2281.aux_sym_280 D.L D.y₀ g m)) → aux_sym_6445.AuxNs2555 D (F R)
def auxDef_11250 : Prop := ∀ F, AuxStruct114 F → aux_sym_5021.auxDef_10986 F → aux_sym_5021.auxDef_10081 F → auxDef_10081 (aux_sym_8270 F)
def auxDef_6489 : Prop := B.auxDef_11148 → B.auxDef_4466 → B.auxDef_13765 → B.auxDef_9569 → B.auxDef_7491 → B.cardDef_82 → aux_sym_3618 → finrankDef_46 → intermediateFieldFinrankComplexDef_5 → normDef_26 → auxDef_5091 → auxDef_663 →
  ∀ F, AuxStruct114 F → aux_sym_6445.auxDef_5516 (aux_sym_8270 F)
end aux_sym_4729.AuxNs4685
