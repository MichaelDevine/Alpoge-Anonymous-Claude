import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)

structure MvpolySubgroupComplexStruct4 (D : AuxStruct54) (M : ℕ) (Λ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop where
  aux_sym_4243 : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ AuxStruct23.aux_sym_929 D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.aux_sym_4913 ∧ AuxStruct23.aux_sym_4778 D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_5591 (θ y) (θ y') → y' ∈ aux_sym_1032 (D.aux_sym_5807 M) {y}
  aux_sym_8220 : ∀ y, D.AuxNs4853 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  aux_sym_8427 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ aux_sym_1032 Λ K
def complexDef_113 : Prop := ∀ (D : AuxStruct54) M Λ k (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ), MvpolySubgroupComplexStruct4 D M Λ k θ →
  ∀ W, aux_sym_995 D M W → aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W
def complexProdDef_12 : Prop := auxDef_5044 fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : aux_sym_3583 D.n ℝ → κ → ℂ)
  (θ' : aux_sym_3583 D'.n ℝ → κ' → ℂ), MvpolySubgroupComplexStruct4 D M Λ k θ → MvpolySubgroupComplexStruct4 D' M Λ' k' θ' → ∃ h_step_23841, MvpolySubgroupComplexStruct4 E M h_step_23841 (k * k')
    (aux_sym_2838 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def matrixSubgroupComplexDef_2 : Prop := auxDef_2564 fun _ D ρ π => ∀ T, linearMapDef_109 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : aux_sym_3583 D.n ℝ → κ → ℂ), MvpolySubgroupComplexStruct4 D M Λ k θ ∧ ∀ σ y y' u, T.AuxNs1714 σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.aux_sym_2561 σ u M x x' ∧ aux_sym_5591 (fun i => σ (θ x i)) (A *ᵥ θ x')
end aux_sym_6671.aux_sym_2902
