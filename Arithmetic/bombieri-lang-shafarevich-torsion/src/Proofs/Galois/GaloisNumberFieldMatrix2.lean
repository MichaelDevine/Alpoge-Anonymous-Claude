import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.NumberField.NumberFieldMatrixFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex NumberField
open aux_sym_2859 (aux_sym_2758 aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_8435 auxDef_13887 aux_sym_8482 aux_sym_5497 Dual)

section
variable {κ : Type} [Fintype κ]
def aux_sym_6296 (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : AuxStruct297) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def aux_sym_9507 (v : κ → ℂ) : Prop := ∃ t, aux_sym_6296 v t
def complexDef_631 (v : κ → ℂ) : ℝ := sInf {t | aux_sym_6296 v t}
end
def auxDef_6 : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, aux_sym_6296 v t → complexDef_631 v = t ∧ 0 ≤ t) ∧
    (aux_sym_9507 v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, complexDef_631 (fun i => σ (v i)) = complexDef_631 v) ∧
    ∀ (k : AuxStruct297) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = aux_sym_638 v i) →
      complexDef_631 v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * complexDef_631 v) ∧
  ∀ (K : AuxStruct297) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * complexDef_631 (fun j => (x i j : ℂ)) ≤ c

structure aux_sym_9112 {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  aux_sym_4782 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def aux_sym_10769 : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), aux_sym_9112 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_decl_224 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  aux_sym_1065 E (aux_sym_53 N fun i => ((a i : ℕ) : ℤ)) θ P
def aux_sym_3759 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, aux_sym_4578 E J θ → auxDef_13887 g E θ →
  (∀ P, ∃ c, aux_sym_1065 E (aux_sym_8482 c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', aux_decl_224 E θ M 0 a ≠ 0 → ‖aux_decl_224 E θ M 0 a'‖ ≤ b * ‖aux_decl_224 E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖aux_sym_1065 E (aux_sym_8482 c) θ P‖
def aux_sym_10678 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  aux_sym_4578 E J θ → auxDef_13887 g E θ → g ≤ Fintype.card ι → aux_sym_9507 (aux_decl_224 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ aux_sym_9507 (aux_decl_224 E θ M P)) ∧ (∀ a, aux_sym_529 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → aux_sym_9507 (aux_decl_224 E θ N P) ∧
      complexDef_631 (aux_decl_224 E θ N P) ≤ complexDef_631 (aux_decl_224 E θ M P) + c * (complexDef_631 (aux_decl_224 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |complexDef_631 (aux_decl_224 E θ M (P + Q)) + complexDef_631 (aux_decl_224 E θ M (P - Q)) - 2 * complexDef_631 (aux_decl_224 E θ M P) - 2 * complexDef_631 (aux_decl_224 E θ M Q)| ≤
        c * (complexDef_631 (aux_decl_224 E θ M 0) + 1)
def AuxNs197 : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def aux_sym_5246 : Prop := ∀ g (A : aux_sym_9078.AuxNs196 g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ∀ τ' ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_9078.toR (aux_sym_9078.aux_sym_345 A) * aux_sym_9078.aux_sym_822 τ = aux_sym_9078.aux_sym_822 τ' * aux_sym_9078.toR (aux_sym_9078.aux_sym_345 A) →
  ∃ (s : ℂ) (n : (aux_sym_9078.aux_sym_6975 g → Fin (2 * D)) → ℤ) (x : (aux_sym_9078.aux_sym_6975 g → Fin (2 * D)) → aux_sym_9078.aux_sym_6975 g → ℤ), s ≠ 0 ∧ ∀ y,
    s * aux_sym_9078.aux_sym_7320.auxDef_4665 τ' ((D : ℝ)⁻¹ • aux_sym_9078.toR (aux_sym_9078.aux_sym_345 A) *ᵥ y) =
      ∑ m, aux_sym_2758 (n m / (8 * D ^ 4)) * aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 (2 * D ^ 2) (x m)) (aux_sym_9078.aux_sym_7320.auxDef_4665 τ) y
def aux_sym_7669 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = aux_sym_2859.aux_sym_4062 φ *ᵥ x ∧ (f' x : ι → ℝ) = aux_sym_2859.aux_sym_4062 φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (aux_sym_2859.aux_sym_4062 φ)ᵀ * Q = Q * aux_sym_2859.aux_sym_4062 φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def aux_sym_11007 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_9507 (aux_sym_9078.aux_sym_9136 M τ) →
  ∃ (𝒜 : Submodule ℚ (aux_sym_9078.aux_sym_6975 g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ aux_sym_9507 (aux_sym_10735 M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : aux_sym_529 a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ complexDef_631 (aux_sym_10735 M τ x) + c * (complexDef_631 (aux_sym_9078.aux_sym_9136 M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → aux_sym_9507 (aux_sym_10735 N τ x) ∧ complexDef_631 (aux_sym_10735 N τ x) ≤ B x x + c * (complexDef_631 (aux_sym_9078.aux_sym_9136 M τ) + 1)) ∧
      ∀ φ : aux_sym_9078.AuxNs196 g ℤ, aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR (aux_sym_9078.aux_sym_345 φ) = aux_sym_9078.toR (aux_sym_9078.aux_sym_345 φ) * aux_sym_9078.aux_sym_822 τ → ∃ y : 𝒜,
        (y : aux_sym_9078.aux_sym_6975 g → ℝ) = aux_sym_9078.toR (aux_sym_9078.aux_sym_345 φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def aux_sym_918 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  aux_sym_8435 E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ aux_sym_1914 E J w → 60 * R * aux_sym_1914 E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def aux_sym_3199 : Prop := ∀ (K : AuxStruct297) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, complexDef_631 (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def matrixComplexDef_29 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (aux_sym_1065 E (aux_sym_53 N a) θ (((j : ℝ) / N) • w)) =
    s * aux_sym_1065 E (aux_sym_53 N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + aux_sym_529 c))) ∧
  ∀ a b, σ (aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2)) = aux_sym_2758 (aux_sym_165 E (aux_sym_53 N (u *ᵥ a)) (aux_sym_53 N (u *ᵥ b)) / 2)
def aux_sym_7320 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : AuxStruct297) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), aux_sym_4578 E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * aux_sym_1914 E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, matrixComplexDef_29 E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → aux_sym_9507 (aux_decl_224 E θ N ((t : ℝ) • w)) ∧ complexDef_631 (aux_decl_224 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖aux_sym_1065 E (aux_sym_8482 h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * aux_sym_1065 E (y i) θ (((j : ℝ) / 2 ^ n) • w + aux_sym_529 a) = 0
def aux_sym_2948 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, aux_sym_8435 E J (f i)) →
  IsLeast (aux_sym_5497 J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + aux_sym_529 a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def auxDef_3761 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def numberFieldFinrankDef_47 : Prop := ∃ c : ℕ, ∀ (k : AuxStruct297) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def aux_decl_881 : Prop := aux_sym_9078.auxDef_369 → aux_sym_9078.auxDef_12687 → aux_sym_9078.aux_sym_7320.aux_sym_10825 → aux_sym_9078.aux_sym_7320.aux_sym_8878 → aux_sym_9078.aux_sym_7320.aux_sym_6404 → aux_sym_2859.aux_sym_10280 → aux_sym_2859.aux_sym_11020 → auxDef_1639 → auxDef_6 → aux_sym_3759 → aux_sym_11007 → aux_sym_7320 → aux_sym_2948 → auxDef_146

end aux_sym_2832.aux_sym_7288
