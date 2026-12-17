import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.MvPolynomial.MvpolyMatrixDet227

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_2832 (co aux_sym_10858 aux_sym_9323 aux_sym_3063)
open aux_sym_3620 (AuxNs781 E aux_sym_6058)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)

def aux_sym_5730 {g r : ℕ} (T : aux_sym_3628 (g + r)) : ℝ := ((aux_sym_2832.aux_sym_358 T).map im).det
structure AuxNs2949 (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ aux_sym_2832.aux_sym_5353 g r M, aux_sym_2832.AuxNs3229 β ∧ ∀ T ∈ aux_sym_10858 g r, ∃ s : ℂ, co M (aux_sym_9078.aux_sym_47 β.1 T) = s • co M T ∧
    s ^ (2 * a) = (aux_sym_9078.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ aux_sym_10858 g r, 1 ≤ C * (‖co M T‖ ^ 4 * aux_sym_5730 T)
  aux_sym_6938 : ∀ T₁ ∈ aux_sym_10858 g r, ∃ k ≤ b, ∃ h : MvPolynomial (aux_sym_3063 g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ aux_sym_10858 g r, ∀ i j, Real.exp |(aux_sym_9323 T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  aux_sym_554 : ∀ T₁ ∈ aux_sym_10858 g r, ∃ U : Finset (aux_sym_9078.aux_sym_6119 g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ aux_sym_10858 g r, (∀ i j, |(aux_sym_9323 T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * aux_sym_5730 T ^ (U.card + m) ≤ C
structure aux_sym_4509 (D : AuxStruct54) {κ : Type} [Fintype κ] (t : aux_sym_3583 D.n ℝ → κ → ℂ) (Λ : Set (aux_sym_5527 D.n)) (a j b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) : Prop where
  aux_sym_5811 : 0 < a ∧ 0 < j ∧ D.aux_sym_8435 𝒥 ∧ ∀ i, D.aux_sym_8435 (t · i)
  law : ∀ δ ∈ Λ, aux_sym_6671.auxDef_4889 D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (aux_sym_47 δ y) = s • t y ∧ s ^ a * 𝒥 (aux_sym_47 δ y) = D.aux_sym_9256 (aux_sym_364 D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ j))
  aux_sym_554 : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
structure AuxNs5404 (q : ℕ) (s : MvPolynomial (Fin n × Fin (aux_sym_3558 D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ), aux_sym_8367 s (F * u) = u.det ^ q * aux_sym_8367 s F
  ne : ∀ μ F, AuxNs564 D μ₀ μ F → aux_sym_8367 s (of F) ≠ 0
  law : ∀ μ F, AuxNs564 D μ₀ μ F → ∀ (γ : aux_sym_5527 n) (β : aux_sym_9078.aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), aux_sym_2832.AuxNs3229 β → aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x) →
    ∀ μ' ∈ aux_sym_94 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = aux_sym_192 β δ (e.σ μ') ∧
      aux_sym_8367 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (aux_sym_9078.den β.1 (e.σ μ').1).det * B.D.aux_sym_9256 (aux_sym_364 B.D δ) (e.σ μ').2 ^ q = aux_sym_8367 s (of F)
  idx : ∀ μ F, AuxNs564 D μ₀ μ F → ∀ t ∈ aux_sym_8744 D.L D.w ℂ 2, aux_sym_8367 s ((1 + ad D.L ℂ t)ᵀ * of F) = aux_sym_8367 s (of F)
  nm : ∀ μ F, AuxNs564 D μ₀ μ F → ∀ a, auxDef_4889 D μ₀ a → ∀ μ' ∈ aux_sym_94 D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖aux_sym_8367 s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (aux_sym_5730 (e.σ μ').1 * aux_decl_156 B.D (e.σ μ').2 ^ q) =
      ‖aux_sym_8367 s (of F)‖ ^ 2 * (aux_sym_5730 (e.σ μ).1 * aux_decl_156 B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (aux_sym_5527 B.D.n)) (Γ : Subgroup (aux_sym_5527 n)) : Prop := ∀ γ ∈ Γ, auxDef_4889 D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x
def aux_sym_4890 (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', aux_sym_4729.aux_sym_4554 b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ aux_sym_8744 D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def aux_sym_10665 (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => aux_decl_368 (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def aux_sym_5258 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def aux_decl_752 (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) (_ : AuxNs79 D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (aux_sym_5527 n) → ℕ → Prop) : Prop :=
  auxDef_9058 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, aux_sym_6058 b → a ≤ b → a' ≤ b → j ≤ b → aux_sym_4890 e b →
    AuxNs2949 g r M a b → aux_sym_4509 B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (aux_sym_2838 (co M) t) Γ b
def AuxNs6120 : Prop := auxDef_9058 fun _ _ _ _ _ _ _ e => ∃ q s, AuxNs5404 e q s
def auxDef_1705 : Prop := ∀ g M r R, AuxNs893.AuxNs34 9 g M → AuxNs893.aux_sym_9622 g r M R → ∃ a ≤ E 1 R, AuxNs2949 g r M a (E 1 R)
def auxDef_4329 : Prop := auxDef_9744 fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  aux_sym_4509 B.D (fun y => aux_sym_9078.aux_sym_9136 M (τ y)) {δ | ∃ δ' ∈ aux_sym_9078.aux_sym_472 g' M, aux_sym_4729.B.aux_decl_789 τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ aux_sym_9078.aux_sym_5808 g'
def aux_sym_1409 : Prop := auxDef_9058 fun _ _ _ _ _ _ _ e => ∀ R, aux_sym_4141 e R → aux_sym_4890 e (E 3 R)
def mvpolyComplexEvalDef : Prop := aux_decl_752 fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), AuxNs781 Set.univ δ P →
  AuxNs200 D.aux_decl_417 μ₀ Γ (E 2 (δ + b)) {μ ∈ aux_sym_94 D μ₀ | eval (Θ (e.σ μ)) P = 0}
def AuxNs5946 : Prop := aux_decl_752 fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, aux_sym_5591 (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ δ, ∀ μ₁ ∈ aux_sym_94 D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ aux_sym_10665 (e.σ '' aux_sym_94 D μ₀) u ∧
    aux_sym_5258 (e.σ '' aux_sym_94 D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ aux_sym_94 D μ₀, F μ = 0 → u (e.σ μ) = 0
def auxDef_13919 : Prop := ∀ g r M (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c h_step_4764 h_step_6179 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  aux_sym_2832.aux_sym_8606 g M c h_step_4764 → B.D.Base M θ h_step_6179 → aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (co M) θ) 𝒯 → aux_sym_5787 l x →
  aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2838 (co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) → aux_sym_4729.B.AuxNs473 (aux_sym_179 l x) (aux_sym_2838 (co M) θ) Δ → 0 < k → aux_sym_10665 (aux_sym_179 l x) u →
  aux_sym_5258 (aux_sym_179 l x) (aux_sym_2838 (co M) θ) k u → ∀ p ∈ aux_sym_179 l x, u p ≠ 0 → ∃ P, AuxNs781 Set.univ (Δ * k) P ∧ eval (aux_sym_2838 (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ aux_sym_179 l x, u z = 0 → eval (aux_sym_2838 (co M) θ z) P = 0
def aux_decl_241 : Prop := auxDef_9744 fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_178 e τ μ₀) ∧ aux_sym_2832.aux_sym_1601 𝔥 (E 2 R) ∧ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀) = aux_sym_178 e τ '' aux_sym_94 D μ₀
def auxDef_2837 : Prop := auxDef_1705 → auxDef_4329 → aux_sym_1409 → mvpolyComplexEvalDef → ∀ F, aux_sym_4729.AuxStruct114 F → auxDef_12097 F
def auxDef_6177 : Prop := auxDef_1705 → auxDef_4329 → aux_sym_1409 → AuxNs5946 → auxDef_13919 → aux_decl_241 → ∀ F, aux_sym_4729.AuxStruct114 F → auxDef_6101 F
end AuxNs5875.AuxNs399
