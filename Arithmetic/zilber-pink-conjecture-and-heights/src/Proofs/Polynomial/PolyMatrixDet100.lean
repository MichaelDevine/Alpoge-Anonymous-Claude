import Proofs.Matrix.MatrixDetSubmodule37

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
def aux_sym_248 (x : aux_sym_3583 D.n ℝ) : aux_sym_5046 m ℝ := ∑ k, x k • aux_sym_1372 (ρ k)
def Lift (h : aux_sym_5046 D.n ℝ) (A : aux_sym_5046 m ℝ) : Prop := Aᵀ * aux_sym_1372 ψ * A = aux_sym_1372 ψ ∧ A * aux_sym_1372 a = aux_sym_1372 a * A ∧ ∀ x, A * aux_sym_248 ρ x = aux_sym_248 ρ (h *ᵥ x) * A
structure aux_sym_8586 (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (e : Fin 2 → aux_sym_5046 m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : auxDef_194 D ∧ y ∈ D.X ∧ |(aux_sym_9261 D.L ℤ).det| ≤ X ∧ ∀ i, aux_sym_816 (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ AuxNs11 ρ ψ z y
  aux_sym_947 : ∀ c : aux_sym_5046 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  aux_sym_5619 : ∀ i (c : aux_sym_5046 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, matrixDef_334 X (ρ k)) ∧ matrixDef_334 X ψ ∧ matrixDef_334 X ψ⁻¹ ∧ matrixDef_334 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, matrixDef_334 X (t i) ∧ matrixDef_334 X (e i)
  aux_sym_752 : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v → (aux_sym_248 ρ v ^ 2 * aux_sym_1372 (e i)).trace = q * aux_sym_8639 D y v) ∧
    ∀ v, |(aux_sym_248 ρ v ^ 2).trace| ≤ X * aux_sym_8639 D y v
def aux_sym_6097 {D₀ : AuxStruct54} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → aux_sym_5046 m₀ ℚ) (h_step_36782 a₀ : aux_sym_5046 m₀ ℚ) (z₀ : aux_sym_5046 m₀ ℝ)
    (e₀ : Fin 2 → aux_sym_5046 m₀ ℚ) (e : Fin 2 → aux_sym_5046 m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] aux_sym_5046 m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (matrixDef_334 1 b.1 → matrixDef_334 X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * h_step_36782 = h_step_36782 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (aux_sym_1372 a₀) P → z = Polynomial.aeval (aux_sym_1372 (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def aux_sym_1065 (h : aux_sym_5046 D.n ℝ) (e e' : aux_sym_5046 m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ aux_sym_1372 e' * A = A * aux_sym_1372 e
def aux_sym_3313 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 m ℝ := (2 : ℝ) • aux_sym_248 ρ y + z
def matrixDef_45 {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : aux_sym_5046 m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : aux_sym_5046 m ℤ), 0 < N → 3 ∣ N →
  aux_sym_2711 (d * N) g 1 → (aux_sym_7836.aux_sym_3395 g)ᵀ * ψ * aux_sym_7836.aux_sym_3395 g = ψ → aux_sym_7836.aux_sym_3395 g * (1 - e) = 1 - e →
  (∀ c, aux_sym_9701 c ∈ AuxNs4985 ρ a φ → e * c * e * aux_sym_7836.aux_sym_3395 g = aux_sym_7836.aux_sym_3395 g * (e * c * e)) → ∃ (G : aux_sym_5046 m ℤ) (γ : aux_sym_5527 D.n), aux_sym_2711 N G 1 ∧ aux_sym_2711 N γ.1 1 ∧
    Lift ρ ψ a (aux_sym_1372 (aux_sym_3395 γ)) (aux_sym_1372 (aux_sym_7836.aux_sym_3395 G)) ∧ aux_sym_7836.aux_sym_3395 G * e = aux_sym_7836.aux_sym_3395 g * e ∧ (∀ c ∈ AuxNs4985 ρ a φ, c * aux_sym_9701 (aux_sym_7836.aux_sym_3395 G) = aux_sym_9701 (aux_sym_7836.aux_sym_3395 G) * c) ∧
      ∃ γ', aux_sym_3395 γ * φ = φ * γ'
end
def auxDef_4789 (P : ℕ → ∀ (D : AuxStruct54) {m : ℕ}, (Fin D.n → aux_sym_5046 m ℚ) → aux_sym_5046 m ℚ → aux_sym_5046 m ℚ → aux_sym_5046 m ℝ → aux_sym_3583 D.n ℝ → (Fin 2 → aux_sym_5046 D.n ℚ) →
    (Fin 2 → aux_sym_5046 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : AuxStruct54) ρ ψ a z y t e X q, D.n ≤ n →
  aux_sym_8586 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def aux_sym_5883 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ → AuxNs11 ρ₀ h_step_36782 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → ∃ m ρ ψ a z e, aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e ((X + 2) ^ c) q ∧
    aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e ((X + 2) ^ c)
def AuxNs3713 : Prop := auxDef_4789 fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ aux_sym_11009 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, AuxNs11 ρ ψ z y) ∧
  (∀ B α i, AuxNs2478 D B α → ∃ e', aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e' ∧ matrixDef_334 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.aux_sym_5807 3,
    aux_sym_3395 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * aux_sym_3395 γ → aux_sym_1065 ρ ψ a (aux_sym_1372 (aux_sym_3395 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.aux_sym_5807 3, ∃ A : aux_sym_5046 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (aux_sym_7836.aux_sym_3395 A)ᵀ * ψ * aux_sym_7836.aux_sym_3395 A).trace ≤ (X + 2) ^ c ∧ aux_sym_7836.aux_sym_3395 A * a = a * aux_sym_7836.aux_sym_3395 A ∧
    ∀ x, aux_sym_1372 (aux_sym_7836.aux_sym_3395 A) * aux_sym_248 ρ x = aux_sym_248 ρ (aux_sym_47 γ x) * aux_sym_1372 (aux_sym_7836.aux_sym_3395 A)
def auxDef_6163 : Prop := auxDef_144 → AuxNs1720 → auxDef_4082 → auxDef_961 → auxDef_5048 → auxDef_4023 → AuxNs3713
def polyDef_3 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q → aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, AuxNs2478 D B (α i) ∧ l i * α i = α i * t i ∧ aux_sym_1065 ρ ψ a (aux_sym_1372 (α i)) (e i) (e' i)) →
    auxDef_11276 D (aux_sym_816 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def auxDef_8066 : Prop := auxDef_144 → auxDef_8510 → AuxNs3713 → polyDef_3
def aux_sym_6522 {m : ℕ} (a : aux_sym_5046 m ℚ) (u : Fin 2 → aux_sym_5046 m ℝ) (j : aux_sym_5046 m ℝ) (e : Fin 2 → aux_sym_5046 m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (aux_sym_1372 (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, aux_sym_1372 (e i) *ᵥ v = v → aux_sym_1372 (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def auxDef_7525 : Prop := auxDef_4789 fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0) → ∃ u : Fin 2 → aux_sym_5046 m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {aux_sym_1372 a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ aux_sym_11009 D ∧ h i *ᵥ y = x ∧
    aux_sym_1065 ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → aux_sym_6522 a u (aux_sym_3313 ρ z x) e'
def auxDef_13100 : Prop := auxDef_144 → AuxNs3713 → auxDef_7525
def auxDef_11075 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : aux_sym_5046 m ℚ) (X : ℕ) (u : Fin 2 → aux_sym_5046 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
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
def auxDef_10730 : Prop := ∀ D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, AuxStruct249 (D := D₀) (m := m₀) ρ₀ h_step_36782 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct4 D₀ (t₀ i) H₀ φ₀ c₀ → AuxNs200 H₀ y' s₀ → MatrixStruct4 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ AuxNs4985 ρ₀ a₀ φ₀, b * aux_sym_9701 e₁ = aux_sym_9701 e₁ * b) →
  AuxNs882 ρ₀ h_step_36782 a₀ (aux_sym_816 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → aux_sym_8586 (m := m) ρ ψ a z (aux_sym_816 ι y₀) t e X q → aux_sym_6097 ρ ψ a z ι ρ₀ h_step_36782 a₀ z₀ e₀ e X → AuxNs2478 D X α →
    l * α = α * t i → aux_sym_1065 ρ ψ a (aux_sym_1372 α) (e i) e' → MatrixStruct4 D l H φ (aux_sym_816 (α * ι) c₀) → matrixDef_334 1 φ → φ * ι' = α * ι * φ₀ → aux_sym_8415 H₀ H ι' X X →
    aux_sym_2678 H ι' s₀ s → aux_sym_10258 H X (s j) l' → MatrixStruct4 H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ matrixDef_334 d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ aux_sym_9701 e'' ∈ AuxNs4985 ρ a (φ * φ') ∧ (∀ x, aux_sym_4416 ρ (aux_sym_9701 (φ * φ') *ᵥ x) * aux_sym_9701 e'' = 0 → x = 0) ∧
      matrixDef_45 ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ aux_sym_4831 H (aux_sym_1372 l'), ∀ b ∈ AuxNs4985 ρ a (φ * φ'), aux_sym_9701 e'' * b * aux_sym_9701 e'' * aux_sym_4416 ρ (aux_sym_135 (aux_sym_816 φ x + aux_sym_816 (α * ι) c₀)) =
        aux_sym_4416 ρ (aux_sym_135 (aux_sym_816 φ x + aux_sym_816 (α * ι) c₀)) * (aux_sym_9701 e'' * b * aux_sym_9701 e'')
def auxDef_11188 : Prop := auxDef_961 → submoduleDef_31 → AuxNs3713 → auxDef_10730
def auxDef_10477 : Prop := auxDef_144 → AuxNs1720 → auxDef_4082 → auxDef_961 → auxDef_5048 → auxDef_4023 → auxDef_3028 → auxDef_2938 → aux_sym_5883 → AuxNs3713 → polyDef_3 → auxDef_7525 → auxDef_11075 → auxDef_8314 → auxDef_10730 → auxDef_9238

end aux_sym_6671.aux_sym_6529
