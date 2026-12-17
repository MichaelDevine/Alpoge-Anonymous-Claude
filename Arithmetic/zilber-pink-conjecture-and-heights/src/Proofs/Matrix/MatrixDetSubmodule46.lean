import Proofs.Galois.GaloisDerivationMvpoly
import Proofs.Matrix.MatrixDetSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.W
open Matrix Complex Filter Topology
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
variable (D : AuxStruct54)

def aux_sym_11009 : Set (aux_sym_5046 D.n ℝ) := connectedComponentIn {g | aux_sym_4497 D g} 1
def aux_sym_2804 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℝ := ‖f y‖ * √(aux_decl_156 D y ^ k)
def aux_sym_995 (r : ℝ) (x y : aux_sym_3583 D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.aux_sym_6532 y *ᵥ (x - y) ≤ r ^ 2
def aux_sym_4831 (t : aux_sym_5046 D.n ℝ) : Set (aux_sym_3583 D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def aux_sym_7106 (r : ℝ) (h t t' : aux_sym_5046 D.n ℝ) : Prop := ∃ u ∈ aux_sym_11009 D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure AuxStruct113 (t : Fin 2 → aux_sym_5046 D.n ℝ) (Ω : Set (aux_sym_3583 D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → aux_sym_5046 D.n ℝ)
    (K : ι → ι → Set (aux_sym_3583 D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ aux_sym_4831 D (l a), ∃ h ∈ aux_sym_11009 D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ aux_sym_11009 D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ aux_sym_7106 D r h (t i) (l a)
  aux_sym_5198 : ∀ h ∈ aux_sym_11009 D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → aux_sym_7106 D η h (t 0) (l a) → aux_sym_7106 D η h (t 1) (l b) →
    ∀ x ∈ aux_sym_4831 D (l a) ∩ aux_sym_4831 D (l b), aux_sym_995 D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, aux_sym_995 D r x' x
  sub : ∀ a b, K a b ⊆ aux_sym_4831 D (l a) ∩ aux_sym_4831 D (l b)
def auxDef_10267 : Prop := ∀ (D : AuxStruct54) (t : Fin 2 → aux_sym_5046 D.n ℝ) (η : ℝ), (∀ i, aux_sym_4497 D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → aux_sym_3583 D.n ℝ → ℂ), AuxStruct113 D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ aux_sym_11009 D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | aux_sym_995 D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ aux_sym_4831 D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.aux_sym_9256 (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.aux_sym_8435 (f a) ∧ ∀ y ∈ aux_sym_4831 D (l a), aux_sym_2804 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.aux_sym_8435 u ∧ (∀ y ∈ D.X, aux_sym_2804 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.aux_sym_9256 (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ aux_sym_4831 D (l a), (∀ x, aux_sym_995 D 1 x y → x ∈ Ω) → aux_sym_2804 D k (u - f a) y ≤ 1 / 2
def auxDef_11092 : Prop := ∀ n, ∃ c : ℕ, ∀ D : AuxStruct54, D.n ≤ n → ∀ t k f (r : ℝ), aux_sym_4497 D t → t * t = 1 → D.aux_sym_8435 f → 0 < k → 0 ≤ r →
  (∀ y ∈ aux_sym_4831 D t, aux_sym_2804 D k f y ≤ 1) → ∀ x ∈ aux_sym_4831 D t, ∀ y ∈ aux_sym_4831 D t, aux_sym_995 D r x y → |aux_sym_2804 D k f x - aux_sym_2804 D k f y| ≤ c * k * r
def aux_sym_10481 (D' : AuxStruct54) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def auxDef_2554 : Prop := ∀ D₀ m ρ ψ a z t₀ e, auxDef_194 D₀ → Pair D₀ m ρ ψ a z t₀ e → auxDef_1415 D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : AuxStruct54, Fin 2 → aux_sym_5046 D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, aux_sym_4497 p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ), aux_sym_10481 p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ auxDef_2239 D, ω * t i = t i * ω) ∧ aux_sym_1372 (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × aux_sym_5046 D.n ℚ // matrixDef_334 ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.AuxNs199 D α ∧ aux_sym_1372 α ∈ aux_sym_11009 D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, aux_sym_1372 q.1.2 * g = g * l q) ∧ AuxStruct113 p.1 p.2 {y ∈ p.1.X | AuxNs5263 D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ aux_sym_4831 p.1 (l q) ∩ aux_sym_4831 p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.AuxStruct232 (g *ᵥ y) N}
def auxDef_650 : Prop := ∀ n, ∃ c : ℕ, ∀ D : AuxStruct54, D.n ≤ n → auxDef_194 D → ∀ (t : aux_sym_5046 D.n ℚ) (B k κ : ℕ) f, D.AuxNs199 D t → t * t = 1 →
  matrixDef_334 B t → |(aux_sym_9261 D.L ℤ).det| ≤ B → 0 < k → D.aux_sym_8435 f → (∀ y ∈ aux_sym_4831 D (aux_sym_1372 t), aux_sym_2804 D k f y ≤ 1 ∧ ∀ γ ∈ D.aux_sym_5807 B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ aux_sym_4831 D (aux_sym_1372 t), ¬ AuxNs5263 D ((B + k + κ + 2) ^ c) y → aux_sym_2804 D k f y ≤ Real.exp (-κ)
def aux_sym_3402 : Prop := ∀ (D₁ : AuxStruct54) (t₁ : aux_sym_5046 D₁.n ℝ) (P : aux_sym_5046 D₁.n ℝ), aux_sym_4497 D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (aux_sym_3583 D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : AuxStruct54) g (X Z k : ℕ) f, auxDef_194 D → aux_sym_10481 D₁ D g →
    (∀ ω : aux_sym_5046 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)) → |(aux_sym_9261 D.L ℤ).det| ≤ X → 0 < k → D₁.aux_sym_8435 f →
    (∀ y ∈ aux_sym_4831 D₁ t₁, aux_sym_2804 D₁ k f y ≤ 1) → ∀ x ∈ aux_sym_4831 D₁ t₁, AuxNs5263 D Z (g *ᵥ x) →
      ∃ y ∈ aux_sym_4831 D₁ t₁, AuxNs5263 D ((X + 2) ^ c) (g *ᵥ y) ∧ aux_sym_2804 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D₁ k f y
def AuxNs173 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, aux_sym_1830 B (s * x i)
def aux_sym_10258 (B : ℕ) (t l : aux_sym_5046 D.n ℚ) : Prop := matrixDef_334 B l ∧ ∃ α, D.AuxNs199 D α ∧ aux_sym_1372 α ∈ aux_sym_11009 D ∧ l * α = α * t
def aux_sym_5458 (B : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := AuxNs5263 D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.AuxStruct232 y N
def aux_sym_2678 {D₀ : AuxStruct54} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ auxDef_2239 D, ω * t i = t i * ω
def auxDef_12462 : Prop := ∀ D₀ m ρ ψ a z t₀ e, auxDef_194 D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, auxDef_194 D → D.n ≤ n →
  aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → ∃ fr : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ,
    (∀ (D₁ : AuxStruct54) g (t₁ : Fin 2 → aux_sym_5046 D₁.n ℝ), aux_sym_10481 D₁ D g → (∀ i, aux_sym_1372 (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = aux_sym_816 ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → aux_sym_5046 D.n ℚ) (l₁ : Fin 2 → aux_sym_5046 D₁.n ℝ) y,
      h ∈ aux_sym_11009 D₁ → (∀ i, aux_sym_10258 D B (t i) (l i) ∧ aux_sym_1372 (l i) * g = g * l₁ i ∧ aux_sym_7106 D₁ η h (t₁ i) (l₁ i) ∧ aux_sym_816 (l i) y = y) → aux_sym_5458 D B y →
        AuxNs173 ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, aux_sym_10258 D B (t i) l → (∀ y, aux_sym_816 l y = y → aux_sym_5458 D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.aux_sym_5807 3, AuxNs173 ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (aux_sym_47 γ y), D.aux_sym_9256 (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → aux_sym_3583 D.n ℝ → ℂ,
        (∀ f, (D.aux_sym_8435 f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.aux_sym_5807 M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l),
            f (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.aux_sym_8435 f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (aux_sym_4831 D (aux_sym_1372 l))) ∧
        ∀ B', B ≤ B' → ∀ y, aux_sym_816 l y = y → aux_sym_5458 D B' y →
          AuxNs173 ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def complexDef_426 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : AuxStruct54) (X M : ℕ), D.n ≤ n → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : aux_sym_3583 D.n ℝ → Fin r → ℂ,
    (∀ f, D.AuxStruct153 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_9078.aux_sym_5591 (z y) (z y') → ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y) ∧
    (∀ y, D.AuxNs4853 y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ aux_sym_3558 D.L D.y₀
def linIndepComplexDef_14 (S : aux_sym_10109) : Prop := ∀ D₀ m ρ ψ a z t₀ e, auxDef_194 D₀ → Pair D₀ m ρ ψ a z t₀ e → auxDef_1415 D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.AuxStruct153 M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), aux_sym_4529 D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, aux_sym_10258 D B (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D B y → z y ≠ 0 → AuxNs173 ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.AuxStruct153 M k f → (∀ l y, aux_sym_10258 D ((X + M + k + 2) ^ c) (t 0) l → aux_sym_816 l y = y → aux_sym_5458 D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end aux_sym_6671.W
