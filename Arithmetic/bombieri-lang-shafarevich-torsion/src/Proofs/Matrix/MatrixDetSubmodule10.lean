import Proofs.Matrix.MatrixDetComplex32
import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.MvPolynomial.MvpolyPolyMatrix59
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665
open Matrix Complex Filter Topology Metric
open aux_sym_9078 (aux_sym_5591 ex)
open aux_sym_9078.aux_sym_5475 (AuxNs14 aux_sym_10288 matrixDef_329 aux_sym_1133 AuxNs1017)

section
variable (D : AuxStruct54)
def aux_sym_364 (γ : aux_sym_5527 D.n) : aux_sym_5046 D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def aux_sym_4497 (g : aux_sym_5046 D.n ℝ) : Prop := N.AuxNs120 D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def aux_sym_6806 (x : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def aux_decl_156 (y : aux_sym_3583 D.n ℝ) : ℝ := ‖D.aux_sym_9256 (aux_sym_6806 D y) y‖
def aux_sym_5701 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * aux_decl_156 D y ^ k ≤ C
def aux_sym_120 (γ : aux_sym_5527 D.n) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ := f (aux_sym_47 γ y) / D.aux_sym_9256 (aux_sym_364 D γ) y ^ k
def aux_sym_9538 (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := ∀ (a : D.AuxNs3719), ∀ x ∈ D.X, ∀ j (y : ℝ → aux_sym_3583 D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.aux_sym_1065 (a.aux_sym_4347 (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.aux_sym_9256 (D.e2 (a.aux_sym_4347 (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def AuxNs1402 (a : D.AuxNs3719) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y → ε * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ k ≤ ‖f y‖
structure SubmoduleStruct6 (a : D.AuxNs3719) (x h : aux_sym_3583 D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  aux_sym_9805 : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  aux_sym_7837 : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => aux_sym_8218 (aux_sym_7755 (a.N j)))
end

def auxDef_10560 : Prop := ∀ D : AuxStruct54,
  (∀ g, N.AuxNs120 D g → ∀ x ∈ D.X, ∀ y, N.complexDef_122 D g x y → D.aux_sym_9256 g x ≠ 0 ∧ (∀ g', D.aux_sym_9256 (g' * g) x = D.aux_sym_9256 g' y * D.aux_sym_9256 g x) ∧
    aux_decl_156 D y * ‖D.aux_sym_9256 g x‖ ^ 2 = ‖D.aux_sym_9256 (aux_sym_6806 D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, aux_sym_4497 D g → aux_sym_4497 D g⁻¹ ∧ ∀ y ∈ D.X, N.complexDef_122 D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_4497 D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → aux_decl_156 D x * aux_decl_156 D y < ‖D.aux_sym_9256 (aux_sym_6806 D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < aux_decl_156 D y ∧ aux_decl_156 D y ≤ 1 ∧ ‖y‖ * aux_decl_156 D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * aux_decl_156 D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, aux_sym_4497 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def complexNormDef_28 : Prop := ∀ (D : AuxStruct54) (β : ℂ → aux_sym_3583 D.n ℝ), Set.MapsTo β AuxNs14 D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) AuxNs14 → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ AuxNs14, ‖β u‖ ≤ C * aux_sym_10288 u ^ c
def eventuallyNhdsFilterDef : Prop := ∀ (D : AuxStruct54) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (aux_sym_3583 D.n ℝ)), 0 < c → D.aux_sym_5787 U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.aux_sym_179 U y₁ ∧ D.aux_sym_22 P c y) → ∃ (a b : D.AuxNs3719) (x₀ h : aux_sym_3583 D.n ℝ), SubmoduleStruct6 b x₀ h ∧
    (∀ j, aux_sym_7755 (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ aux_sym_8218 (aux_sym_7755 (a.N j)) = aux_sym_8218 (aux_sym_7755 (a.N j))) ∧ a.K ⊆ D.aux_sym_179 U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.aux_sym_179 U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y
def complexEventuallyNhdsDef_4 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719) U x₀, D.aux_sym_5787 U x₀ → (∀ j, aux_sym_7755 (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → aux_sym_3583 D.n ℂ),
  a.m + k = D.aux_sym_5355 U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.aux_sym_179 U x₀ → D.aux_sym_1065 (a.aux_sym_4347 z) x y → y ∈ D.aux_sym_179 U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.aux_sym_179 U x₀] x₀, ∃ p ∈ O,
    N.complexDef_122 D (D.e2 (a.aux_sym_4347 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def aux_sym_4958 : Prop := ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : aux_sym_5046 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.aux_sym_9256 g y ≠ 0) ∧ ∀ f ∈ D.aux_sym_4913, ∃ E : ℕ → aux_sym_3583 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.AuxStruct153 M k (E k) ∧ aux_sym_5701 D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.aux_sym_5807 M => f (aux_sym_47 γ.1 y) / D.aux_sym_9256 (g * aux_sym_364 D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.aux_sym_9256 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (aux_decl_156 D y * aux_decl_156 D y₁) ^ k) atTop (𝓝 0)
def complexDef_430 : Prop := ∀ (D : AuxStruct54) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.aux_sym_4913) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.aux_sym_68 y) * G y * D.aux_sym_68 D.y₀ = 0 ∧
    ∀ γ ∈ D.aux_sym_5807 M, G (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k • (aux_sym_364 D γ * G y)
def complexDef_162 : Prop := ∀ (D : AuxStruct54) (ι : Type) (g : ι → aux_sym_5046 D.n ℂ) (f : ι → aux_sym_3583 D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.aux_sym_8435 (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.aux_sym_9256 (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.aux_sym_9256 (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.aux_sym_9256 (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.aux_sym_9256 (g i) y ^ k) ∈ D.aux_sym_4913 ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.aux_sym_9256 (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.aux_sym_9256 (g i) y ^ k‖ ≤ ε
def complexDef_537 : Prop := ∀ (D : AuxStruct54) (b : D.AuxNs3719) x₀ h, SubmoduleStruct6 b x₀ h → ∃ (g : aux_sym_5046 D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.aux_sym_68 D.y₀ * g * D.e2 (b.aux_sym_4347 z) = D.aux_sym_68 D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, auxDef_4889 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, auxDef_4889 D.L D.y₀ γ ∧ (φ = fun x => D.aux_sym_9256 (g * aux_sym_364 D γ) x.1) ∧ ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def auxDef_6114 : Prop := ∀ (D : AuxStruct54) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.aux_sym_5787 U y₁ → ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧
  (∀ y ∈ D.aux_sym_179 U y₁, D.aux_sym_22 P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.aux_sym_179 U y₁ ∧ (∀ j, aux_sym_7755 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.AuxStruct153 M k f ∧ AuxNs1402 a k f
def subalgebraComplexDef_3 : Prop := ∀ D : AuxStruct54, (∃ 𝓜 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.aux_sym_4913) ∧ (∀ g, D.aux_sym_9256 g ∈ D.aux_sym_4913) ∧
  ∀ γ k f, auxDef_4889 D.L D.y₀ γ → (f ∈ D.aux_sym_4913 → aux_sym_120 D γ k f ∈ D.aux_sym_4913) ∧ (∀ M, D.AuxStruct153 M k f → D.AuxStruct153 M k (aux_sym_120 D γ k f)) ∧
    (aux_sym_5701 D k f → aux_sym_5701 D k (aux_sym_120 D γ k f))
def aux_sym_4547 : Prop := ∀ (D : AuxStruct54) (M : ℕ) (a : D.AuxNs3719) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y) ∧
  ∀ k f, D.AuxStruct153 M k f → ∃ Θ : (Fin a.m → ℂ) × aux_sym_3583 D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x ^ k = f y) ∧
    (aux_sym_9538 D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def auxDef_9742 : Prop := ∀ (D : AuxStruct54) k f, 0 < k → aux_sym_5701 D k f → aux_sym_9538 D k f

end aux_sym_6671.aux_sym_10665
