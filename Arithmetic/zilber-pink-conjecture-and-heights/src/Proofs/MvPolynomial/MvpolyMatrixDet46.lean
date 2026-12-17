import Proofs.MvPolynomial.MvpolyPolyMatrix
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def auxDef_8998 {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def aux_sym_8218 {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def mvpolyEvalDef_42 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → auxDef_8998 y → P.totalDegree ≤ m → (∃ γ, eval (aux_sym_8218 (y γ)) P ≠ 0) →
    ∃ γ, AuxNs457 A ((m + 1) ^ Fintype.card p) γ ∧ eval (aux_sym_8218 (y γ)) P ≠ 0
def auxDef_10521 : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), auxDef_8998 y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def auxDef_2938 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → auxDef_8998 y → ∃ w : Fin K → G,
    (∀ j, AuxNs457 A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, aux_sym_8218 (y γ) ∈ Submodule.span ℚ ((fun j => aux_sym_8218 (y (w j))) '' s)
def auxDef_3436 : Prop := mvpolyEvalDef_42 → auxDef_10521 → auxDef_2938
def submoduleLinIndepSumDef : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, aux_sym_8218 z ∈ Submodule.span ℚ (aux_sym_8218 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def auxDef_144 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → aux_decl_822 g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → auxDef_8998 y → 2 ≤ B → (∀ k γ, AuxNs457 A k γ → aux_sym_5701 (B ^ (k + 1)) (y γ)) →
  ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ φ : aux_decl_822 g ℤ →+ aux_decl_822 g ℤ,
    (∀ γ, aux_sym_4569 l (φ (y γ))) ∨ aux_sym_907 K c fun γ => aux_sym_4569 l (φ (y γ))
def auxDef_12371 : Prop := auxDef_2938 → submoduleLinIndepSumDef → auxDef_144
def auxDef_10135 : Prop := ∀ g, (∀ γ δ : aux_sym_5458 g, auxDef_6169 (γ * δ) = auxDef_6169 γ * auxDef_6169 δ) ∧ auxDef_6169 (1 : aux_sym_5458 g) = 1 ∧
  (∀ γ : aux_sym_5458 g, AuxNs1940 4 γ.1 1 → aux_sym_4569 4 (auxDef_6169 γ - 1)) ∧ (∀ x : AuxNs196 g ℤ, aux_sym_7674 (aux_decl_677 x) = aux_decl_677 (toR (aux_sym_345 x))) ∧
  (∀ x : AuxNs196 g ℝ, (aux_decl_677 x).map ofReal = aux_decl_677 (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : aux_decl_822 g R) A, aux_sym_387 (y * z) A = aux_sym_387 y (aux_sym_387 z A)) ∧
    (∀ y z : aux_decl_822 g R, (∀ A, aux_sym_387 y A = aux_sym_387 z A) → y = z) ∧ (∀ x A : AuxNs196 g R, aux_sym_387 (aux_decl_677 x) A = x * A - A * x) ∧
    (∀ (γ : aux_sym_5458 g) (A : AuxNs196 g R), aux_sym_387 ((auxDef_6169 γ).map (Int.cast : ℤ → R)) A = auxDef_13176 R γ A ∧
      (auxDef_6169 γ).map (Int.cast : ℤ → R) * aux_decl_677 A = aux_decl_677 (auxDef_13176 R γ A) * (auxDef_6169 γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : AuxNs196 g R →ₗ[R] aux_decl_822 g R, ∀ x, φ x = aux_decl_677 x) ∧
    (∀ x y : AuxNs196 g R, aux_decl_677 (x * y - y * x) = aux_decl_677 x * aux_decl_677 y - aux_decl_677 y * aux_decl_677 x) ∧
    ∀ a : AuxNs196 g R, a * a = -1 → aux_sym_4596 a a * (aux_sym_4596 a a ^ 2 + 4) * (aux_sym_4596 a a ^ 2 + 16) = 0
def auxDef_12405 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G) (y : aux_decl_822 g ℤ) (B : ℝ), 2 ≤ B →
  aux_sym_5701 B y → (∀ a ∈ A, aux_sym_5701 B (σ a).1 ∧ aux_sym_5701 B (σ a)⁻¹.1 ∧ aux_sym_5701 B (σ' a).1 ∧ aux_sym_5701 B (σ' a)⁻¹.1) →
  (∀ k γ, AuxNs457 A k γ → aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) ∧ aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ)) ∧
    aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, AuxNs457 A c (w i)) ∧
    LinearIndependent ℝ (fun i => aux_sym_7674 (auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      aux_sym_7674 (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) ∈ submoduleDef_133 (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹)
def auxDef_4595 : Prop := auxDef_10135 → auxDef_12405
def matrixDetTraceDef_10 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def aux_sym_10314 (g : ℕ) (R : Type) [CommRing R] : aux_decl_822 g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def aux_sym_1120 {R : Type} [CommRing R] (y z : aux_decl_822 g R) : R := (y * aux_sym_10314 g R * zᵀ * aux_sym_10314 g R).trace
def auxDef_2845 (a : AuxNs196 g ℝ) : Module.End ℝ (aux_decl_822 g ℝ) := 1 + (1 / 24 : ℝ) • (aux_sym_4596 a a ^ 2 * (aux_sym_4596 a a ^ 2 + 16))
def traceDef_3 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 g, ∃ H : aux_decl_822 g ℝ, H.PosDef ∧
  (∀ y z, aux_sym_1120 y (auxDef_2845 (aux_sym_822 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (B ^ 2) H ∧ aux_sym_5701 (B ^ 2) H⁻¹) ∧
  ∀ A B : AuxNs196 g ℝ, (fun p : aux_sym_6975 g × aux_sym_6975 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * aux_sym_822 τ * B * aux_sym_822 τ * J (Fin g) ℝ).trace
def auxDef_12735 : Prop := AuxNs382 → auxDef_10135 → traceDef_3
def auxDef_6249 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, aux_sym_5787 𝔩 τ → AuxNs244 𝔩 N v → aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ) (aux_sym_7674 v) = 0 ∧
  (∀ y, aux_sym_1120 (y * aux_sym_7674 v - aux_sym_7674 v * y) (auxDef_2845 (aux_sym_822 τ) (y * aux_sym_7674 v - aux_sym_7674 v * y)) ≤ 4 * N ^ 2 * aux_sym_1120 y (auxDef_2845 (aux_sym_822 τ) y)) ∧
  (∀ B, 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * N * B ^ 4) v) ∧ (∀ x, aux_sym_4596 x x (aux_sym_7674 v) = 0 → x ∈ aux_sym_4713 𝔩.normalizer) ∧
  ∀ (α : aux_sym_5458 g) h_step_24355, aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355 → AuxNs244 h_step_24355 N (auxDef_6169 α * v * auxDef_6169 α⁻¹)
def auxDef_5988 : Prop := AuxNs382 → aux_sym_6390 → aux_sym_1764 → aux_sym_3740 → auxDef_10135 → traceDef_3 → auxDef_6249
def linIndepDef_5 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → aux_decl_822 g ℤ) (B : ℝ), aux_sym_5787 𝔩 τ → AuxNs244 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, aux_sym_5701 B (x i)) → LinearIndependent ℝ (fun i => aux_sym_7674 (x i)) →
  Stab (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) (Set.range x) → (∀ y ∈ submoduleDef_133 (Set.range x), y * aux_sym_7674 v = aux_sym_7674 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, aux_sym_4569 l (x i * v - v * x i)) → l ∣ m
def auxDef_10063 : Prop := matrixDetTraceDef_10 → traceDef_3 → auxDef_6249 → linIndepDef_5
def auxDef_9844 : Prop := ∀ g, (∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, aux_sym_822 τ * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_822 τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯, AuxStruct302 ρ 𝒯 → AuxStruct302 ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ aux_sym_5808 g}) ∧
    ∀ i j (Λ : Set (aux_decl_822 g ℤ)), (∀ γ, ∀ y ∈ Λ, auxDef_6169 (ρ j γ) * y * auxDef_6169 (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      aux_sym_4596 (aux_sym_822 (τ j)) (aux_sym_822 (τ i)) (aux_sym_7674 y) ∈ submoduleDef_133 Λ → ∀ γ, aux_sym_4596 (aux_sym_822 (τ j)) (aux_sym_822 (τ i)) (aux_sym_7674 (auxDef_6169 (ρ j γ) * y * auxDef_6169 (ρ i γ)⁻¹)) ∈ submoduleDef_133 Λ
def auxDef_6630 : Prop := AuxNs382 → AuxNs459 → auxDef_10135 → auxDef_9844
def Core {G : Type} [Group G] (σ : G →* aux_sym_5458 g) (𝔥 : Lie g) (τ : aux_sym_3628 g) : Prop :=
  ∃ x : AuxNs196 g ℝ, aux_sym_2941 x ∧ (∀ γ, auxDef_13176 ℝ (σ γ) x ∈ aux_sym_4713 𝔥.normalizer) ∧ x * aux_sym_822 τ ≠ aux_sym_822 τ * x
def AuxStruct242 {G : Type} [Group G] (σ : G →* aux_sym_5458 g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, aux_sym_5701 B (σ a).1 ∧ aux_sym_5701 B (σ a)⁻¹.1
def aux_sym_6736 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, AuxStruct302 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, AuxStruct242 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, aux_sym_5787 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : aux_decl_822 g ℤ), (∀ γ, aux_sym_4569 l (auxDef_6169 (ρ true γ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def auxDef_5272 : Prop := AuxNs382 → auxDef_10135 → auxDef_12405 → auxDef_6249 → linIndepDef_5 → auxDef_9844 → aux_sym_6736
def aux_sym_7689 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  AuxStruct302 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → AuxStruct242 (ρ false) A B → aux_sym_5701 B (aux_decl_677 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → aux_sym_2941 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, aux_sym_5787 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def auxDef_11971 : Prop := AuxNs382 → auxDef_10135 → auxDef_12405 → auxDef_6249 → linIndepDef_5 → aux_sym_7689
def auxDef_11421 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 𝔥 h_step_36266 (N : ℕ), AuxStruct302 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, auxDef_4041 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → auxDef_4041 h_step_36266 (τ false) → AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N →
  aux_sym_5787 h_step_36266 (s false) → aux_sym_270 (s false) ((N + 2) ^ c)
def auxDef_1234 : Prop := AuxNs382 → AuxNs459 → aux_sym_6390 → aux_sym_1764 → aux_sym_3740 → aux_sym_10759 → AuxNs5713 → AuxNs5361 → aux_sym_11004 → auxDef_9569 → auxDef_11421
end aux_sym_9078.aux_sym_6091
