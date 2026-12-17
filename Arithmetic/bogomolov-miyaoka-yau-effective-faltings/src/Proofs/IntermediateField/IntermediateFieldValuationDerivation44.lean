import Proofs.Valuation.ValuationDerivationLinearMap2

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def aux_sym_79 (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def aux_sym_377 : ℕ := finrank k⟮X.x⟯ K

def aux_sym_310 : K := ∏ i, (X.x - algebraMap k K (b i))

structure AuxNs364 : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  aux_sym_5212 : ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : aux_sym_9762 k K, y.aux_decl_218 (-1) X.x

def aux_sym_3533 (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def aux_sym_7356 (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (aux_sym_377 X), aux_sym_3533 v (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def aux_sym_5630 (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, aux_sym_7356 v X b w φ (b π.1) (v (b π.1 - b π.2))

def aux_sym_352 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (aux_sym_79 X (φ * aux_sym_310 X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def aux_sym_326 (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def aux_sym_308 (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => aux_sym_326 b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def aux_sym_7087 (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * aux_sym_5630 v X b w (∑ i, a i • e i) ∧ aux_sym_5630 v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def aux_sym_113 (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def aux_sym_358 (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def aux_decl_334 : Set K := {η | η ∈ aux_sym_113 v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ aux_sym_113 v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure AuxNs306 (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  aux_sym_3679 : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), aux_sym_7087 v X b w (G w) δ
  op : ∀ η ∈ aux_decl_334 v X n₀ n₁ G q ν, ∀ a, v (aux_sym_352 X b (u a) η) ≤ Real.exp θ

end

def valuationNnrealDef_4 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X β => 2 ≤ aux_sym_2928 Ω F → ∀ (s : ℕ) (b : Fin s → Ω), AuxNs364 X b → p L Ω F X β s b

def derivationLinearMapDef_4 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), AuxNs364 X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = aux_sym_352 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, AuxNs1031 d a → ∀ η ∈ X.R 2 0, aux_sym_1211 X a η = -aux_sym_352 X b (fun i => d (b i)) η

def auxDef_9735 : Prop := valuationNnrealDef_4 fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  aux_sym_5630 (fun a => β a) X b w φ = aux_sym_5384 X w β φ

def linearMapDef_51 : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) →
    AuxNs5434 L X β ξ ((2 * aux_sym_2928 Ω F - 2) * aux_sym_308 (fun a => β a) b u r)

def linearMapDef_30 : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => aux_sym_2928 Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) → AuxNs306 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      AuxNs5434 L X β ξ ((2 * g - 2) * (θ + aux_sym_308 (fun a => β a) b u r - aux_sym_308 (fun a => β a) b u 1) +
        3 * ν * aux_sym_358 (fun a => β a) q + A * δ)

def aux_sym_141 : Prop := derivationLinearMapDef_4 ∧ auxDef_9735 ∧ linearMapDef_51 ∧ linearMapDef_30

end aux_sym_5167.AuxNs6225
