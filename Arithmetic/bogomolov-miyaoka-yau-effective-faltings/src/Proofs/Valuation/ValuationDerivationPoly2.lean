import Proofs.Valuation.ValuationDerivationPoly

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

def AuxNs285 : Prop := auxDef_5692 fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := auxDef_5692 fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def submoduleLinearMapDef : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def valuationSubmoduleNnrealDef_7 : Prop := auxDef_5692 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), AuxNs3290 b ν e → AuxNs3290 b ν' e' →
    AuxNs3290 b (valuationSubmoduleNnrealDef_3 b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def valuationSubmoduleNnrealDef : Prop := auxDef_5692 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), AuxNs420 b ν W → AuxNs420 b ν' W' → AuxNs420 b (valuationSubmoduleNnrealDef_3 b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', valuationSubmoduleNnrealDef_3 b ν ν' W W' s ≤ 1 → s ∈ aux_sym_10018 k (aux_decl_65 ν W) (aux_decl_65 ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', valuationSubmoduleNnrealDef_3 b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def submoduleNnrealDef_8 : Prop := auxDef_5692 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  AuxNs311 L t → ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    AuxNs1126 ν W → AuxNs1126 ν' W' → AuxNs1126 (fun b => valuationSubmoduleNnrealDef_3 b.1 (ν b) (ν' b) W W') (box W W')

def AuxNs2077 : Prop := auxDef_5692 fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), AuxNs420 b ν W → AuxNs420 b μ W → AuxNs420 b ν' W' → AuxNs420 b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ aux_sym_10018 k (aux_decl_65 ν W) (aux_decl_65 ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ AuxNs3290 b μ f ∧ AuxNs3290 b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def auxDef_51 : Prop := auxDef_5692 fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  AuxNs311 L t → ∀ (τ : aux_sym_3292 L t → V → ℝ≥0) (ν : ℕ → aux_sym_3292 L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : aux_sym_3292 L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), AuxNs1126 τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → finrankSubmoduleNnrealDef_4 τ (S 0) α → AuxNs46 p →
  (∀ i < n, AuxNs1126 (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (aux_decl_310 (τ b) (f i) (S i)) ((S i).map (f i))) →
    aux_sym_181 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, aux_sym_2348 (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def AuxNs370 : Prop := ∀ (P aux_sym_5702 la G : ℝ) (j c : ℕ), 0 ≤ aux_sym_5702 → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * aux_sym_5702) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * aux_sym_5702

def AuxNs5705 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ aux_sym_7754 D i, u ⊗ₜ[k] u' * s ∈ aux_sym_7754 (w • D) i ∧ aux_sym_7426 (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * aux_sym_7426 D i s

def AuxNs6495 : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def valuationAlgHomNnrealDef_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ aux_sym_7087 b m ξ (b c) n

def valuationDerivationNnrealDef_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ aux_sym_10018 k (aux_sym_7087 b m ξ ρ i) (aux_sym_7087 b m ξ ρ i), s ∈ aux_sym_7754 δ i → m (aux_sym_7426 δ i s) ≤ ρ ^ i

def AuxStruct41 : Prop := aux_sym_9420 fun k F _ _ _ _ _ =>
  (∀ (P : aux_sym_9762 k F) n f, f ∈ aux_decl_367 P n ↔ P.aux_decl_218 n f) ∧ ∀ E : AuxNs84 k F,
  aux_sym_2217 k E = (⨅ P, aux_decl_367 P (-E P)) ∧ (∀ E', ∀ f ∈ aux_sym_2217 k E, ∀ f' ∈ aux_sym_2217 k E', f * f' ∈ aux_sym_2217 k (E + E')) ∧
  (∀ f : F, {P : aux_sym_9762 k F | ¬P.aux_decl_218 (-E P) f}.Finite) ∧ ((aux_sym_2928 k F : ℤ) ≤ E.aux_sym_377 → ∃ f ∈ aux_sym_2217 k E, f ≠ 0) ∧
  (2 * (aux_sym_2928 k F : ℤ) ≤ E.aux_sym_377 → ∀ P : aux_sym_9762 k F, ∃ f ∈ aux_sym_2217 k E, f ≠ 0 ∧ P.aux_sym_61 f + E P = 0) ∧
  (∀ f ∈ aux_sym_2217 k E, f ≠ 0 → ∀ T : Finset (aux_sym_9762 k F), ∑ P ∈ T, (P.aux_sym_61 f + E P) ≤ E.aux_sym_377) ∧
  (2 * (aux_sym_2928 k F : ℤ) - 2 < E.aux_sym_377 → ∀ (P : aux_sym_9762 k F) (h : F),
    ∃ f, P.aux_decl_218 (-E P) (f - h) ∧ ∀ P' ≠ P, P'.aux_decl_218 (-E P') f)

def AuxNs2012 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (P : aux_sym_9762 k F) (z : F), P.aux_sym_61 z = 1 →
  (∀ (d : Derivation ℤ k k) a, AuxNs1031 d a → (∀ e ≤ (1 : ℤ), P.aux_decl_218 e (a z) → ∀ n f, P.aux_decl_218 n f → P.aux_decl_218 (n + e - 1) (a f)) ∧
    (P.aux_decl_218 0 (a z) → ∀ f, P.aux_decl_218 0 f → P.aux_decl_218 0 (a f)) ∧
    (a z ≠ 0 → P.aux_sym_61 (a z) = 0 → ∀ f, P.aux_sym_61 f ≠ 0 → a f ≠ 0 ∧ P.aux_sym_61 (a f) = P.aux_sym_61 f - 1)) ∧
  ∀ f, P.aux_decl_218 0 f → (∀ j : ℕ, P.aux_decl_218 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.aux_decl_218 n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def auxDef_10551 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ aux_sym_7754 X.D i,
  (∀ (P : aux_sym_9762 k F) e e', s ∈ box (aux_decl_367 P e) (aux_decl_367 P e') → P.aux_decl_218 (e + e' - i * X.K P) (aux_sym_7426 X.D i s)) ∧
  ∀ E E' : AuxNs84 k F, s ∈ box (aux_sym_2217 k E) (aux_sym_2217 k E') → aux_sym_7426 X.D i s ∈ aux_sym_2217 k (E + E' + (i : ℤ) • X.K)

def auxDef_10779 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (j : ℕ) (E : AuxNs84 k F), j ^ 2 + 6 * j + 9 < 9 * aux_sym_2928 k F →
  E.aux_sym_377 = 4 * aux_sym_2928 k F - 4 → ∃ s ∈ box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D j, s ≠ 0

def submoduleDef_40 : Prop := aux_sym_9420 fun k F _ _ _ _ _ => ∀ (A B : AuxNs84 k F) (M : Submodule k F), M ≤ aux_sym_2217 k A →
  (∀ P : aux_sym_9762 k F, ∃ s ∈ M, s ≠ 0 ∧ P.aux_sym_61 s + A P = 0) → 2 * (aux_sym_2928 k F : ℤ) - 2 < (B - A).aux_sym_377 →
    aux_sym_2217 k (A + B) ≤ M * aux_sym_2217 k B

def auxDef_3555 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (E : AuxNs84 k F) (i : ℕ) (P : aux_sym_9762 k F),
  (i : ℤ) + 2 * aux_sym_2928 k F ≤ E.aux_sym_377 → ∃ s ∈ box (aux_decl_367 P (E P + i * X.K P)) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D i, aux_sym_7426 X.D i s = 1

def auxDef_3418 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ aux_sym_2928 k F →
  (i : ℤ) + 2 * aux_sym_2928 k F ≤ b * (2 * aux_sym_2928 k F - 2) → AuxNs1695 X a b (i + 1) → aux_sym_142 X (a + 2) b i

def auxDef_11235 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ aux_sym_2928 k F →
  ∃ c : ℤ, ∀ a ≥ c, AuxNs1695 X a b i

def derivationAlgHomDef_25 : Prop := aux_sym_9420 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [AuxNs699 k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : aux_sym_9762 k F, ∀ d a (a' : Derivation ℤ E E), derivationDef_41 y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def AuxNs2807 : Prop := aux_sym_9420 fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : aux_sym_9762 k F, ∀ d a (a' : Derivation ℤ E E), derivationDef_41 y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def auxDef_14192 : Prop := aux_sym_9420 fun k F _ _ _ _ _ => aux_sym_2928 k F = 1 → ∀ P Q : aux_sym_9762 k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.aux_sym_61 (σ f) = Q.aux_sym_61 f) ∧
    ∃ T : Finset (aux_sym_9762 k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.aux_sym_61 (σ f) = R.aux_sym_61 f

def AuxNs229 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : aux_sym_9762 k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.aux_sym_61 (σ f) = R.aux_sym_61 f) → ∀ s ∈ box (aux_decl_367 R e) (aux_decl_367 R e') ⊓ aux_sym_7754 X.D i,
    R.aux_decl_218 (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def auxDef_102 : Prop := aux_sym_9420 fun k F _ _ _ _ X => aux_sym_2928 k F = 1 → ∀ (E E' : AuxNs84 k F) (i : ℕ),
  ∀ s ∈ box (aux_sym_2217 k E) (aux_sym_2217 k E') ⊓ aux_sym_7754 X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.aux_sym_377 + E'.aux_sym_377

def AuxNs1114 : Prop := aux_sym_9420 fun k F _ _ _ _ _ => ∀ (E : AuxNs84 k F) (T : Finset (aux_sym_9762 k F)) (M : aux_sym_9762 k F → ℕ)
  (u : aux_sym_9762 k F → F) (t : aux_sym_9762 k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.aux_sym_61 (u P) = E P + 1) →
  2 * (aux_sym_2928 k F : ℤ) - 2 < E.aux_sym_377 - ∑ P ∈ T, M P →
    ∃ f ∈ aux_sym_2217 k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.aux_decl_4 P.aux_sym_350 N (f * u P) = t P N

def auxDef_9030 : Prop := aux_sym_9420 fun _ _ _ _ _ _ X => Nonempty (AuxNs161 X)

def algHomDef_59 : Prop := auxDef_8824 fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.AuxNs4698 P' P → Q.Y.K P' = X.K P ∧ ¬Q.AuxNs2755 P' ∧
    ∀ f, P.aux_decl_218 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.AuxNs2755 P' → Q.Y.K P' = 0 ∧ P'.aux_sym_61 (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.aux_sym_61 (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def auxDef_9947 : Prop := auxDef_8824 fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def AuxNs2911 : Prop := auxDef_8824 fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.AuxNs463 Δ

def sumDef_14 : Prop := auxDef_8824 fun _ F _ _ _ _ X Q => ∀ Δ, Q.AuxNs463 Δ → ∀ n : ℕ,
  (∀ s, s ∈ aux_sym_7754 X.D n ↔ Δ.aux_decl_218 n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.aux_decl_218 n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def finsuppDef_19 : Prop := auxDef_8824 fun _ _ _ _ _ _ X Q => ∀ Δ, Q.AuxNs463 Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  AuxNs1695 X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' aux_sym_8373 X a b i)

def AuxNs5648 : Prop := auxDef_8824 fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def auxDef_4033 : Prop := auxDef_8824 fun k F _ _ _ _ X Q => ∀ Δ, Q.AuxNs463 Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (aux_sym_2928 k F : ℤ) - 2 < (b - b') * (2 * aux_sym_2928 k F - 2) - i + i' → Q.aux_sym_311 Δ a' b' i' → AuxNs1695 X a b i →
    AuxNs1695 X (a + a') (b + b') (i + i')

def auxDef_2480 : Prop := auxDef_8824 fun k F _ _ _ _ X Q => ∀ (E : AuxNs84 k F) (i : ℕ), E.aux_sym_377 ≤ 4 * aux_sym_2928 k F - 4 →
  ∀ s ∈ box (aux_sym_2217 k E) (aux_sym_2217 k E) ⊓ aux_sym_7754 X.D i, s ≠ 0 → ∀ P' P, Q.AuxNs4698 P' P →
    ∃ s' ∈ aux_sym_8373 X 12 12 i, s' ≠ 0 ∧ P'.aux_sym_61 (Q.ι s') + 12 * X.K P = 0

def auxDef_8657 : Prop := auxDef_8824 fun k F _ _ _ _ _ Q => ∀ (o y : aux_sym_9762 k F) d a a' A, derivationDef_41 y d a → Q.AuxNs4553 a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (aux_sym_2217 k (.single o m + .single y m')) (aux_sym_2217 k (.single o m + .single y m')),
    ∃ s' ∈ box (aux_sym_2217 k (.single o (m + 1) + .single y (m' + 2))) (aux_sym_2217 k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def AuxNs363 : Prop := auxDef_8824 fun k F _ _ _ _ _ Q => ∀ Δ, Q.AuxNs463 Δ →
  (∀ a a' A, Q.AuxNs4553 a a' A → ∀ n f, Δ.aux_decl_218 n f → Δ.aux_decl_218 n (A f)) ∧
  ∀ P', Q.AuxNs2755 P' → P' ≠ Δ → ∃ y : aux_sym_9762 k F, ∀ d a a' A, derivationDef_41 y d a → Q.AuxNs4553 a a' A →
    ∀ f, P'.aux_sym_61 f ≠ 0 → A f ≠ 0 ∧ P'.aux_sym_61 (A f) = P'.aux_sym_61 f - 1

def auxDef_8146 : Prop := auxDef_8824 fun k F _ _ _ _ X Q => (∀ y : aux_sym_9762 k F, ∃ d a, derivationDef_41 y d a) →
  ∀ Δ, Q.AuxNs463 Δ → ∀ (o : aux_sym_9762 k F) (m : ℤ) (i : ℕ), m ≤ 4 * aux_sym_2928 k F - 4 →
  ∀ s ∈ box (aux_sym_2217 k (.single o m)) (aux_sym_2217 k (.single o m)) ⊓ aux_sym_7754 X.D i, s ≠ 0 → ∀ P', Q.AuxNs2755 P' →
    (0 ≤ P'.aux_sym_61 (Q.ι s) ∧ P'.aux_sym_61 (Q.ι s) ≤ 6 * aux_sym_2928 k F - 6) ∧
    (∃ s' ∈ aux_sym_8373 X 12 12 i, s' ≠ 0 ∧ P'.aux_sym_61 (Q.ι s') = P'.aux_sym_61 (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ aux_sym_8373 X 12 12 i, s' ≠ 0 ∧ P'.aux_sym_61 (Q.ι s') = 0)

def auxDef_2206 : Prop := auxDef_8824 fun k F _ _ _ _ _ Q => (∀ y : aux_sym_9762 k F, ∃ d a, derivationDef_41 y d a) →
  ∀ Δ, Q.AuxNs463 Δ → Q.aux_sym_311 Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * aux_sym_2928 k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * aux_sym_2928 k F ∧ Q.aux_sym_311 Δ 12 12 j₀

def auxDef_12362 : Prop := aux_sym_9420 fun k F _ _ _ _ X => (∀ y : aux_sym_9762 k F, ∃ d a, derivationDef_41 y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * aux_sym_2928 k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    aux_sym_142 X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def sumDef_102 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ aux_sym_10018 Ω {q | M.aux_sym_4658 X a v q ≤ 1} {q | M.aux_sym_4658 X a' v q ≤ 1}, s ∈ aux_sym_7754 X.D i →
    M.aux_sym_4658 X (a + a' + i) v (aux_sym_7426 X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.aux_sym_4658 X a v (q l) ≤ 1) → (∀ l, M.aux_sym_4658 X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ aux_sym_7754 X.D i → ∑ l, M.aux_sym_8801 X a (q l) v ⊗ₜ[L] M.aux_sym_8801 X a' (q' l) v ∈ aux_sym_7754 (S.X v).D i

def AuxNs428 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, AuxNs420 b (M.aux_sym_4658 X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.aux_sym_4658 X n v (c • q) = b c * M.aux_sym_4658 X n v q) ∧
  (∀ q, M.aux_sym_4658 X n v q ≤ 1 → (M.aux_sym_8801 X n q v ≠ 0 ↔ M.aux_sym_4658 X n v q = 1)) ∧
  (1 ≤ n → AuxNs420 b (aux_sym_5384 X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.aux_sym_4658 X n v q ≤ aux_sym_5384 X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (AuxNs3290 b (M.aux_sym_4658 X n v) e → LinearIndependent L fun l => M.aux_sym_8801 X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.aux_sym_4658 X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.aux_sym_8801 X n (∑ l, c l • e l) v = ∑ l, c' l • M.aux_sym_8801 X n (e l) v

def auxDef_908 : Prop := valuationNnrealDef_11 fun _ Ω _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ auxDef_1902 X b a a' i, ∀ (c : Ω), ∀ y ∈ aux_decl_65 (aux_sym_5384 X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → aux_sym_7426 X.D i s = c • y → M.aux_sym_8801 X (a + a' + i) y β.1 ≠ 0 →
  β.2.aux_sym_61 (M.aux_sym_8801 X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.aux_decl_49 β / 2 ≤ aux_sym_6360 (b c)

def nnrealDef_166 : Prop := valuationNnrealDef_11 fun L _ _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, aux_sym_2928 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : AuxNs84 L (S.K β.1),
    (E.aux_sym_377 - n : ℝ) * M.aux_decl_49 β ≤ aux_sym_6360 μ ∧
      ∀ q ∈ X.R n 0, M.aux_sym_4658 X n β.1 q = 1 → μ * aux_sym_5384 X n b q ≤ 1 → M.aux_sym_8801 X n q β.1 ∈ aux_sym_2217 L E

def auxDef_2709 : Prop := valuationNnrealDef_11 fun L Ω _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, aux_sym_2928 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ auxDef_1902 X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  aux_sym_7426 X.D i s = c • y → M.aux_sym_4658 X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.aux_decl_49 β / 2 ≤ aux_sym_6360 (b c)

def finsetSumDef_71 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (n : ℤ) (m : S.aux_sym_10325 → ℕ) (t : S.aux_sym_10325 → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.aux_sym_1207 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.aux_sym_4509 n 0, ∀ β ∈ S.aux_sym_1207, ∀ N ∈ Finset.Icc 1 (m β), β.2.aux_decl_4 β.2.aux_sym_350 N (y β.1 * S.gen β ^ n) = t β N

def AuxNs1492 : Prop := valuationNnrealDef_11 fun _ Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ (n : ℤ) (m : S.aux_sym_10325 → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → AuxNs3290 b (aux_sym_5384 X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.aux_sym_1207 with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.aux_sym_10325 × ℕ // p.1 ∈ S.aux_sym_1207 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.aux_sym_8801 X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.aux_sym_61 (M.aux_sym_8801 X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def auxDef_5240 : Prop := valuationNnrealDef_11 fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → aux_sym_142 X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), submodule_aux_3 X b a a' i e c ∧ aux_sym_7170 X b a a' i = ∑ l, aux_sym_6360 (b (c l))

def AuxNs1372 : Prop := valuationNnrealDef_11 fun _ Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.aux_sym_10325 → ℝ), 3 ≤ a → 3 ≤ a' → submodule_aux_3 X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.aux_sym_1207 with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.aux_sym_1207, (2 * τ β - τ β ^ 2) * M.aux_decl_49 β / 2) * (i * (i - 1) / 2) ≤ ∑ l, aux_sym_6360 (b (c l))

def sumDef_12 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, aux_sym_2928 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → submodule_aux_3 X b a a' i e c →
    i * ((4 * i - a - a') * M.aux_decl_49 β / 2) ≤ ∑ l, aux_sym_6360 (b (c l))

def auxDef_11269 : Prop := valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ aux_sym_2928 Ω F → ∀ p, valuationNnrealSumDef_2 L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → aux_sym_142 X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ aux_sym_7170 X b a a' i

def auxDef_12271 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ p : aux_sym_3292 L t → ℝ, AuxNs46 p →
  (∀ b, valuationNnrealSumDef_2 L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, aux_sym_142 C.X a a' i) →
  finrankSubmoduleNnrealDef_4 (C.ν a) (C.X.R a 0) α → finrankSubmoduleNnrealDef_4 (C.ν a') (C.X.R a' 0) α' →
    aux_sym_181 p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, aux_sym_2348 (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * aux_sym_2928 Ω F ^ 2 * a * a')

def AuxNs4754 : Prop := AuxNs285
def auxDef_1257 : Prop := Inter
def auxDef_3775 : Prop := submoduleLinearMapDef
def auxDef_4886 : Prop := valuationSubmoduleNnrealDef_7
def auxDef_13653 : Prop := valuationSubmoduleNnrealDef_7 → valuationSubmoduleNnrealDef
def auxDef_8513 : Prop := ValuationNormNnrealStruct → valuationSubmoduleNnrealDef_7 → valuationSubmoduleNnrealDef → submoduleNnrealDef_8
def auxDef_2290 : Prop := ValuationNormNnrealStruct → AuxNs2077
def auxDef_9192 : Prop := ValuationNormNnrealStruct → auxDef_51
def auxDef_9397 : Prop := AuxNs370
def auxDef_5724 : Prop := AuxNs5705
def AuxNs5804 : Prop := AuxNs6495
def auxDef_7282 : Prop := valuationAlgHomNnrealDef_2
def auxDef_14130 : Prop := AuxNs6495 → valuationDerivationNnrealDef_2
def auxDef_354 : Prop := AuxNs2638 → AuxStruct41
def auxDef_4573 : Prop := AuxNs2638 → AuxNs2012
def auxDef_8868 : Prop := AuxNs2638 → AuxStruct41 → AuxNs2012 → AuxNs5705 → auxDef_10551
def auxDef_9083 : Prop := AuxNs2638 → Inter → auxDef_10551 → auxDef_10779
def auxDef_5589 : Prop := AuxNs2638 → AuxStruct41 → submoduleDef_40
def auxDef_8788 : Prop := AuxNs2638 → AuxStruct41 → AuxNs2012 → AuxNs5705 → auxDef_3555
def auxDef_6939 : Prop := AuxNs2638 → AuxStruct41 → AuxNs285 → Inter → auxDef_10551 → auxDef_3555 → auxDef_3418
def auxDef_3946 : Prop := AuxNs2638 → AuxStruct41 → AuxNs285 → auxDef_11235
def auxDef_1104 : Prop := AuxNs2638 → AuxNs2012 → derivationAlgHomDef_25
def auxDef_2922 : Prop := AuxNs2638 → derivationAlgHomDef_25 → AuxNs2807
def auxDef_730 : Prop := AuxNs2638 → AuxStruct41 → AuxNs2012 → auxDef_14192
def auxDef_1007 : Prop := AuxNs2638 → AuxStruct41 → AuxNs2012 → AuxNs5705 → AuxNs229
def auxDef_7858 : Prop := AuxNs2638 → AuxStruct41 → AuxNs285 → auxDef_14192 → AuxNs229 → auxDef_102
def auxDef_8260 : Prop := AuxNs2638 → AuxStruct41 → AuxNs1114
def auxDef_4488 : Prop := AuxNs2638 → auxDef_9030
def auxDef_7004 : Prop := AuxNs2638 → AuxNs2012 → algHomDef_59
def auxDef_6158 : Prop := AuxNs2638 → algHomDef_59 → auxDef_9947
def auxDef_11825 : Prop := AuxNs2638 → AuxStruct41 → algHomDef_59 → auxDef_9947 → AuxNs2911
def auxDef_11095 : Prop := AuxNs2638 → AuxNs2012 → algHomDef_59 → sumDef_14
def auxDef_808 : Prop := AuxNs2638 → algHomDef_59 → auxDef_9947 → sumDef_14 → finsuppDef_19
def auxDef_6368 : Prop := AuxNs5648
def auxDef_2749 : Prop := AuxNs2638 → AuxStruct41 → submoduleDef_40 → algHomDef_59 → auxDef_9947 → sumDef_14 → finsuppDef_19 → AuxNs5648 → auxDef_4033
def auxDef_1463 : Prop := AuxNs2638 → AuxStruct41 → AuxNs285 → AuxNs5705 → algHomDef_59 → auxDef_9947 → auxDef_2480
def auxDef_2673 : Prop := AuxNs2638 → AuxNs2012 → auxDef_8657
def auxDef_12951 : Prop := AuxNs2638 → AuxNs2012 → AuxNs2807 → algHomDef_59 → AuxNs2911 → AuxNs363
def auxDef_8183 : Prop := AuxNs2638 → AuxStruct41 → algHomDef_59 → auxDef_9947 → sumDef_14 → auxDef_8657 → AuxNs363 → auxDef_8146
def auxDef_10286 : Prop := AuxNs2638 → auxDef_10779 → algHomDef_59 → auxDef_9947 → sumDef_14 → auxDef_2480 → auxDef_8146 → auxDef_2206
def auxDef_11278 : Prop := auxDef_9030 → AuxNs2911 → auxDef_2206 → auxDef_11235 → auxDef_4033 → auxDef_3418 → auxDef_12362
def auxDef_5040 : Prop := AuxNs5595 → AuxNs5246 → AuxNs5705 → sumDef_102
def auxDef_3645 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → AuxNs428
def auxDef_6780 : Prop := AuxNs2638 → AuxNs5595 → auxDef_8276 → AuxNs5705 → valuationAlgHomNnrealDef_2 → valuationDerivationNnrealDef_2 → auxDef_908
def auxDef_311 : Prop := AuxNs2638 → AuxNs5595 → AuxNs428 → nnrealDef_166
def auxDef_4605 : Prop := AuxNs5595 → AuxNs2077 → auxDef_102 → sumDef_102 → AuxNs428 → nnrealDef_166 → auxDef_2709
def auxDef_614 : Prop := AuxNs2638 → AuxNs5595 → AuxNs1114 → finsetSumDef_71
def auxDef_4407 : Prop := AuxNs2638 → AuxNs5595 → submoduleLinearMapDef → AuxNs428 → finsetSumDef_71 → AuxNs1492
def auxDef_6748 : Prop := ValuationNormNnrealStruct → AuxNs5246 → valuationSubmoduleNnrealDef → sumDef_102 → AuxNs428 → auxDef_5240
def auxDef_6513 : Prop := AuxNs5595 → auxDef_908 → AuxNs1492 → AuxNs1372
def auxDef_1693 : Prop := AuxNs428 → auxDef_2709 → AuxNs1492 → sumDef_12
def auxDef_589 : Prop := AuxNs5595 → auxDef_5240 → AuxNs1372 → sumDef_12 → auxDef_11269
def auxDef_3858 : Prop :=
  AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → Inter → valuationSubmoduleNnrealDef → submoduleNnrealDef_8 → auxDef_51 → auxDef_11269 → auxDef_12271
def AuxNs4973 : Prop := auxDef_126 → auxDef_13941 → AuxNs80 → auxDef_12362 → auxDef_12271 → AuxNs370 → AuxNs215

end aux_sym_5167.AuxNs6291.AuxNs417
