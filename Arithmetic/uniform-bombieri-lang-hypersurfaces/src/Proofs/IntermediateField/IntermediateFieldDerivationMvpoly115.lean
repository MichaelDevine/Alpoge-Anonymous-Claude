import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.P
open MvPolynomial IntermediateField Set Module
open aux_sym_9017 (auxDef_959 auxDef_2564 auxDef_8161 AuxStruct153 aux_sym_6738 aux_sym_1905 aux_sym_10287 aux_sym_2744 AuxNs2909 ht)
open AuxNs2186.W (aux_sym_9049 AuxStruct101 aux_sym_6463)
open aux_sym_4033.aux_sym_7037 (aux_sym_7783)
open aux_sym_10583 (aux_sym_407 Over)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open aux_sym_4970.AuxStruct245
section aux_sym_4681
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def aux_sym_9748 (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, AuxNs2909 O π → O.valuation a ≤ O.valuation π ^ e}
def aux_sym_1595 (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, AuxStruct153 (k := k) h D ∧ ∀ i a, AuxStruct101 k A a → AuxStruct101 k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := aux_sym_1595 k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def aux_sym_8460 (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def auxDef_250 (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), aux_sym_2744 k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ aux_sym_9748 O (h i) / h i ^ aux_sym_9748 O (h j)
def AuxStruct114 (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def aux_sym_998 (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, AuxNs2909 O π → aux_sym_6738 D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def aux_decl_349 (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | aux_sym_1905 D μ m (fun O => ht z O ^ c) g}
def aux_sym_4774 (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, aux_decl_349 D μ z m c ≠ ⊥
def aux_sym_6058 (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, aux_sym_1905 D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def aux_sym_2508 (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  aux_sym_6279 k x σ O b ∧ (aux_sym_4167 k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, aux_sym_2744 k O y i)
def aux_sym_2464 (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), aux_sym_2508 k μ s x O b J → aux_sym_998 D μ O m g (ht z O ^ c)) → g ∈ aux_decl_349 D μ z m c
end aux_sym_4681

def prodDef_74 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), aux_sym_10287 k O → AuxStruct153 (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / e
  (¬ auxDef_250 k O h → G ∈ O → aux_sym_998 D μ O m g (O.valuation e)) ∧ (auxDef_250 k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (aux_sym_998 D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ aux_sym_9748 O G)))
def auxDef_8621 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), aux_sym_1595 k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → auxDef_250 k O h → auxDef_250 k O' h →
  (∀ G, AuxStruct101 k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * aux_sym_9748 O (h i) ≤ r' * aux_sym_9748 O' (h i)) → ∀ G ≠ 0, AuxStruct101 k A G → r * aux_sym_9748 O G ≤ r' * aux_sym_9748 O' G
def auxDef_3992 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), aux_sym_1595 k A h →
  ((fun O : ValuationSubring K => {G | AuxStruct101 k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ auxDef_250 k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def prodDef_44 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, aux_sym_6463 k σ A O → aux_sym_4167 k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ auxDef_250 k O h)) ∧
  ∀ m c g, (∀ O, aux_sym_6463 k σ A O → aux_sym_998 D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → AuxStruct101 k A (g * ((∏ i, h i) / aux_sym_7980 D h) ^ m / η ^ c)
def computableSumDef : Prop := ∀ F : ℕ → ℕ, Computable F → aux_sym_7783 fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def auxDef_7541 : Prop := aux_sym_7783 fun s C => auxDef_3007 fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → aux_sym_8460 k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (aux_sym_6463 k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (auxDef_250 k O h → ∀ i, μ O * aux_sym_9748 O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ aux_sym_9049 k ξ C x ∧ aux_sym_2464 D μ s z x

def mvpolySubmoduleCardDef : Prop := aux_sym_7783 fun s a => auxDef_8161 fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → AuxStruct114 k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → AuxNs297 k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, aux_sym_9017.aux_sym_251 k U = V ∧ ∀ i, ψ * U i ∈ aux_sym_9017.aux_sym_251 k x ^ a))
def cardDef_66 : Prop := auxDef_8161 fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  aux_sym_7980 D y ≠ 0 → ∀ g ∈ aux_decl_349 D μ x m c, x b ^ (c + 4 * card σ) * aux_sym_7980 D y ^ (m + 1) * aux_sym_7980 D (Function.update u i (g / (x b ^ c * aux_sym_7980 D y ^ m))) ∈ aux_decl_349 D μ x (m + 2) (c + 4 * card σ)
def auxDef_10128 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := aux_sym_7980 D fun a => x (J a) / x b
  1 ∈ range x → aux_sym_6279 k x σ O b → (aux_sym_4167 k O fun a => x (J a) / x b) → AuxNs2909 O π → g ∈ aux_decl_349 D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ aux_decl_349 D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def auxDef_13530 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  auxDef_8161 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → aux_sym_2464 D μ s z x → AuxNs297 k s x →
    aux_sym_9049 k z c x → aux_sym_4774 D μ c z → aux_sym_6058 D μ l' z → (∀ j > 0, (aux_decl_349 D μ z (l * j) (2 * c * j)).FG ∧ finrank k (aux_decl_349 D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ aux_decl_349 D μ z (l * j) (2 * c * j), aux_sym_998 D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def auxDef_424 : Prop := aux_sym_7783 fun s e => auxDef_13530 s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, aux_sym_2508 k μ s x O b J → AuxNs2909 O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((aux_sym_4167 k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ aux_decl_349 D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * aux_sym_7980 D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def auxDef_10392 : Prop := ∀ s, auxDef_13530 s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, aux_sym_2508 k μ s x O b J → AuxNs2909 O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def auxDef_11668 : Prop := aux_sym_7783 fun s B => auxDef_13530 s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def aux_sym_10496 (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  aux_sym_6058 D μ l z ∧ aux_sym_4774 D μ s z ∧ (∀ j > 0, (aux_decl_349 D μ z (l * j) 0).FG ∧ finrank k (aux_decl_349 D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def cardDef_116 : Prop := aux_sym_7783 fun s B => auxDef_3007 fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → aux_sym_9049 k z s ξ → aux_sym_8460 k σ z p (range ξ) → aux_sym_10496 s l D μ z p → l ≤ B

def aux_sym_9224 {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def aux_sym_5292 (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → aux_sym_9224 r a h η R V Q z (eval z p) ξ
def mvpolyFinsetAevalDef_2 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), AuxStruct153 (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def auxDef_13107 (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def mvpolyComplexDef_9 : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, auxDef_13107 (aux_sym_5292 b) P p
def mvpolyComplexDef_24 : Prop := ∀ (Γ : AuxStruct232) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), aux_sym_4937 Γ b → aux_sym_4937 Γ n → aux_sym_3715 Γ P → aux_sym_3715 Γ p → aux_sym_4950 Γ fun a => auxDef_13107 (aux_sym_5292 (b a)) (P a) (p a)
def aux_sym_1501 : Prop := aux_sym_7783 fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, auxDef_13107 (aux_sym_5292 b) P p
def idealComplexAevalDef : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → aux_sym_407 ℂ z = Ideal.span {P} → aux_sym_5292 b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ aux_sym_9049 ℂ z b ξ ∧ aux_sym_8460 ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def complexDef_42 : Prop := aux_sym_7783 fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → AuxStruct153 (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → aux_sym_10496 s l D μ z (aeval z p) → l ≤ B
end AuxNs2186.P
