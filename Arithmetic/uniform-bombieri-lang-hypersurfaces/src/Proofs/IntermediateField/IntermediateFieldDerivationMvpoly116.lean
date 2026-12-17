import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix16
import Proofs.General.AuxLemmas1075

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.W
open MvPolynomial IntermediateField Set GT Module
open aux_sym_9017 (auxDef_959 auxDef_8165 auxDef_2564 auxDef_8161 AuxNs6835 AuxStruct153 AuxNs15 aux_sym_6738 AuxStruct77 aux_sym_10287 aux_sym_2744 AuxNs2909 AuxNs5301 aux_sym_4644 AuxNs34 AuxNs360 ht submoduleIInfDef_3)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
open scoped Classical
def aux_sym_9497 (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section aux_sym_4681
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def aux_sym_9049 (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def AuxStruct101 (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def aux_sym_3254 (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, AuxNs5301 δ O F → AuxNs5301 δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def aux_sym_6463 (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), aux_sym_2744 k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure aux_sym_9729 (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  aux_sym_1508 : ∃ D, AuxStruct153 (k := k) h D ∧ ∀ i, AuxStruct101 k A (h i * D i β / β) ∧ ∀ a, AuxStruct101 k A a → AuxStruct101 k A (h i * D i a)
variable (σ) in
def aux_sym_8690 (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ aux_sym_9729 k T A β h
def aux_sym_2508 (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; aux_sym_6279 k x σ O b ∧ (aux_sym_4167 k O y ∨ range y ⊆ range x ∧ ∃ i, aux_sym_2744 k O y i)
variable {k}
def aux_sym_2464 (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), aux_sym_2508 k x O b J → aux_sym_6738 D O m g 1) → g ∈ aux_sym_4644 D m
end aux_sym_4681

def finsetCardProdDef : Prop := auxDef_959 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → aux_sym_9049 k z 1 x) ∧ (aux_sym_9049 k z c x → (c ≤ c' → aux_sym_9049 k z c' x) ∧
  (∀ i, aux_sym_9049 k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), aux_sym_9049 k x c' w → aux_sym_9049 k z (c * c') w) ∧ ((∀ i, aux_sym_9049 k z c ![x i]) → aux_sym_9049 k z (card κ * c) x ∧ aux_sym_9049 k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, aux_sym_9049 k z c ![a] → aux_sym_9049 k z c' ![b] → aux_sym_9049 k z (c + c') ![a * b] ∧ aux_sym_9049 k z (c + c') ![a / b] ∧ aux_sym_9049 k z (c + c') ![a - b] ∧ ∀ p, aux_sym_9049 k z (p * c) ![a ^ p]
def finsetDef_265 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, aux_sym_6463 k σ A O → a ∈ O) → AuxStruct101 k A a
def auxDef_4493 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), aux_sym_6463 k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → AuxNs5301 δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def auxDef_4557 : Prop := auxDef_8161 fun k _ σ _ _ _ _ _ h D => ∀ T A β, aux_sym_9729 k T A β h → (∀ i, ∀ τ ∈ T, AuxStruct101 k A (h i * D i τ / τ)) ∧
  ∀ O, aux_sym_6463 k σ A O → (O.valuation β = 1 → aux_sym_4167 k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def auxDef_13312 : Prop := AuxNs6835 fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  aux_sym_8690 k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    aux_sym_8690 k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def auxDef_10081 : Prop := AuxNs6835 fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), aux_sym_8690 k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → aux_sym_3254 (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → aux_sym_8690 k (Fin n) T (algebraMap F K '' Ξ)
def finsetDef_203 : Prop := auxDef_959 fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def aux_sym_9090 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, aux_sym_9049 k z s ![τ]
def mvpolyAevalDef_38 : Prop := auxDef_959 fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, aux_sym_9090 k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → aux_sym_3254 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def aux_sym_1701 (n s B : ℕ) : Prop := auxDef_959 fun k K _ _ _ => ∀ (z : Fin n → K) θ T, aux_sym_9090 k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, aux_sym_9049 k z B ![ξ]) ∧ aux_sym_8690 k (Fin n) (T : Set K) Ξ
def auxDef_8501 : Prop := ∀ n s B, aux_sym_1701 n ((s + 2) ^ (s + 2) ^ 9) B → aux_sym_1701 (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def auxDef_1839 : Prop := aux_sym_9497 1 fun s B => ∀ n, aux_sym_1701 n s B

def cardDef_58 : Prop := aux_sym_9497 1 fun s C => auxDef_3007 fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, aux_sym_7121 D s l x u → AuxNs297 k C x
def auxDef_13518 : Prop := auxDef_3007 fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → AuxNs297 k s x → range y ⊆ range x → {O | aux_sym_2744 k O y i}.encard ≤ s ∧ ∀ O π, aux_sym_2744 k O y i → AuxNs2909 O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * aux_sym_7980 D u) ≤ O.valuation (aux_sym_7980 D y)
def auxDef_13449 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, aux_sym_2744 k O v i → AuxNs2909 O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (aux_sym_7980 D h) ≤ O.valuation (aux_sym_7980 D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), aux_sym_2744 k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def auxDef_5143 : Prop := auxDef_3007 fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → AuxNs297 k s ξ → aux_sym_8690 k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, aux_sym_2744 k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ aux_sym_4167 k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → aux_sym_6738 D O m g 1) → g ∈ aux_sym_4644 D m
def cardDef_10 : Prop := aux_sym_9497 1 fun s C => auxDef_3007 fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → AuxNs297 k s ξ → aux_sym_8690 k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ aux_sym_9049 k ξ C x ∧ aux_sym_2464 D x

def auxDef_3761 : Prop := aux_sym_9497 1 fun σ C => auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  aux_sym_9017.AuxStruct27.AuxNs200 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → AuxNs297 k C fun i => aeval ξ (a i) / aeval ξ b
def auxDef_14138 : Prop := aux_sym_9497 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, auxDef_8161 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ aux_sym_9017.aux_sym_251 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, AuxStruct77 D m (fun O => aux_sym_9017.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def auxDef_10406 : Prop := aux_sym_9497 2 fun σ B => auxDef_8165 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), aux_sym_9017.AuxStruct27.AuxNs200 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ aux_sym_9017.AuxStruct27.AuxNs200 B Z
def auxDef_7877 : Prop := aux_sym_9497 3 fun σ B => auxDef_8165 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), aux_sym_9017.AuxStruct27.AuxNs200 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ aux_sym_6097 X x s
def auxDef_9964 : Prop := aux_sym_9497 1 fun σ B => auxDef_8165 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), aux_sym_9017.AuxStruct27.AuxNs200 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), AuxNs5902 δ P ∧ aux_sym_6682 t N = C c * P}
def aux_sym_5197 : Prop := aux_sym_9497 4 fun s B => auxDef_2564 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → AuxNs297 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ aux_sym_9017.aux_sym_251 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, aux_sym_6279 k x σ O b → O.valuation φ * aux_sym_9734 O (U j) ^ J ≤ aux_sym_9734 O (U i) ^ J * ht x O ^ g
def AuxNs539 : Prop := aux_sym_9497 1 fun s a => auxDef_8161 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), aux_sym_7121 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ aux_sym_4644 D (l * j), ∀ t' ∈ aux_sym_4644 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def auxDef_13530 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  auxDef_8161 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → aux_sym_2464 D x → AuxNs297 k s x → aux_sym_7121 D s l x u → aux_sym_4774 D s x →
    p k K σ D M x l
def auxDef_424 : Prop := aux_sym_9497 2 fun s e => auxDef_13530 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, aux_sym_2508 k x O b J → AuxNs2909 O π → aux_decl_973 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((aux_sym_4167 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, AuxStruct77 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * aux_sym_7980 D u ^ (m + 2 * e)) ≤ O.valuation g
def auxDef_4593 : Prop := aux_sym_9497 2 fun s B => auxDef_13530 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, aux_sym_9017.aux_sym_251 k U = submoduleIInfDef_3 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ aux_sym_9017.aux_sym_251 k x ^ B
def auxDef_10392 : Prop := ∀ s, auxDef_13530 s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, aux_sym_2508 k x O b J → AuxNs2909 O π → aux_decl_973 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def auxDef_11668 : Prop := aux_sym_9497 5 fun s B => auxDef_13530 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def complexDef_42 : Prop := aux_sym_9497 6 fun s B => aux_sym_4240 s B True ℂ
def auxDef_7942 : Prop := aux_sym_9497 7 fun s B => ∀ (k : Type) [Field k] [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → aux_sym_4240 s B False k
def finrankCardDef_2 : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, aux_sym_10576 d m) → auxDef_8161 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K → auxDef_13048 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (aux_sym_4644 D w) → ∃ l > 0, l ≤ C n m * μ ∧ AuxNs34 k K l
def aux_sym_9833 : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, aux_sym_10576 d m) → 0 < f n m ∧ aux_sym_10576 n (f n m)
def auxDef_6280 : Prop := aux_sym_9833 → AuxNs2861
end AuxNs2186.W
