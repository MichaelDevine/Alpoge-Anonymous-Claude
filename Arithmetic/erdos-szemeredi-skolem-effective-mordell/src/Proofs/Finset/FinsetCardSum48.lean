module
public import Proofs.Integration.IntegralNumberFieldPlace2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Finset Fintype

def aux_decl_748 : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, AuxNs28 A b → aux_sym_257 b Z ≤ L) → AuxNs4074 A Z L) ∧
  (AuxNs4074 A Z L → 0 ≤ L → ∀ b, AuxNs28 A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → aux_sym_257 b Z ≤ L * √(aux_sym_134 b Y) ^ #I)

def finsetDef_421 : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  AuxNs203 2 A 1 ∧ ∀ n, ∃ M, AuxNs203 n A M ∧ ∀ M', AuxNs203 n A M' → M ≤ M'

def AuxNs161 : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  AuxNs203 (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, aux_decl_317 A b s ^ 2 ≤ M * ∏ i, aux_sym_127 (b i) A

def finsetCardSumDef_8 : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → AuxNs203 (2 * l) A M → AuxNs203 (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → finsetSumDef_67 A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      AuxNs4074 A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → AuxNs4074 A Z √(M₀ * M))

open Classical in
def auxDef_9800 : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - sumDef_57 ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def finsetSumDef : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, sumDef_57 ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with sumDef_57 ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def aux_sym_280 : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def auxDef_2632 : Prop := ∀ (K : Type) [Field K] (X : AuxNs183 K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, sumDef_57 ω χ u u' = X.size (u / u')

def AuxNs1309 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, aux_sym_61 (X.val p) (z b) ≤ aux_sym_61 (X.val p) (z a)) ∧ ∃ b ≠ a, aux_sym_61 (X.val p) (z a) ≤ aux_sym_61 (X.val p) (z b)

def auxDef_9401 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.aux_decl_250 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def finsetCardSumDef_10 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |aux_sym_61 (X.val p) (z a) - aux_sym_61 (X.val p) (z b)| ≤
      2 * aux_sym_2126 (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.aux_sym_2528 (∑ j ∈ τ, z j))

def finsetCardSumDef_15 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | aux_sym_61 (X.val p) (z i) ≠ 0} ≤ 2 → |aux_sym_61 (X.val p) (z a) - aux_sym_61 (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.aux_sym_5421 S (∑ j ∈ τ, z j) (z i) p

def AuxNs6074 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.aux_sym_10485 (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.auxDef_12766 S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.aux_sym_10171 S (∑ j ∈ τ, z j) (z i)

def finsetCardDef_6 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), AuxNs203 (card ι) A M → AuxNs28 A b → finsetSumDef_67 A Z → 0 < V →
  0 < t → (∀ p ∉ S, aux_sym_134 b {u ∈ A | X.size u < 2 * V ∧ aux_sym_61 (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.aux_decl_250 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.auxDef_12766 S I z) →
    aux_sym_257 b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * aux_sym_134 b (X.aux_sym_2265 A r V)

def finsetCardSumDef_9 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.AuxNs1802 A l q B M M₀ → card ι = 2 * l → AuxNs28 A b →
  finsetSumDef_67 A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, finsetSumDef_73 l z ∧ V ≤ X.aux_decl_250 z ∧ X.aux_decl_250 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.aux_sym_10171 S (∑ j ∈ τ, z j) (z i)) →
    aux_sym_257 b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * aux_sym_134 b (X.aux_sym_2265 A r V)

def finsetCardDef_31 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.AuxNs1802 A l q B M M₀ → card ι = 2 * l →
  auxDef_13270 (2 * l) ρ r t q → AuxNs28 A b → finsetSumDef_67 A Z → 1 ≤ V →
  (∀ z ∈ Z, finsetSumDef_73 l z ∧ V ≤ X.aux_decl_250 z ∧ X.aux_decl_250 z < 2 * V ∧ V ≤ ρ * X.aux_sym_10485 (z i₀) z) →
    aux_sym_257 b Z ≤ auxDef_14148 (2 * l) r t B M M₀ * aux_sym_134 b (X.aux_sym_2265 A r V)

def auxDef_1821 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.AuxNs1802 A l q B M M₀ → card ι = 2 * l →
  auxDef_13270 (2 * l) ρ r t q → AuxNs28 A b → finsetSumDef_67 A Z →
  (∀ z ∈ Z, finsetSumDef_73 l z ∧ 2 * X.aux_decl_250 z ≤ ρ * (1 + X.aux_sym_10485 (z i₀) z)) →
    aux_sym_257 b Z ≤ √(B * M₀ * M) + auxDef_14148 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def auxDef_4411 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : AuxNs183 K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.AuxNs1802 A l q B M M₀ → card ι = 2 * l →
  auxDef_13270 (2 * l) ρ r t q → AuxNs28 A b → finsetSumDef_67 A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, finsetSumDef_73 l z ∧ 2 * X.aux_sym_10485 o z ≤ ρ * (1 + X.aux_sym_10485 (z i₀) z)) →
    aux_sym_257 b Z ≤ √(B * M₀ * M) + auxDef_14148 (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def AuxNs4519 : Prop := ∀ n : ℕ, 4 ≤ n → auxDef_13270 n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def auxDef_8942 : Prop := ∀ (K : Type) [Field K] (X : AuxNs183 K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.AuxNs1802 A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → AuxNs203 (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def AuxNs5183 : Prop := ∀ (K : Type) [Field K] (X : AuxNs183 K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.AuxNs1384 (2 ^ (120 * l)) B → AuxNs203 (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def auxDef_13836 : Prop := AuxNs161 → finsetCardSumDef_8
def auxDef_10710 : Prop := auxDef_9800 → finsetSumDef
def auxDef_6609 : Prop := AuxNs1309 → auxDef_9401
def auxDef_6356 : Prop := AuxNs1309 → finsetCardSumDef_15
def AuxNs6576 : Prop := finsetCardSumDef_10 → finsetCardSumDef_15 → AuxNs6074
def auxDef_9281 : Prop := aux_decl_748 → finsetCardDef_6
def auxDef_11519 : Prop := aux_decl_748 → finsetCardSumDef_8 → auxDef_9401 → finsetCardSumDef_9
def auxDef_6038 : Prop := AuxNs6074 → finsetCardDef_6 → finsetCardSumDef_9 → finsetCardDef_31
def auxDef_911 : Prop := aux_decl_748 → finsetCardSumDef_8 → finsetCardDef_31 → auxDef_1821
def auxDef_12800 : Prop := auxDef_1821 → auxDef_4411
def auxDef_4403 : Prop := aux_decl_748 → finsetCardSumDef_8 → finsetSumDef → aux_sym_280 → auxDef_2632 → AuxNs4519 → auxDef_4411 → auxDef_8942
def auxDef_2450 : Prop := finsetDef_421 → auxDef_8942 → AuxNs5183

end AuxNs3019.AuxNs4405
