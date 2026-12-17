import Proofs.Valuation.ValuationSubmoduleLinearMapDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def valuationMatrixDetDef : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def AuxNs226 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, aux_sym_326 b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, aux_sym_326 b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + aux_sym_308 (aux_decl_53 β) b u r - aux_sym_308 (aux_decl_53 β) b u 1)

def valuationSubmoduleLinearMapDef_2 : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), AuxNs420 b ν W →
    AuxNs420 b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def valuationMatrixDetDef_5 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def valuationMatrixDetDef_3 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), AuxNs420 b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def auxDef_8943 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def AuxNs4600 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ aux_decl_65 X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.AuxStruct4 β) ∧ AuxNs420 b (aux_sym_5384 X n b) (X.R n 0) ∧
  aux_sym_113 (aux_decl_53 b) (aux_decl_65 X b n) ⊆ aux_decl_65 X b n ∧ ∀ n', aux_decl_144 (aux_decl_65 X b n) (aux_decl_65 X b n') ⊆ aux_decl_65 X b (n + n')

def AuxNs58 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, auxDef_5431 M (S.aux_sym_2786 β) a ↔ auxDef_5431 M β a) ∧ auxDef_5431 M β 0 ∧
  (∀ a a', auxDef_5431 M β a → auxDef_5431 M β a' → auxDef_5431 M β (a + a')) ∧ (∀ a ∈ M.AuxStruct4 β, ∀ a', auxDef_5431 M β a' → auxDef_5431 M β (a * a')) ∧
  (∀ a, auxDef_5431 M β a → a ∈ M.AuxStruct4 β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.AuxStruct4 β, c • a ∈ M.AuxStruct4 β) ∧
  (∀ a ∈ M.AuxStruct4 β, ∀ a' ∈ M.AuxStruct4 β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.aux_decl_114 → ∀ a ∈ M.AuxStruct4 β, ∀ a' ∈ M.AuxStruct4 β, M.red β.1 (M.par β * a + M.par (S.aux_sym_2786 β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def AuxNs4953 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.aux_decl_114, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.AuxStruct4 β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (auxDef_5431 M β a ↔ b (l a) ≤ M.v (S.aux_sym_2786 β).1 (M.par β))

def AuxNs5498 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.aux_decl_114, ∀ h ∈ M.AuxStruct4 β, ∀ μ : Ω,
  M.v (S.aux_sym_2786 β).1 h ≤ b μ → ∃ g ∈ M.AuxStruct4 β, ∃ a ∈ M.AuxStruct4 β, h = μ • g + M.par β * a

def aux_sym_1806 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.AuxStruct4 β, M.gen X β * X.D a ∈ M.AuxStruct4 β ∧
  (β ∈ S.aux_decl_114 → auxDef_5431 M β (M.gen X β * X.D a))

def auxDef_8954 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.AuxStruct4 β,
  (β.2.aux_sym_61 (M.red β.1 a) = 1 → aux_sym_6479 β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.aux_decl_114 → β.2.aux_decl_218 2 (M.red β.1 a) → β.2.aux_decl_218 2 (M.red β.1 (M.gen X β * X.D a)))

def auxDef_4240 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ aux_sym_113 (aux_decl_53 b) (auxDef_5613 X b), φ ∈ aux_decl_65 X b 15 ∧ ∀ β ∈ S.aux_decl_114, auxDef_5431 M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ aux_decl_65 X b 7, ∀ a' ∈ aux_decl_65 X b 7, ∀ β, (β.2.val (aux_decl_441 X M 7 β a) ≠ 0 → β.2.aux_sym_61 (aux_decl_441 X M 7 β a') = 1 →
    aux_sym_6479 β (aux_decl_441 X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.aux_decl_114 → β.2.aux_decl_218 2 (aux_decl_441 X M 7 β a') → β.2.aux_decl_218 2 (aux_decl_441 X M 15 β (a * X.D a' - a' * X.D a)))

def finsetDef_447 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (E : Finset S.aux_sym_10325) (n : ℤ) (l : S.aux_sym_10325 → L), S.auxDef_3918 →
  E ⊆ S.aux_sym_1207 → (∀ β ∈ E, S.aux_sym_3399 β ∉ E) → 2 ≤ n → ∃ y ∈ S.aux_sym_4509 n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def auxDef_9311 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (γ : S.aux_sym_10325) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.aux_decl_114 → ∃ y ∈ S.aux_sym_4509 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.aux_sym_4509 n 0, γ.2.aux_sym_61 (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.aux_decl_114, β ≠ γ → β.2.aux_decl_218 2 (y β.1 * S.gen β ^ n))

def auxDef_2127 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (γ : S.aux_sym_10325) (n : ℤ), S.auxDef_3918 → 3 ≤ n →
  ∃ y ∈ S.aux_sym_4509 n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def AuxNs4599 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.aux_sym_10325, ∃ s ∈ aux_decl_65 X b n, γ.2.val (aux_decl_441 X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.aux_sym_1207, (∀ β ∈ E, S.aux_sym_3399 β ∉ E) → ∀ l : S.aux_sym_10325 → L, ∃ s ∈ aux_decl_65 X b n,
    ∀ β ∈ E, β.2.val (aux_decl_441 X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.aux_sym_10325, 0 < S.d γ.1 → ∃ s ∈ aux_decl_65 X b n, γ.2.aux_sym_61 (aux_decl_441 X M n γ s) = 1 ∧
    ∀ β ∈ S.aux_decl_114, β ≠ γ → β.2.aux_decl_218 2 (aux_decl_441 X M n β s))

def AuxNs124 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ n ≥ 2, ∀ E, AuxNs6656 S E → ∀ β ∈ E,
  ∃ g ∈ aux_decl_65 X b n, ∀ β' ∈ E, auxDef_5431 M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def auxDef_3324 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.aux_decl_114, aux_sym_6360 (b μ) < M.aux_sym_272 β) → ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (T : Set S'.ι),
    AuxNs4937 b M' ∧ AuxNs2322 M' T (aux_sym_6360 (b μ))

def auxDef_13754 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : AuxNs5357 L) (M : AuxStruct121 Ω F S)
  (M' : AuxStruct121 Ω F S') (e : M'.AuxNs79 M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.aux_sym_2786 β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.aux_decl_114 ↔ e.up β ∈ S.aux_decl_114) ∧ ∀ i, S'.d i = S.d (e.ι i)

def finsetDef_326 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → AuxNs2322 M T (aux_sym_6360 (b μ)) →
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (E : Finset S'.aux_sym_10325), AuxNs4937 b M' ∧ AuxNs6547 b M' E μ

def AuxNs1833 : Prop := valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ aux_sym_2928 Ω F → ∀ η > (0 : ℝ),
  ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) (E : Finset S.aux_sym_10325) (μ : Ω), AuxNs6188 X b M ∧ AuxNs6547 b M E μ ∧ aux_sym_6360 (b μ) ≤ η

def algHomFinsetDef_7 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.aux_sym_10325) (c : S.aux_sym_10325 → Ω) (C : E → AuxNs200 L Ω F)
  (I : S.AuxNs2423 C) sp p, S.finsetDef_220 E → (∀ e : E, AuxNs435 b M e.1 (c e.1) (C e)) → AlgHomFinsetStruct2 M I sp p → AuxNs4937 b (M.aux_sym_374 I sp p) →
    (∀ β, (M.aux_sym_374 I sp p).gen X (S.aux_sym_6542 C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.AuxStruct4 e.1,
      auxDef_5431 (M.aux_sym_374 I sp p) (S.aux_sym_6542 C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ auxDef_5431 M e.1 (a - algebraMap Ω F e₀)

def finsetDef_60 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.aux_sym_10325) (c : S.aux_sym_10325 → Ω) (C : E → AuxNs200 L Ω F)
  (I : S.AuxNs2423 C) sp p, S.finsetDef_220 E → (∀ e : E, AuxNs435 b M e.1 (c e.1) (C e)) → AlgHomFinsetStruct2 M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.AuxStruct4 e.1 → e.1.2.val (aux_decl_441 X M n e.1 s) ≠ 0 →
      (S.aux_decl_74 C e l).2.val (aux_decl_441 X (M.aux_sym_374 I sp p) n (S.aux_decl_74 C e l) s) ≠ 0

def algHomFinsetDef_2 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.aux_sym_10325) (c : S.aux_sym_10325 → Ω), AuxStruct266 X b M P →
  S.finsetDef_220 P → (∀ β ∈ P, M.aux_sym_7899 b β (c β)) → ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (P' : Finset S'.aux_sym_10325),
    AuxStruct266 X b M' P' ∧ ∀ φ, φ ∈ auxDef_10379 X b M' P' ↔ φ ∈ aux_decl_65 X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ auxDef_5431 M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def auxDef_1427 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, M.aux_sym_272 (S.aux_sym_3399 β) < M.aux_sym_272 β →
  ∀ k, ∀ t ∈ aux_decl_65 X b k, auxDef_5431 M β (t * M.gen X β ^ k) → (S.aux_sym_3399 β).2.aux_sym_61 (aux_decl_441 X M k (S.aux_sym_3399 β) t) = 1 →
    ∀ γ : S.aux_sym_10325, γ.1 = (S.aux_sym_2786 β).1 →
      M.aux_sym_120 Ω γ (t * M.gen X γ ^ k) = if γ = S.aux_sym_2786 β then 1 else if γ = S.aux_sym_2786 (S.aux_sym_3399 β) then -1 else 0

def auxDef_6577 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, M.aux_sym_272 (S.aux_sym_3399 β) < M.aux_sym_272 β →
  ∀ k, ∀ t ∈ aux_decl_65 X b k, auxDef_5431 M β (t * M.gen X β ^ k) → (S.aux_sym_3399 β).2.aux_sym_61 (aux_decl_441 X M k (S.aux_sym_3399 β) t) = 1 →
    ∀ μ : Ω, M.aux_sym_272 (S.aux_sym_3399 β) = aux_sym_6360 (b μ) →
      (∀ γ : S.aux_sym_10325, γ.1 = (S.aux_sym_2786 β).1 → γ ≠ S.aux_sym_2786 β → ∃ u ∈ M.AuxStruct4 γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.AuxStruct4 β, ∃ g ∈ M.AuxStruct4 β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.aux_sym_2786 β) * μ • g

def finsetDef_43 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ Z : Finset S.aux_sym_10325, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ aux_sym_113 (aux_decl_53 b) (auxDef_5613 X b), (∀ γ ∈ Z, aux_sym_6479 γ (aux_decl_441 X M 15 γ s)) ∧ ∀ β ∈ S.aux_decl_114, β ∉ Z → β.2.aux_decl_218 2 (aux_decl_441 X M 15 β s)

def AuxNs1492 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ E ⊆ S.aux_sym_1207,
  ∃ s ∈ aux_sym_113 (aux_decl_53 b) (auxDef_5613 X b), ∃ t ∈ aux_sym_113 (aux_decl_53 b) (auxDef_5613 X b), AuxStruct207 X b M E 15 s t

def auxDef_46 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, AuxNs6547 b M E μ → AuxStruct207 X b M E k s t →
  ∀ γ, ∀ a ∈ M.AuxStruct4 γ, (γ ∈ E ∨ S.aux_sym_2786 γ ∈ E → auxDef_5431 M γ a) → AuxNs6072 X M γ k s t (μ • a)

def algHomDef_75 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ k n, k + 2 ≤ n → ∀ s ∈ aux_decl_65 X b k,
  ∀ t ∈ aux_decl_65 X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.aux_decl_114, AuxNs6072 X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, AuxNs6072 X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ aux_decl_65 X b n, ∃ v ∈ aux_decl_65 X b n, μ • f = s * u + t * v

def Span : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, AuxNs6547 b M E μ → ∀ f ∈ aux_decl_65 X b 32,
  (∀ β ∈ E, auxDef_5431 M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ aux_sym_113 (aux_decl_53 b) (aux_decl_144 (auxDef_5613 X b) (aux_decl_65 X b 17))

def auxDef_2690 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ E, AuxNs6656 S E → ∀ A ⊆ aux_decl_65 X b 2,
  ∀ φ ∈ aux_decl_65 X b 2, (∀ β ∈ E, ∃ a ∈ aux_sym_113 (aux_decl_53 b) A, auxDef_5431 M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ aux_decl_65 X b 30,
    ∃ f ∈ aux_decl_65 X b 32, (∀ β ∈ E, auxDef_5431 M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ aux_sym_113 (aux_decl_53 b) (aux_decl_144 A (aux_decl_65 X b 30))

def auxDef_204 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, AuxNs6547 b M E μ → ∀ A ⊆ aux_decl_65 X b 2, A.Finite →
  ∃ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S') (P : Finset S'.aux_sym_10325), AuxStruct266 X b M' P ∧ A ⊆ auxDef_10379 X b M' P ∧
    ∀ φ ∈ auxDef_10379 X b M' P, ∀ β ∈ E, ∃ a ∈ aux_sym_113 (aux_decl_53 b) A, auxDef_5431 M β ((μ • φ - a) * M.gen X β ^ 2)

def AuxNs5885 : Prop := valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X b => 2 ≤ aux_sym_2928 Ω F → ∀ A ⊆ aux_decl_65 X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325) (μ : Ω), AuxStruct266 X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ aux_sym_6360 (b μ) ≤ η ∧
    A ⊆ auxDef_10379 X b M P ∧ ∀ φ ∈ auxDef_10379 X b M P, ∀ g ∈ aux_decl_65 X b 30,
      μ • (φ * g) ∈ aux_sym_113 (aux_decl_53 b) (aux_decl_144 (auxDef_5613 X b) (aux_decl_65 X b 17) ∪ aux_decl_144 A (aux_decl_65 X b 30))

def auxDef_3221 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.aux_decl_114,
  AuxNs420 b (aux_sym_156 b (auxDef_10379 X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, aux_sym_156 b (auxDef_10379 X b M P) q ≤ 1 ↔ q ∈ auxDef_10379 X b M P

def sumDef : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, AuxStruct266 X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ auxDef_10379 X b M P) →
    (∀ q ∈ aux_decl_65 X b 2, κ • q ∈ aux_sym_113 (aux_decl_53 b) (.range G)) → ∑ β ∈ P, M.aux_sym_272 β ≤ n * aux_sym_6360 (b κ) + ∑ j, aux_sym_6360 (b (c j))

def linearMapExpFinsetDef : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325) (θ : ℝ), 0 ≤ θ → AuxStruct266 X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = aux_sym_352 X b (u a) η) → (∀ η ∈ auxDef_10379 X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (aux_sym_156 β (auxDef_10379 X β M P)) (aux_sym_156 β (auxDef_10379 X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + aux_sym_308 (aux_decl_53 β) b u r - aux_sym_308 (aux_decl_53 β) b u 1

def AuxStruct286 : Prop := valuationNnrealDef_4 fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → aux_sym_7087 (aux_decl_53 β) X b w e δ →
    (∀ j, κ • e j ∈ aux_decl_65 X β w) ∧ ∀ q ∈ aux_decl_65 X β w, κ • q ∈ aux_sym_113 (aux_decl_53 β) (.range e)

def auxDef_110 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ aux_decl_65 X b w) ∧
    ∀ f ∈ aux_decl_65 X b w, κ • f ∈ aux_sym_113 (aux_decl_53 b) (.range (G w))) → aux_decl_144 (aux_decl_65 X b 2) (aux_decl_65 X b 30) ⊆ aux_decl_65 X b 32 →
  φ ∈ aux_decl_65 X b 2 → (∀ f ∈ aux_decl_65 X b 30, μ • (φ * f) ∈ aux_sym_113 (aux_decl_53 b) (aux_decl_144 (auxDef_5613 X b) (aux_decl_65 X b 17) ∪
    aux_decl_144 (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (aux_decl_65 X b 30))) →
      (μ * κ ^ 4) • φ ∈ aux_decl_334 (aux_decl_53 b) X 7 17 G q ν

def AuxNs6268 : Prop := valuationMatrixDetDef
def AuxNs2237 : Prop := matrixDetExpDef → valuationMatrixDetDef → AuxNs226
def AuxNs5393 : Prop := ValuationNormNnrealStruct → valuationSubmoduleLinearMapDef_2
def auxDef_6889 : Prop := valuationMatrixDetDef_5
def AuxNs6117 : Prop := ValuationNormNnrealStruct → valuationSubmoduleLinearMapDef_2 → valuationMatrixDetDef_5 → valuationMatrixDetDef_3
def auxDef_4051 : Prop := auxDef_8943
def auxDef_10439 : Prop := AuxNs210 → AuxNs4600
def auxDef_2147 : Prop := AuxNs210 → AuxNs58
def auxDef_7768 : Prop := AuxNs210 → AuxNs58 → AuxNs4953
def auxDef_1940 : Prop := AuxNs210 → AuxNs58 → AuxNs5498
def auxDef_8784 : Prop := AuxNs210 → AuxNs58 → aux_sym_1806
def auxDef_12967 : Prop := AuxNs210 → auxDef_8954
def auxDef_1206 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → aux_sym_1806 → auxDef_8954 → auxDef_4240
def AuxNs3826 : Prop := AuxNs210 → finsetDef_447
def AuxNs3514 : Prop := AuxNs210 → auxDef_9311
def auxDef_6191 : Prop := AuxNs210 → finsetDef_447 → auxDef_9311 → auxDef_2127
def auxDef_8881 : Prop := AuxNs210 → finsetDef_447 → auxDef_9311 → auxDef_2127 → AuxNs4599
def auxDef_5864 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → AuxNs4953 → AuxNs4599 → AuxNs124
def auxDef_5769 : Prop := AuxNs210 → auxDef_3324
def auxDef_7886 : Prop := auxDef_11286 → auxDef_13754
def auxDef_13594 : Prop := AuxNs210 → auxDef_13754 → finsetDef_326
def auxDef_8544 : Prop := AuxNs210 → auxDef_3324 → finsetDef_326 → AuxNs1833
def auxDef_10539 : Prop := AuxNs210 → AuxNs58 → AuxNs4953 → algHomFinsetDef_7
def auxDef_3710 : Prop := AuxNs210 → finsetDef_60
def auxDef_2041 : Prop := AuxNs210 → AuxNs4600 → algHomFinsetDef_7 → finsetDef_60 → algHomFinsetDef_2
def auxDef_9388 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → auxDef_1427
def auxDef_10074 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → AuxNs5498 → auxDef_1427 → auxDef_6577
def AuxNs5051 : Prop := AuxNs210 → auxDef_8943 → AuxNs4600 → AuxNs58 → auxDef_4240 → AuxNs4599 → finsetDef_43
def auxDef_4407 : Prop := AuxNs210 → AuxNs4600 → auxDef_4240 → finsetDef_43 → AuxNs1492
def auxDef_12706 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → auxDef_6577 → auxDef_46
def auxDef_9737 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → algHomDef_75
def auxDef_8127 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → AuxNs1492 → auxDef_46 → algHomDef_75 → Span
def auxDef_8581 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → AuxNs4953 → AuxNs124 → auxDef_2690
def auxDef_11819 : Prop := AuxNs210 → AuxNs4600 → AuxNs58 → AuxNs4953 → AuxNs4599 → algHomFinsetDef_2 → auxDef_204
def auxDef_1471 : Prop := AuxNs210 → AuxNs4600 → AuxNs1833 → Span → auxDef_2690 → auxDef_204 → AuxNs5885
def auxDef_792 : Prop := AuxNs210 → valuationSubmoduleLinearMapDef_2 → AuxNs4600 → AuxNs4953 → auxDef_3221
def AuxNs3518 : Prop := AuxNs210 → valuationMatrixDetDef → AuxNs4600 → AuxNs4953 → sumDef
def auxDef_4836 : Prop := AuxNs210 → auxDef_9735
def auxDef_11896 : Prop := AuxNs210 → AuxNs226 → valuationMatrixDetDef_3 → auxDef_3221 → auxDef_9735 → linearMapExpFinsetDef
def auxDef_3791 : Prop := AuxNs210 → auxDef_9735 → AuxStruct286
def AuxNs1395 : Prop := auxDef_110
def auxDef_2195 : Prop := AuxNs210 → AuxNs4599 → auxDef_9735 → linearMapExpFinsetDef → linearMapDef_51
def auxDef_10020 : Prop := AuxNs210 → AuxNs4600 → AuxNs5885 → sumDef → linearMapExpFinsetDef → AuxStruct286 → auxDef_110 → linearMapDef_30

end aux_sym_5167.AuxNs6225.Loc
