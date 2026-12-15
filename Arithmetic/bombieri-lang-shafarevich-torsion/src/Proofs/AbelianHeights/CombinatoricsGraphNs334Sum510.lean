import Mathlib

namespace CombinatoricsGraphNs334

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def sumDef_510 (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def PolynomialRingsNs2194 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * sumDef_510 d ξ) (F ξ)

def CombinatoricsGraphNs712 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def CombinatoricsGraphNs868 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, PolynomialRingsNs2194 H a F ∧ ∀ d, CombinatoricsGraphNs712 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  card_abs_ne_zero_lem_2 : Fintype.card σ ≤ B
  card_le_lem_416 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  val_fld_4358 : reduced ⊆ domain
  abelian_heights_mem_lem_42 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  combinatorics_graph_exists_lem_66 : ∀ s i, CombinatoricsGraphNs868 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ val_fld_48 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' val_fld_48
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ val_fld_48 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' val_fld_48
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def cone_2 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def Dominates (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def IsHasDerivEqZeroPred (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def abelianHeightsDef_650 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def abelianHeightsDef_52 (B : ℕ) : ℕ := (abelianHeightsDef_650 B + 1) ^ (B + 1)

def abelianHeightsDef_400 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * abelianHeightsDef_650 B + 2) ^ (2 * B * abelianHeightsDef_650 B) * (abelianHeightsDef_52 B + 1)) ^ 3 ^ abelianHeightsDef_52 B

def abelianHeightsDef_44 (B : ℕ) : ℕ := abelianHeightsDef_52 B + abelianHeightsDef_400 B * B

def MvpolyPolyStruct322 : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (abelianHeightsDef_650 B) ∧ ∀ p ∈ X.cone_2, eval (L p) P = 0

def IsMvpolyPolyCoeffExistsPred38 : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.IsHasDerivEqZeroPred y → X.Dominates y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (abelianHeightsDef_650 B) ∧
      G.coeff (Finsupp.single none (abelianHeightsDef_650 B)) ≠ 0 ∧ ∀ p ∈ X.cone_2, eval (fun o => p (o.elim f y)) G = 0

def IsLogHeightFinrankCardNeZeroPred : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.IsHasDerivEqZeroPred y →
  (∀ j, X.Dominates y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.cone_2, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + abelianHeightsDef_44 B * finrank ℚ L

end CombinatoricsGraphNs334
