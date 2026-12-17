import Mathlib

namespace AuxNs2315

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def auxDef_10911 (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def AuxNs6518 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * auxDef_10911 d ξ) (F ξ)

def AuxNs4501 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def AuxNs5558 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, AuxNs6518 H a F ∧ ∀ d, AuxNs4501 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  aux_sym_5335 : Fintype.card σ ≤ B
  aux_sym_3852 : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  fld_1919 : reduced ⊆ domain
  aux_sym_3319 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  aux_sym_1989 : ∀ s i, AuxNs5558 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ aux_sym_444 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' aux_sym_444
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ aux_sym_444 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' aux_sym_444
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def aux_decl_194 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def AuxNs4911 (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def auxDef_5007 (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def aux_decl_865 (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def auxDef_787 (B : ℕ) : ℕ := (aux_decl_865 B + 1) ^ (B + 1)

def aux_decl_676 (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * aux_decl_865 B + 2) ^ (2 * B * aux_decl_865 B) * (auxDef_787 B + 1)) ^ 3 ^ auxDef_787 B

def auxDef_629 (B : ℕ) : ℕ := auxDef_787 B + aux_decl_676 B * B

def mvpolyLinearMapComplexDef_6 : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (aux_decl_865 B) ∧ ∀ p ∈ X.aux_decl_194, eval (L p) P = 0

def mvpolyComplexCoeffDef_16 : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.auxDef_5007 y → X.AuxNs4911 y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (aux_decl_865 B) ∧
      G.coeff (Finsupp.single none (aux_decl_865 B)) ≠ 0 ∧ ∀ p ∈ X.aux_decl_194, eval (fun o => p (o.elim f y)) G = 0

def numberFieldFinrankRingHomDef_48 : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.auxDef_5007 y →
  (∀ j, X.AuxNs4911 y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.aux_decl_194, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + auxDef_629 B * finrank ℚ L

end AuxNs2315
