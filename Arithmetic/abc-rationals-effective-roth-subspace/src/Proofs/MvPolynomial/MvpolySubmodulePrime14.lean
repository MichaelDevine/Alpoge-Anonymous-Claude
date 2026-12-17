import Proofs.WittVector.WittMvpolySubmodule86

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.aux_sym_8528
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def optionDef_99 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def submodulePrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : aux_sym_3628 p κ (auxDef_4972 K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : auxDef_4972 K n ι) (u : φ → auxDef_4972 K n ι)
    (𝒳 : Submodule K (auxDef_4972 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ aux_sym_5167.aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k → a ∈ submoduleDef_45 p _ K 1 1 →
    g ∈ submoduleDef_45 p _ K 1 k → t ∈ submoduleDef_45 p _ K 1 1 → w ∈ submoduleDef_45 p _ K 1 1 → h ∈ submoduleDef_45 p _ K 1 k →
    ℓ ∈ submoduleDef_45 p _ K 1 1 → ℓ ∈ submoduleDef_45 p _ K τ (γ 2) → 𝒳 ≤ submoduleDef_45 p _ K 1 k → 𝒳 ≤ submoduleDef_45 p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDef_45 p _ K 1 k, X - u f * B ∈ submoduleDef_45 p _ K 1 k ∧
      X - u f * B ∈ submoduleDef_45 p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ aux_sym_5167.aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ aux_sym_5167.aux_sym_8787 p K n k r) * submoduleDef_45 p _ K 1 k → ℓ - (t * h + v * w) ∈
        aux_sym_5167.aux_sym_8787 p K n k r →
    ℓ ∈ aux_sym_5167.null p K n k' r τ γ (optionDef_99 v u) 3

def mvpolyPrimeCoeffDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, aux_sym_2528 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (aux_sym_3790 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : aux_sym_3628 p κ (auxDef_4972 K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ aux_sym_5167.aux_sym_8787 p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      aux_sym_2528 p (fun _ : ι => n) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (wittDef_21 p K z) (aux_sym_2528 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def auxDef_8443 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ aux_sym_5167.aux_sym_17 (1 + a * d ^ E) ∧
    aux_sym_5167.aux_sym_17 (1 + a * d ^ E) ≤ X + E * aux_sym_5167.aux_sym_17 d + 2 ∧ aux_sym_5167.aux_sym_17 a ≤ X + 1

def auxDef_13690 : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, aux_sym_5167.aux_sym_17 (F.coeff a) ≤ A) → (∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ B) →
      aux_sym_5167.aux_sym_17 (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev AuxNs6794 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev auxDef_13209 (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ AuxNs6794 σ κ ⊕ AuxNs6794 σ κ × AuxNs6794 σ κ ⊕
    AuxNs6794 σ κ × AuxNs6794 σ κ)

abbrev auxDef_2434 (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ AuxNs6794 σ κ × AuxNs6794 σ κ)

def auxDef_7935 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def aux_sym_45 {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def auxDef_6669 : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ aux_sym_5167.aux_sym_17 N ≤ Fintype.card ι * B ∧
      (∀ l, aux_sym_5167.aux_sym_17 (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def logSumDef_18 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        aux_sym_5167.aux_sym_17 (u f) ≤ aux_sym_5167.aux_sym_17 (a f) ∧ aux_sym_5167.aux_sym_17 (A f) ≤ aux_sym_5167.aux_sym_17 (a f) ∧ aux_sym_5167.aux_sym_17 (B f) ≤ aux_sym_5167.aux_sym_17 b ∧
            aux_sym_5167.aux_sym_17 (lam f) ≤ aux_sym_5167.aux_sym_17 (a f) ∧
        aux_sym_5167.aux_sym_17 (mu f) ≤ aux_sym_5167.aux_sym_17 b + aux_sym_5167.aux_sym_17 (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, aux_sym_5167.aux_sym_17 (u f)

def logSumDef_31 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev optionDef_73 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev optionDef_145 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def mvpolyFinsetOptionDef_9 (σ ν : Type) (T : Finset φ) : MvPolynomial (optionDef_73 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def mvpolyOptionDef_9 (σ : Type) (f : Option φ) : MvPolynomial (optionDef_73 σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def mvpolyFinsetDef_8 : MvPolynomial (optionDef_73 σ ν φ) ℤ :=
  rename .inl (aux_sym_45 k D) * (mvpolyOptionDef_9 bi σ none * mvpolyFinsetOptionDef_9 σ ν Finset.univ)

def mvpolyFinsetDef_21 : optionDef_145 ζ φ → MvPolynomial (optionDef_73 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (aux_sym_45 k (b f w)) * (X (.inr (.inl f)) *
      mvpolyOptionDef_9 bi σ none * mvpolyFinsetOptionDef_9 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (aux_sym_45 k D) * (mvpolyFinsetOptionDef_9 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * mvpolyOptionDef_9 bi σ (some f) * X (.inr (.inl none)) ^ a
      else mvpolyOptionDef_9 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def auxDef_4631 (n k k' h_step_11504 h_step_19782 h_step_10532 aux_sym_2139 : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_step_10532 + 1) * (h_step_11504 + h_step_19782 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * aux_sym_2139 + n * k + 3

end aux_sym_4781.aux_sym_8528
