import Proofs.WittSubspace.WittSubspaceNs940WittMvpolyPoly

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsAbsPropPred40 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def IsSubmodulePrimeLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : ArtinGaloisNs1088 p κ (WittMvpolyPolyStruct12 K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : WittMvpolyPolyStruct12 K n ι) (u : φ → WittMvpolyPolyStruct12 K n ι)
    (𝒳 : Submodule K (WittMvpolyPolyStruct12 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ Arithmetic2.submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 k → a ∈ IsSubmoduleAbsLePred p _ K 1 1 →
    g ∈ IsSubmoduleAbsLePred p _ K 1 k → t ∈ IsSubmoduleAbsLePred p _ K 1 1 → w ∈ IsSubmoduleAbsLePred p _ K 1 1 → h ∈ IsSubmoduleAbsLePred p _ K 1 k →
    ℓ ∈ IsSubmoduleAbsLePred p _ K 1 1 → ℓ ∈ IsSubmoduleAbsLePred p _ K τ (γ 2) → 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k → 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k, X - u f * B ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      X - u f * B ∈ IsSubmoduleAbsLePred p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ Arithmetic2.submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ Arithmetic2.submoduleAbsDef_20 p K n k r) * IsSubmoduleAbsLePred p _ K 1 k → ℓ - (t * h + v * w) ∈
        Arithmetic2.submoduleAbsDef_20 p K n k r →
    ℓ ∈ Arithmetic2.null p K n k' r τ γ (IsAbsPropPred40 v u) 3

def IsMvpolyPolyPrimeLePred22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : ArtinGaloisNs1088 p κ (WittMvpolyPolyStruct12 K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ Arithmetic2.submoduleAbsDef_20 p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (wittDef_82 p K z) (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def IsWittSubspaceExistsPred194 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ Arithmetic2.artinGaloisDef (1 + a * d ^ E) ∧
    Arithmetic2.artinGaloisDef (1 + a * d ^ E) ≤ X + E * Arithmetic2.artinGaloisDef d + 2 ∧ Arithmetic2.artinGaloisDef a ≤ X + 1

def MvpolyPolyCardStruct80 : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, Arithmetic2.artinGaloisDef (F.coeff a) ≤ A) → (∀ l, Arithmetic2.artinGaloisDef (z l) ≤ B) →
      Arithmetic2.artinGaloisDef (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev ArtinGaloisNs3134 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev WittSubspaceStruct312 (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ ArtinGaloisNs3134 σ κ ⊕ ArtinGaloisNs3134 σ κ × ArtinGaloisNs3134 σ κ ⊕
    ArtinGaloisNs3134 σ κ × ArtinGaloisNs3134 σ κ)

abbrev WittSubspaceStruct48 (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ ArtinGaloisNs3134 σ κ × ArtinGaloisNs3134 σ κ)

def mvpolyPolyDef_830 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def mvpolyPolyDef_10 {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def FinrankLogSumStruct : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ Arithmetic2.artinGaloisDef N ≤ Fintype.card ι * B ∧
      (∀ l, Arithmetic2.artinGaloisDef (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def PrimeStruct86 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        Arithmetic2.artinGaloisDef (u f) ≤ Arithmetic2.artinGaloisDef (a f) ∧ Arithmetic2.artinGaloisDef (A f) ≤ Arithmetic2.artinGaloisDef (a f) ∧ Arithmetic2.artinGaloisDef (B f) ≤ Arithmetic2.artinGaloisDef b ∧
            Arithmetic2.artinGaloisDef (lam f) ≤ Arithmetic2.artinGaloisDef (a f) ∧
        Arithmetic2.artinGaloisDef (mu f) ≤ Arithmetic2.artinGaloisDef b + Arithmetic2.artinGaloisDef (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, Arithmetic2.artinGaloisDef (u f)

def PadicValLogPrimeStruct6 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev WittSubspaceStruct146 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev MvpolyPolyStruct420 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def mvpolyPolyProdDef_56 (σ ν : Type) (T : Finset φ) : MvPolynomial (WittSubspaceStruct146 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def mvpolyPolyDef_296 (σ : Type) (f : Option φ) : MvPolynomial (WittSubspaceStruct146 σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def mvpolyPolyAbsDef_32 : MvPolynomial (WittSubspaceStruct146 σ ν φ) ℤ :=
  rename .inl (mvpolyPolyDef_10 k D) * (mvpolyPolyDef_296 bi σ none * mvpolyPolyProdDef_56 σ ν Finset.univ)

def mvpolyPolyAbsDef_90 : MvpolyPolyStruct420 ζ φ → MvPolynomial (WittSubspaceStruct146 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (mvpolyPolyDef_10 k (b f w)) * (X (.inr (.inl f)) *
      mvpolyPolyDef_296 bi σ none * mvpolyPolyProdDef_56 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (mvpolyPolyDef_10 k D) * (mvpolyPolyProdDef_56 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * mvpolyPolyDef_296 bi σ (some f) * X (.inr (.inl none)) ^ a
      else mvpolyPolyDef_296 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def wittSubspaceDef_400 (n k k' h_card_hyp_20 h_card_le_hyp_142 h_step_hyp_11952 val_fld_1126 : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_step_hyp_11952 + 1) * (h_card_hyp_20 + h_card_le_hyp_142 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * val_fld_1126 + n * k + 3

end ExplicitBounds.WittSubspaceNs940
