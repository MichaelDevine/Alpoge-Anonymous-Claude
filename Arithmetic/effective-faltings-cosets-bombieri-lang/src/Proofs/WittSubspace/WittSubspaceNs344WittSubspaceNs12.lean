module
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def WittSubspaceNs12 : Prop := PolynomialRingsNs54 → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : MatrixLinearNs166 K n (α ⊕ β))
  (I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ IsSubmoduleAbsLePred p _ K 1 b →
  coeffDef_64 p K n den ^ e * A - C * Y ∈ IsConvexMeasureLePred100 p K n (θ + 1 : ℕ) b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 b → deg_ne_lem p 1 I ≤ θ →
  coeffDef_64 p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ submoduleAbsDef_20 p K n b (rel p K n den num)) *
      IsSubmoduleAbsLePred p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def card_le_lem_860 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def IsSubmodulePrimeLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : MatrixLinearNs166 K n ι) (u : φ → MatrixLinearNs166 K n ι) (𝒳 : Submodule K (MatrixLinearNs166 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 k → a ∈ IsSubmoduleAbsLePred p _ K 1 1 → g ∈ IsSubmoduleAbsLePred p _ K 1 k → t ∈ IsSubmoduleAbsLePred p _ K 1 1 →
  w ∈ IsSubmoduleAbsLePred p _ K 1 1 → h ∈ IsSubmoduleAbsLePred p _ K 1 k → ℓ ∈ IsSubmoduleAbsLePred p _ K 1 1 → ℓ ∈ IsSubmoduleAbsLePred p _ K τ (γ 2) → 𝒳 ≤ IsSubmoduleAbsLePred p _ K 1 k → 𝒳 ≤ IsSubmoduleAbsLePred p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k, X - u f * B ∈ IsSubmoduleAbsLePred p _ K 1 k ∧ X - u f * B ∈ IsSubmoduleAbsLePred p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ submoduleAbsDef_20 p K n k r) * IsSubmoduleAbsLePred p _ K 1 k → ℓ - (t * h + v * w) ∈ submoduleAbsDef_20 p K n k r →
  ℓ ∈ null p K n k' r τ γ (card_le_lem_860 v u) 3
def IsMvpolyPolyPrimeLePred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ submoduleAbsDef_20 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (wittDef_82 p K z) (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def IsWittSubspaceExistsPred194 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ artinGaloisDef (1 + a * d ^ E) ∧ artinGaloisDef (1 + a * d ^ E) ≤ X + E * artinGaloisDef d + 2 ∧ artinGaloisDef a ≤ X + 1
def MvpolyPolyCardStruct80 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, artinGaloisDef (F.coeff a) ≤ A) → (∀ l, artinGaloisDef (z l) ≤ B) → artinGaloisDef (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev DegStruct (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def MatrixLinearNs1812 : Prop := MatrixDetLogStruct6 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (DegStruct σ κ))
  (_ : DecidableEq (DegStruct σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, artinGaloisDef (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ artinGaloisDef v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArtinGaloisNs60 κ m J H ∧ eval x H = 0) →
    ∃ (t : DegStruct σ κ → ℤ) (w y : DegStruct σ κ → DegStruct σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ artinGaloisDef (Matrix.of y).det ≤ C * artinGaloisDef v ∧
      ∀ b i, artinGaloisDef (y b i) ≤ artinGaloisDef v - J / (4 * m) ∧ artinGaloisDef (t b) ≤ artinGaloisDef v ∧ artinGaloisDef (w b i) ≤ artinGaloisDef v
def IsMvpolyPolyInjNeZeroPred (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → ArtinGaloisNs60 k Q J den → (∀ l, ArtinGaloisNs60 k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, artinGaloisDef (z (.inl (u f))) / J → M ≠ 0 → artinGaloisDef M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) τ γ,
      WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArtinGaloisNs60 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def IsWittMvpolyPolyLePred26 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixLinearNs166 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    coeffDef_64 p K n (β := β) den ≠ 0 → WittSubspaceStruct4 p K n den num e u k P → ∃ 𝒳, SubmoduleStruct80 p K n den num e u a t κ E k' P 𝒳

def IsMvpolyPolyMatrixExistsPred154 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (DegStruct σ κ)] [DecidableEq (DegStruct σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, artinGaloisDef (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ artinGaloisDef v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ ArtinGaloisNs60 κ m J H ∧ eval x H = 0) →
    ∃ (t : DegStruct σ κ → ℤ) (w y : DegStruct σ κ → DegStruct σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ artinGaloisDef (Matrix.of y).det ≤ C * artinGaloisDef v ∧
      ∀ b i, artinGaloisDef (y b i) ≤ artinGaloisDef v - J / (4 * m) ∧ artinGaloisDef (t b) ≤ artinGaloisDef v ∧ artinGaloisDef (w b i) ≤ artinGaloisDef v

abbrev WittSubspaceNs764 (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ DegStruct σ κ ⊕ DegStruct σ κ × DegStruct σ κ ⊕ DegStruct σ κ × DegStruct σ κ)
abbrev PolynomialRingsNs756 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ DegStruct σ κ × DegStruct σ κ)
def wittSubspaceDef_90 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def IsCardLtPred12 : Prop := PolynomialRingsNs54 → IsSubmodulePrimeLePred → IsMvpolyPolyPrimeLePred6 → IsWittSubspaceExistsPred194 → MvpolyPolyCardStruct80 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ polynomial_rings_eq_lem_5520 h_step_hyp_13036 IsAbsExistsPred382 : ℕ)
    [Fintype (DegStruct σ κ)] [DecidableEq (DegStruct σ κ)], 0 < n → 0 < k → 0 < m →
    IsWittMvpolyPolyLePred26 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → IsMvpolyPolyMatrixExistsPred154 σ κ m k J₁ C₁ →
    MvpolyPolyCoeffStruct64 (WittSubspaceNs764 α β σ κ) (PolynomialRingsNs756 β σ κ) (Option φ) n 3 polynomial_rings_eq_lem_5520 h_step_hyp_13036 IsAbsExistsPred382 → wittSubspaceDef_90 k κ E k' m C₁ (k * (k * t + 1)) ≤ polynomial_rings_eq_lem_5520 →
    IsMvpolyPolyInjNeZeroPred α β σ φ n k κ m (h_step_hyp_13036 + J₁ + k * Fintype.card α + 4 * IsAbsExistsPred382 + 1) (2 * IsAbsExistsPred382 + 1)

def IsMvpolyPolyEqPred22 : Prop := IsSubmodulePrimeLePred → IsMvpolyPolyPrimeLePred6 → IsWittSubspaceExistsPred194 → MvpolyPolyCardStruct80 → MatrixLinearNs1812 → IsWittSubspaceEqPred1308

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def MvpolyPolyCoeffStruct40 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → ArtinGaloisNs60 k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → MatrixLinearNs100 k m J t
def MvpolyPolyInjStruct8 : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → ArtinGaloisNs60 k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  ArtinGaloisNs60 k' Q J (rename e F * monomial a 1) ∧ ArtinGaloisNs60 k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def LogHeightPadicValPrimeStruct : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ artinGaloisDef N ≤ Fintype.card ι * B ∧ (∀ l, artinGaloisDef (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def CoreArithmeticNs2976 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      artinGaloisDef (u f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (A f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (B f) ≤ artinGaloisDef b ∧ artinGaloisDef (lam f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (mu f) ≤ artinGaloisDef b + artinGaloisDef (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, artinGaloisDef (u f)
def PadicValLogPrimeStruct : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev WittSubspaceNs64 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev CoreArithmeticNs818 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def prod_eq_lem_2 (σ ν : Type) (T : Finset φ) : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def absDef (σ : Type) (f : Option φ) : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def mvpolyPolyAbsDef_82 : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ := rename .inl (hom k D) * (absDef bi σ none * prod_eq_lem_2 σ ν Finset.univ)
def mvpolyPolyAbsDef_68 : CoreArithmeticNs818 ζ φ → MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * absDef bi σ none * prod_eq_lem_2 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (prod_eq_lem_2 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * absDef bi σ (some f) * X (.inr (.inl none)) ^ a
      else absDef bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def IsMvpolyPolyPrimeExistsPred10 : Prop := PolynomialRingsNs54 → MvpolyPolyCoeffStruct40 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n σ)
    (R : Option φ → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → (∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ IsMvpolyPolyPropPred24 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p (mvpolyPolyAbsDef_82 k D bi)) (fun l => up p (mvpolyPolyAbsDef_68 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ IsSubmoduleAbsLePred p _ _ τ (t₀ * (n * k : ℕ))
def IsMvpolyPolyPrimeExistsPred90 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n σ)
    (R : Option φ → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k → (∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ IsMvpolyPolyPropPred24 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p (mvpolyPolyAbsDef_82 k D bi)) (fun l => up p (mvpolyPolyAbsDef_68 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ IsSubmoduleAbsLePred p _ _ τ (t₀ * (n * k : ℕ))

def wittSubspaceDef_552 (n k k' h_card_hyp_20 h_card_le_hyp_142 h_step_hyp_11952 val_fld_1126 : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_step_hyp_11952 + 1) * (h_card_hyp_20 + h_card_le_hyp_142 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * val_fld_1126 + n * k + 3

def IsCardLePred30 : Prop := MvpolyPolyCoeffStruct40 → MvpolyPolyInjStruct8 → LogHeightPadicValPrimeStruct → CoreArithmeticNs2976 → PadicValLogPrimeStruct → MvpolyPolyCardStruct80 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' h_le_hyp_2014 κ m h_step_hyp_34928 h_step_hyp_48642 : ℕ),
    0 < n → 0 < k → IsMvpolyPolyPrimeExistsPred90 σ ν ζ φ n k k' →
    IsMvpolyPolyInjNeZeroPred (WittSubspaceNs64 σ ν φ) (CoreArithmeticNs818 ζ φ) (Option σ) φ n h_le_hyp_2014 κ m h_step_hyp_34928 h_step_hyp_48642 →
    wittSubspaceDef_552 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ h_le_hyp_2014 →
    IsMvpolyPolyLogHeightNeZeroPred8 σ ν ζ φ n k κ m (h_step_hyp_34928 + h_le_hyp_2014 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_step_hyp_48642 + 1)
      (3 * h_step_hyp_48642 + 2 * n * k ^ 2 + 1)

def IsWittSubspaceEqPred74 : Prop := IsCardLePred30 → MvpolyPolyCoeffStruct40 → MvpolyPolyInjStruct8 → LogHeightPadicValPrimeStruct → CoreArithmeticNs2976 → PadicValLogPrimeStruct → MvpolyPolyCardStruct80 → IsMvpolyPolyPrimeExistsPred10 → IsWittSubspaceEqPred1156

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
