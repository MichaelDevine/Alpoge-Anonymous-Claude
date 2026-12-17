module
public import Proofs.WittVector.WittMvpolySubmodule61

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

def AuxNs69 : Prop := AuxNs210 → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : AuxNs536 K n (α ⊕ β))
  (I : aux_sym_87 fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ submoduleDef_45 p _ K 1 b →
  aux_sym_5221 p K n den ^ e * A - C * Y ∈ aux_sym_8070 p K n (θ + 1 : ℕ) b (rel p K n den num) * submoduleDef_45 p _ K 1 b → aux_sym_377 p 1 I ≤ θ →
  aux_sym_5221 p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ aux_sym_8787 p K n b (rel p K n den num)) *
      submoduleDef_45 p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def aux_sym_7738 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def submodulePrimeDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : aux_sym_3628 p κ (AuxNs536 K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : AuxNs536 K n ι) (u : φ → AuxNs536 K n ι) (𝒳 : Submodule K (AuxNs536 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k → a ∈ submoduleDef_45 p _ K 1 1 → g ∈ submoduleDef_45 p _ K 1 k → t ∈ submoduleDef_45 p _ K 1 1 →
  w ∈ submoduleDef_45 p _ K 1 1 → h ∈ submoduleDef_45 p _ K 1 k → ℓ ∈ submoduleDef_45 p _ K 1 1 → ℓ ∈ submoduleDef_45 p _ K τ (γ 2) → 𝒳 ≤ submoduleDef_45 p _ K 1 k → 𝒳 ≤ submoduleDef_45 p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDef_45 p _ K 1 k, X - u f * B ∈ submoduleDef_45 p _ K 1 k ∧ X - u f * B ∈ submoduleDef_45 p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ aux_sym_8787 p K n k r) * submoduleDef_45 p _ K 1 k → ℓ - (t * h + v * w) ∈ aux_sym_8787 p K n k r →
  ℓ ∈ null p K n k' r τ γ (aux_sym_7738 v u) 3
def mvpolyPrimeCoeffDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, aux_sym_2528 p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (aux_sym_3790 p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ aux_sym_8787 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    aux_sym_2528 p (fun _ : ι => n) K F ∈ submoduleDef_45 p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (wittDef_21 p K z) (aux_sym_2528 p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def auxDef_8443 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ aux_sym_17 (1 + a * d ^ E) ∧ aux_sym_17 (1 + a * d ^ E) ≤ X + E * aux_sym_17 d + 2 ∧ aux_sym_17 a ≤ X + 1
def auxDef_13690 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, aux_sym_17 (F.coeff a) ≤ A) → (∀ l, aux_sym_17 (z l) ≤ B) → aux_sym_17 (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev auxDef_4999 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def AuxNs4538 : Prop := matrixDetSumDef_8 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (auxDef_4999 σ κ))
  (_ : DecidableEq (auxDef_4999 σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, aux_sym_17 (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ aux_sym_17 v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ AuxNs296 κ m J H ∧ eval x H = 0) →
    ∃ (t : auxDef_4999 σ κ → ℤ) (w y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ aux_sym_17 (Matrix.of y).det ≤ C * aux_sym_17 v ∧
      ∀ b i, aux_sym_17 (y b i) ≤ aux_sym_17 v - J / (4 * m) ∧ aux_sym_17 (t b) ≤ aux_sym_17 v ∧ aux_sym_17 (w b i) ≤ aux_sym_17 v
def mvpolyPrimeEvalDef_3 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → AuxNs296 k Q J den → (∀ l, AuxNs296 k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, aux_sym_17 (z (.inl (u f))) / J → M ≠ 0 → aux_sym_17 M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) τ γ,
      AuxStruct25 p (aux_sym_1256.aux_sym_7932 p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ AuxNs296 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def wittMvpolyPrimeDef_22 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : AuxNs536 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aux_sym_5221 p K n (β := β) den ≠ 0 → AuxStruct25 p K n den num e u k P → ∃ 𝒳, MvpolySubmoduleStruct2 p K n den num e u a t κ E k' P 𝒳

def mvpolyMatrixDetDef_35 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (auxDef_4999 σ κ)] [DecidableEq (auxDef_4999 σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, aux_sym_17 (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ aux_sym_17 v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ AuxNs296 κ m J H ∧ eval x H = 0) →
    ∃ (t : auxDef_4999 σ κ → ℤ) (w y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ aux_sym_17 (Matrix.of y).det ≤ C * aux_sym_17 v ∧
      ∀ b i, aux_sym_17 (y b i) ≤ aux_sym_17 v - J / (4 * m) ∧ aux_sym_17 (t b) ≤ aux_sym_17 v ∧ aux_sym_17 (w b i) ≤ aux_sym_17 v

abbrev AuxNs4472 (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ auxDef_4999 σ κ ⊕ auxDef_4999 σ κ × auxDef_4999 σ κ ⊕ auxDef_4999 σ κ × auxDef_4999 σ κ)
abbrev aux_sym_3505 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ auxDef_4999 σ κ × auxDef_4999 σ κ)
def auxDef_884 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def cardOptionDef_4 : Prop := AuxNs210 → submodulePrimeDef_3 → mvpolyPrimeCoeffDef_6 → auxDef_8443 → auxDef_13690 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ aux_sym_8232 h_step_11491 aux_sym_10966 : ℕ)
    [Fintype (auxDef_4999 σ κ)] [DecidableEq (auxDef_4999 σ κ)], 0 < n → 0 < k → 0 < m →
    wittMvpolyPrimeDef_22 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → mvpolyMatrixDetDef_35 σ κ m k J₁ C₁ →
    mvpolyPrimeEvalDef_8 (AuxNs4472 α β σ κ) (aux_sym_3505 β σ κ) (Option φ) n 3 aux_sym_8232 h_step_11491 aux_sym_10966 → auxDef_884 k κ E k' m C₁ (k * (k * t + 1)) ≤ aux_sym_8232 →
    mvpolyPrimeEvalDef_3 α β σ φ n k κ m (h_step_11491 + J₁ + k * Fintype.card α + 4 * aux_sym_10966 + 1) (2 * aux_sym_10966 + 1)

def auxDef_1264 : Prop := submodulePrimeDef_3 → mvpolyPrimeCoeffDef_6 → auxDef_8443 → auxDef_13690 → AuxNs4538 → auxDef_11634

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def mvpolyCoeffOptionDef_2 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → AuxNs296 k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → AuxNs297 k m J t
def mvpolyDef_301 : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → AuxNs296 k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  AuxNs296 k' Q J (rename e F * monomial a 1) ∧ AuxNs296 k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def primeCardDef_2 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ aux_sym_17 N ≤ Fintype.card ι * B ∧ (∀ l, aux_sym_17 (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def AuxNs5072 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      aux_sym_17 (u f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (A f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (B f) ≤ aux_sym_17 b ∧ aux_sym_17 (lam f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (mu f) ≤ aux_sym_17 b + aux_sym_17 (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, aux_sym_17 (u f)
def logSumDef_14 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev aux_sym_311 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev aux_sym_2032 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def aux_sym_176 (σ ν : Type) (T : Finset φ) : MvPolynomial (aux_sym_311 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def aux_sym_5 (σ : Type) (f : Option φ) : MvPolynomial (aux_sym_311 σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def mvpolyDef_332 : MvPolynomial (aux_sym_311 σ ν φ) ℤ := rename .inl (hom k D) * (aux_sym_5 bi σ none * aux_sym_176 σ ν Finset.univ)
def auxDef_11515 : aux_sym_2032 ζ φ → MvPolynomial (aux_sym_311 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * aux_sym_5 bi σ none * aux_sym_176 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (aux_sym_176 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * aux_sym_5 bi σ (some f) * X (.inr (.inl none)) ^ a
      else aux_sym_5 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def mvpolyPrimeOptionDef : Prop := AuxNs210 → mvpolyCoeffOptionDef_2 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n σ)
    (R : Option φ → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ submoduleDef_45 p _ _ 1 k → (∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧ mvpolyPrimeCoeffDef p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, AuxStruct25 p (aux_sym_1256.aux_sym_7932 p) n (up p (mvpolyDef_332 k D bi)) (fun l => up p (auxDef_11515 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDef_45 p _ _ τ (t₀ * (n * k : ℕ))
def mvpolyPrimeOptionDef_6 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n σ)
    (R : Option φ → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ submoduleDef_45 p _ _ 1 k → (∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧ mvpolyPrimeCoeffDef p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, AuxStruct25 p (aux_sym_1256.aux_sym_7932 p) n (up p (mvpolyDef_332 k D bi)) (fun l => up p (auxDef_11515 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : aux_sym_311 σ ν φ ⊕ aux_sym_2032 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDef_45 p _ _ τ (t₀ * (n * k : ℕ))

def auxDef_7235 (n k k' h_step_11504 h_step_19782 h_step_10532 aux_sym_2139 : ℕ) : ℕ :=
  8 * (n * k + 2) * (h_step_10532 + 1) * (h_step_11504 + h_step_19782 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * aux_sym_2139 + n * k + 3

def cardOptionDef_2 : Prop := mvpolyCoeffOptionDef_2 → mvpolyDef_301 → primeCardDef_2 → AuxNs5072 → logSumDef_14 → auxDef_13690 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' h_step_7435 κ m h_step_30794 h_step_43046 : ℕ),
    0 < n → 0 < k → mvpolyPrimeOptionDef_6 σ ν ζ φ n k k' →
    mvpolyPrimeEvalDef_3 (aux_sym_311 σ ν φ) (aux_sym_2032 ζ φ) (Option σ) φ n h_step_7435 κ m h_step_30794 h_step_43046 →
    auxDef_7235 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ h_step_7435 →
    mvpolyPrimeLogDef_11 σ ν ζ φ n k κ m (h_step_30794 + h_step_7435 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_step_43046 + 1)
      (3 * h_step_43046 + 2 * n * k ^ 2 + 1)

def auxDef_877 : Prop := cardOptionDef_2 → mvpolyCoeffOptionDef_2 → mvpolyDef_301 → primeCardDef_2 → AuxNs5072 → logSumDef_14 → auxDef_13690 → mvpolyPrimeOptionDef → auxDef_10201

end aux_sym_5167.aux_sym_10678.AuxNs2143
