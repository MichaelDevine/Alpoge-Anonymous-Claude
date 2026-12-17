import Proofs.MvPolynomial.MvpolyAlgHomPrime6

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open scoped NNReal BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def primeFinsetDef_7 : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) (aux_sym_5845 T) θ ≤
    submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y') (aux_sym_5845 T') θ

def AuxNs4345 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10514.aux_sym_5025 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          submoduleDef_45 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ aux_sym_5167.aux_sym_10514.aux_sym_5025 d n M) →
        Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval z (Ξ l)) (aux_sym_5845 T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def auxDef_11475 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodulePrimeIInfDef (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) :
        Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ aux_sym_5167.aux_sym_8787 p _ n k r ⊔ aux_sym_5167.null p _ n k r τ γ U j) * submoduleDef_45 p
        _ _ 1 k

end

def mvpolyLogCardDef_2 : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → aux_sym_5167.AuxNs296 k Q J F →
  aux_sym_5167.aux_sym_17 (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def auxDef_10620 (y : AuxNs395 ι s (auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ)
    (w : aux_sym_7815 (aux_sym_5167.AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (auxDef_4559 ι n s k))))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ aux_sym_8139 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N,
      (⟨Q, h⟩ : aux_sym_8139 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p _ N y w

variable (n) in
def auxDef_1147 (i : Fin s) (v : aux_sym_384 (fun _ : ι => n)) : aux_sym_384 (aux_sym_7386 ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def algHomDef_14 (i : Fin s) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
    (aux_sym_7386 ι κ φ n s) :=
  rename (auxDef_1147 (κ := κ) (φ := φ) n i)

def auxDef_7489 : aux_sym_3628 p (AuxNs6835 ι κ φ s) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) :=
    aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)

def auxDef_3339 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) :=
  fun l => auxDef_7489 (κ := κ) (φ := φ) (n := n) p (.inl l) -
      auxDef_7489 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def mvpolyPrimeCardDef_14 : Prop := primeFinsetDef_7 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : AuxNs395 ι s (auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        auxDef_11475 p n y' (aux_sym_2469 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : aux_sym_87 (fun _ : κ => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s))
        (aux_sym_2868 : ℝ),
      3 * auxDef_348 k s * N < aux_sym_377 p 1 B → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * aux_sym_377 p 1 B + aux_sym_2868 < N →
      auxDef_10620 p N y' (finsetDef_76 κ n i ⊓ auxDef_7834 κ n)
          (algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
            (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))
          (monomial B 1)) * A)

def mvpolyPrimeCardDef_11 : Prop := primeFinsetDef_7 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : AuxNs395 ι s (auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        auxDef_11475 p n y' (aux_sym_2469 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) (aux_sym_2868 : ℝ),
      0 ≤ gg → (gg + 3 * auxDef_348 k s) * N < E → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * (E : ℝ) + aux_sym_2868 < N →
      auxDef_10620 p N y' (finsetDef_76 κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + auxDef_348 k s)))
        (algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n
            (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def mvpolyPrimeFinsetDef_3 : Prop := primeFinsetDef_7 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : AuxNs395 ι s (auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ),
        auxDef_11475 p n y' (aux_sym_2469 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n))
        (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) (aux_sym_7604 aux_sym_2868 : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → aux_sym_7604 + aux_sym_2868 < N →
      ∃ S : Finset (aux_sym_87 (fun _ : ι => n)), (∀ J ∈ S, aux_sym_377 p 1 J ≤ 2 * auxDef_348 k s * N ∧
          algHomDef_14 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (auxDef_3339 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 ∧
          ∀ i' : Fin s, i' < i → algHomDef_14 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (auxDef_3339 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_7844 κ i')) (2 * auxDef_348 k s * N)) ∧
        auxDef_10620 p N y' (finsetDef_76 κ n i) (algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, algHomDef_14 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (auxDef_3339 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def mvpolyPrimeAevalDef : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n
      (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      submoduleDef_45 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 k) ∧
  ∀ B : aux_sym_87 (fun _ : κ => n), algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
          (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) (monomial B 1)) ∈
    submoduleDef_45 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B)

end aux_sym_4781.aux_sym_319
