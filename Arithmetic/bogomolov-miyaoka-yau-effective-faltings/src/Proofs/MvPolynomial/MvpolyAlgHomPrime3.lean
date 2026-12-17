import Proofs.MvPolynomial.MvpolySubmodulePrime11

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def aux_sym_5910 (y : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ) (w : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N, (⟨Q, h⟩ : aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5434 p _ N y w

variable (n) in
def auxDef_4858 (i : Fin s) (v : aux_sym_384 (fun _ : ι => n)) : aux_sym_384 (aux_sym_2524 ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def algHomDef_113 (i : Fin s) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) :=
  rename (auxDef_4858 (κ := κ) (φ := φ) n i)
def auxDef_9561 : aux_sym_3628 p (aux_sym_6157 ι κ φ s) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) := aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
def aux_decl_923 (i : Fin s) : aux_sym_3628 p ι (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) :=
  fun l => auxDef_9561 (κ := κ) (φ := φ) (n := n) p (.inl l) - auxDef_9561 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def primeCardProdDef_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    auxDef_4726 x g τ γ → (aux_sym_5464 k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
    (m : ℝ) ≤ aux_sym_6769 k s (i + 1) * N → (∀ a, P a ∈ submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ i)) →
    ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
      (∏ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDef_41 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (fun l => (nnrealDef_227 κ x i l : ℝ)) (auxDef_2407 k s (i + 1) (auxDef_7742 x i) * N)

def mvpolyPrimeCardDef_3 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : aux_sym_87 (fun _ : κ => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) (aux_sym_2868 : ℝ),
      3 * auxDef_12410 k s * N < aux_sym_377 p 1 B → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * aux_sym_377 p 1 B + aux_sym_2868 < N →
      aux_sym_5910 p N y' (aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))
          (monomial B 1)) * A)

def mvpolyPrimeCardDef_7 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) (aux_sym_2868 : ℝ),
      0 ≤ gg → (gg + 3 * auxDef_12410 k s) * N < E → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * (E : ℝ) + aux_sym_2868 < N →
      aux_sym_5910 p N y' (aux_decl_973 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + auxDef_12410 k s)))
        (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def mvpolyPrimeFinsetDef_5 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ),
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) (aux_sym_7604 aux_sym_2868 : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → aux_sym_7604 + aux_sym_2868 < N →
      ∃ S : Finset (aux_sym_87 (fun _ : ι => n)), (∀ J ∈ S, aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N ∧
          algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 ∧
          ∀ i' : Fin s, i' < i → algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N)) ∧
        aux_sym_5910 p N y' (aux_decl_973 κ n i) (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, algHomDef_113 (κ := κ) (φ := φ) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def mvpolyPrimeAevalDef_6 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 k) ∧
  ∀ B : aux_sym_87 (fun _ : κ => n), aux_sym_240 (κ := κ) (φ := φ) (s := s) p n
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) (monomial B 1)) ∈
    submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B)

def auxDef_7378 : Prop := primeFinsetDef_6 → logDef_131 → primeCardProdDef_2 → mvpolyPrimeAevalDef_6 → mvpolyPrimeCardDef_3 → mvpolyPrimeCardDef_7 → mvpolyPrimeFinsetDef_5 → AuxNs4347

end aux_sym_5167.aux_sym_10514
