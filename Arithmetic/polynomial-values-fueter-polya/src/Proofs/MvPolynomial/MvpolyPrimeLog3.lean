import Proofs.MvPolynomial.MvpolyLogNnrealDefs
import Proofs.MvPolynomial.MvpolyPrimeLogLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_5167.E aux_sym_5167.E.AuxNs5223

variable [AuxNs32]

def aux_sym_2246 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], AuxNs32.aux_sym_7090 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDef_45 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ AuxNs32.aux_sym_7090 d n M) →
        Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval z (Ξ l)) (aux_sym_5845 T) θ'

def mvpolyPrimeCardDef_3 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : aux_sym_87 (fun _ : κ => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) (aux_sym_2868 : ℝ),
      3 * auxDef_12410 k s * N < aux_sym_377 p 1 B → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * aux_sym_377 p 1 B + aux_sym_2868 < N →
      aux_sym_5910 p N y' (aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))
          (monomial B 1)) * A)

def mvpolyPrimeCardDef_7 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) (aux_sym_2868 : ℝ),
      0 ≤ gg → (gg + 3 * auxDef_12410 k s) * N < E → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * (E : ℝ) + aux_sym_2868 < N →
      aux_sym_5910 p N y' (aux_decl_973 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + auxDef_12410 k s)))
        (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def mvpolyPrimeFinsetDef_5 : Prop := primeFinsetDef_6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ),
    AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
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


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def auxDef_4726 (x : AuxStruct7 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + aux_sym_2158 k / k ≤ nnrealDef_175 x l ∧ (nnrealDef_175 x l : ℝ) ≤ τ l + aux_sym_2158 k / k + 3 / AuxNs32.sz k) ∧
  (∀ i : Fin s, γ i + 2 * aux_sym_2158 k ≤ auxDef_7742 x i)

open Classical in
def AuxNs4035 (x : AuxStruct7 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, auxDef_2407 k s (i + 1) (auxDef_7742 x i) + aux_sym_6769 k s (i + 1) * aux_sym_2158 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) ≤ aux_sym_6769 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def cardDef_119 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  k < AuxNs32.sz k ∧ ∀ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).AuxNs406

def cardSumDef_12 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (aux_sym_4405 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ aux_sym_4405 j f ∧ aux_sym_4405 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * aux_sym_4405 j f) →
    ∃ x : AuxStruct7 ι φ s k, auxDef_4726 x g τ γ ∧ AuxNs4035 x (fun i f => aux_sym_4405 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (AuxNs32.sz k : ℝ) ≤ aux_sym_4405 i f)

def AuxNs4347 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ),
    auxDef_4726 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (aux_sym_10237 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) τ γ
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (finsetSumDef_30 k s (i + 1) * N) →
        ∃ h : (∏ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N,
          (⟨_, h⟩ : aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_1660 κ n x i)

def eval_aux : Prop := AuxNs335 → primeFinsetDef_6 → aux_sym_2246 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → AuxNs4035 x dq →
    (listDef_82 ι κ φ n s k x).primeSumDef_5 p N y' dp →
    ∀ i : Fin s, aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤ aux_sym_8628 k s i / AuxNs32.sz k

def mvpolyPrimeCardDef_12 : Prop := AuxNs335 → finrankPrimeFinsetDef → primeFinsetDef_6 → aux_sym_2246 → AuxNs4347 → eval_aux → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → AuxNs4035 x dq →
    (listDef_82 ι κ φ n s k x).primeSumDef_5 p N y' dp →
    auxDef_4726 x g τ γ → mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ

def primeCardProdDef_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    auxDef_4726 x g τ γ → (AuxNs32.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
    (m : ℝ) ≤ aux_sym_6769 k s (i + 1) * N → (∀ a, P a ∈ submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ i)) →
    ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
      (∏ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDef_41 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (fun l => (nnrealDef_227 κ x i l : ℝ)) (auxDef_2407 k s (i + 1) (auxDef_7742 x i) * N)

def auxDef_7378 : Prop := primeFinsetDef_6 → primeCardProdDef_2 → mvpolyPrimeAevalDef_6 → mvpolyPrimeCardDef_3 → mvpolyPrimeCardDef_7 → mvpolyPrimeFinsetDef_5 → AuxNs4347

def auxDef_1757 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : AuxStruct7 ι φ s k), 1 ≤ k →
  ∀ l, (listDef_82 ι κ φ n s k x).τ l ≤ 1

def mvpolyLogCardDef_4 : Prop := mvpolyLogCardDef_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : AuxStruct7 ι φ s k),
    (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ aux_sym_17 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) * (aux_sym_17 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, AuxNs296 k ((Q + 1) * AuxNs32.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → auxDef_4726 x g τ γ →
    LogStruct3 (listDef_82 ι κ φ n s k x) Q J q (mvpolyDef_204 (s := s) (k := k) n y w ρ pl) (aux_sym_4007 (s := s) (k := k) n e pl)

end aux_sym_5167.aux_sym_10514.AuxNs3032
