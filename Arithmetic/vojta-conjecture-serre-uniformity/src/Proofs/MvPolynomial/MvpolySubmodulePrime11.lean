import Proofs.MvPolynomial.MvpolyAlgHomPrime2
import Proofs.MvPolynomial.MvpolyFinrankSubmodule4
import Proofs.MvPolynomial.MvpolyPrimeNnreal2
import Proofs.MvPolynomial.MvpolyPrimeNnreal

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def auxDef_4726 (x : AuxStruct7 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + aux_sym_2158 k / k ≤ nnrealDef_175 x l ∧ (nnrealDef_175 x l : ℝ) ≤ τ l + aux_sym_2158 k / k + 3 / aux_sym_5464 k) ∧
  (∀ i : Fin s, γ i + 2 * aux_sym_2158 k ≤ auxDef_7742 x i)

open Classical in
def AuxNs4035 (x : AuxStruct7 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, auxDef_2407 k s (i + 1) (auxDef_7742 x i) + aux_sym_6769 k s (i + 1) * aux_sym_2158 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) ≤ aux_sym_6769 k s (i + 1) * (k : ℝ) ^ 2 / 3)

def AuxNs2627 (x : AuxStruct7 ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  auxDef_4726 x g τ γ ∧ AuxNs4035 x (fun i f => aux_sym_17 (eval z (u i f)) / J)

def AuxNs1940 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodulePrimeIInfDef_2 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  submoduleDef_45 p _ _ 1 k ⊓ submoduleDef_45 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ aux_sym_8787 p _ n k r ⊔ null p _ n k r τ γ U j) * submoduleDef_45 p _ _ 1 k
end

def logDef_131 : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  aux_sym_8628 k s s / aux_sym_5464 k < (auxDef_12410 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < auxDef_12410 k s ∧ 2 ≤ auxDef_12410 k s * aux_sym_5464 k ∧
  finsetSumDef_30 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → aux_sym_9892 d n k s < aux_sym_5464 k ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_9892 d n k s + 2) * (k + 1)) + 2 ≤ aux_sym_2158 k / k * aux_sym_5464 k ∧
    (k + 2) ^ (2 * k + 2) * ((aux_sym_9892 d n k s + 2) ^ k + 8) ≤ aux_sym_5464 k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ aux_sym_5464 k ∧
  (k : ℝ) * Real.log (aux_sym_5464 k) + k * Real.log (k + 1) + 2 ≤ aux_sym_5464 k / (12 * (k : ℝ) ^ 3)

def cardDef_119 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < aux_sym_5464 k ∧ ∀ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).AuxNs406

def cardSumDef_12 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (aux_sym_4405 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ aux_sym_4405 j f ∧ aux_sym_4405 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * aux_sym_4405 j f) →
    ∃ x : AuxStruct7 ι φ s k, auxDef_4726 x g τ γ ∧ AuxNs4035 x (fun i f => aux_sym_4405 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (aux_sym_5464 k : ℝ) ≤ aux_sym_4405 i f)

def mvpolyLogCardDef_5 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → AuxNs296 k Q J F →
  aux_sym_17 (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def mvpolyCardEvalDef_2 : Prop := mvpolyLogCardDef_5 → logDef_131 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k), (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J →
    mvpolyEvalSumDef_2 s k ((Q + 1) * aux_sym_5464 k) J z ρ u g τ γ → auxDef_4726 x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (aux_sym_5464 k : ℝ) ≤ aux_sym_17 (eval z (u i f)) / J) →
    (listDef_82 ι κ φ n s k x).Val Q J (aux_sym_5721 (s := s) (k := k) n z ρ u)

def mvpolyCardDef_3 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J → mvpolyEvalSumDef_2 s k ((Q + 1) * aux_sym_5464 k) J z ρ u g τ γ →
    ∃ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).Val Q J (aux_sym_5721 (s := s) (k := k) n z ρ u) ∧ AuxNs2627 x J z u g τ γ

def AuxNs4347 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ),
    auxDef_4726 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (aux_sym_10237 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) τ γ
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (finsetSumDef_30 k s (i + 1) * N) →
        ∃ h : (∏ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N,
          (⟨_, h⟩ : aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_1660 κ n x i)

def eval_aux : Prop := AuxNs335 → primeFinsetDef_6 → aux_sym_2246 → logDef_131 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → AuxNs4035 x dq →
    (listDef_82 ι κ φ n s k x).primeSumDef_5 p N y' dp →
    ∀ i : Fin s, aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤ aux_sym_8628 k s i / aux_sym_5464 k

def mvpolyPrimeCardDef_12 : Prop := AuxNs335 → finrankPrimeFinsetDef → primeFinsetDef_6 → aux_sym_2246 → AuxNs4347 → eval_aux → logDef_131 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → N ^ 3 ≤ p → AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → AuxNs4035 x dq →
    (listDef_82 ι κ φ n s k x).primeSumDef_5 p N y' dp →
    auxDef_4726 x g τ γ → mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ

end aux_sym_5167.aux_sym_10514
