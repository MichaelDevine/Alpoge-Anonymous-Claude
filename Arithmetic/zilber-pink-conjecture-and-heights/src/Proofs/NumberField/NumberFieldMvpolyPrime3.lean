import Proofs.NumberField.NumberFieldMvpolyPrime
import Proofs.WittVector.WittNumberFieldMvpoly9
import Proofs.MvPolynomial.MvpolyPrimeLog3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12 aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

def AuxNs5316 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : aux_sym_87 (fun _ : κ => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_2868 : ℝ),
      3 * auxDef_12410 k s * N < aux_sym_377 p 1 B → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * aux_sym_377 p 1 B + aux_sym_2868 < N →
      auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n
          (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (wittMvpolyPrimeDef_24 p n ρ) (monomial B 1)) * A)

def AuxNs1013 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_2868 : ℝ),
      0 ≤ gg → (gg + 3 * auxDef_12410 k s) * N < E → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * (E : ℝ) + aux_sym_2868 < N →
      auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
        (aux_decl_973 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + auxDef_12410 k s)))
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (aux_sym_2528 p _ _ (X (pl i))) ^ E * A)

def AuxNs4579 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_7604 aux_sym_2868 : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → aux_sym_7604 + aux_sym_2868 < N →
      ∃ S : Finset (aux_sym_87 (fun _ : ι => n)), (∀ J ∈ S, aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N ∧
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              submoduleDef_45 p _ _ 1 aux_sym_7604 ∧
          ∀ i' : Fin s, i' < i → algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N)) ∧
        auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_decl_973 κ n i) (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)


def primeProdDef_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι Unit s k) (N : ℝ),
    auxDef_4726 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (aux_sym_10237 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k (wittMvpolyPrimeDef_24 p n ρ) τ γ (fun j (_ : Unit) => aux_sym_2528 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s), R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (finsetSumDef_30 k s (i + 1) * N) →
        auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_sym_1660 κ n x i)
          ((∏ a, aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def AuxNs2906 : Prop := AuxNs4403 → primeCardProdDef_2 → AuxNs4340 → AuxNs5316 → AuxNs1013 → AuxNs4579 → primeProdDef_3

def AuxNs1878 : Prop := AuxNs5972 → AuxNs4403 → mvpolyPrimeFinsetDef AuxNs32.aux_sym_7090 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (x : AuxStruct7 ι Unit s k) (N : ℝ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (AuxNs32.sz k : ℝ)) →
    ∀ i : Fin s, auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤ aux_sym_8628 k s i / AuxNs32.sz k

def AuxNs5318 : Prop := AuxNs5972 → AuxNs5497 → AuxNs4403 → mvpolyPrimeFinsetDef AuxNs32.aux_sym_7090 → primeProdDef_3 → AuxNs1878 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι Unit s k) (N : ℝ)
    (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (AuxNs32.sz k : ℝ)) →
    auxDef_4726 x (fun j _ => g j) τ γ → mvpolyPrimeDef_17 p n s k z ρ pl g τ γ

def auxDef_4213 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : AuxStruct7 ι Unit s k),
  auxDef_2936 (listDef_82 ι κ Unit n s k x)

def AuxNs2163 : Prop := AuxNs4549 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : AuxStruct7 ι Unit s k),
    (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, numberFieldMvpolyCoeffDef_7 k ((Q + 1) * AuxNs32.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → auxDef_4726 x (fun j _ => g j) τ γ →
    LogStruct6 (listDef_82 ι κ Unit n s k x) Q J q M (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl)
      (auxDef_2857 (s := s) (k := k) n e pl)

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
