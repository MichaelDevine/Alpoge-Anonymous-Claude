import Proofs.WittVector.WittMvpolyPrime11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_2376 auxDef_260 algHomDef_25 submoduleDef_14 AuxNs5244 mvpolyPrimeDef_26 primeCoeffDef_2 wittPrimeFinsetDef_5 aux_sym_7535
  auxDef_6463 aux_sym_9925 auxDef_11057 aux_sym_8476 auxDef_12315)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittMvpolyEvalDef_5 (ρ : κ → MvPolynomial ι (AuxNs265 p)) : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)
def auxDef_2733 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n :=
  fun j _ => aux_sym_2528 p _ _ (X (u j)) ^ g j
end

def mvpolyFinsuppDef_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def mvpolyPrimeDef_15 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    mvpolyFinsuppDef_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ aux_sym_10514.submodulePrimeIInfDef_2 p n k (wittMvpolyEvalDef_5 p n ρ) τ γ (auxDef_2733 p n u g) i,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (aux_sym_7535 n k γ i) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (aux_sym_7535 n k γ i) (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) ∈
      null p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) (auxDef_10361 n k τ u) (auxDef_6641 k γ)
        (auxDef_2733 p n (auxDef_11943 s) g) (i + 1)

def AuxNs6774 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom (wittMvpolyEvalDef_5 p n ρ i)).coeff j =
    (aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n (E i) *
      eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n) (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i))).coeff j ∧
  aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn ((wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n) (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i))).coeff j

def AuxNs6797 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ (E i * p ^ j)

def mvpolyPrimeDef_13 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → mvpolyFinsuppDef_2 n k τ ρ E →
  ∀ c ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (wittMvpolyEvalDef_5 p n ρ), ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A) ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k) (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) * submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_6463 n k : ℝ))

def auxDef_8648 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → primeCoeffDef_2 → wittPrimeFinsetDef_5 → AuxNs6774 → AuxNs6797 → mvpolyPrimeDef_13

def AuxNs3791 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (auxDef_2733 p n u g j () * A) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k) (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (auxDef_2733 p n u g j () * A)) ∈
      (Submodule.span _ {auxDef_2733 p n (auxDef_11943 (ι := ι) s) g j ()} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u))) * submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_6463 n k : ℝ))

def mvpolyPrimeCoeffDef_17 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ) (j : Fin s),
  ((wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n),
    α ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧
    1 = auxDef_12315 p _ n hn ^ a * α + aux_sym_2528 p _ _ (X (aux_sym_1981 j () 0)) ^ G * β +
      ((wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def auxDef_10443 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (aux_sym_10288 n k τ l : ℝ) ≤ aux_sym_6686 n k * τ l + 1 ∧ aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (aux_sym_6686 n k : ℝ) * γ i + n * k ≤ aux_sym_7535 n k γ i ∧ n * k + aux_sym_7535 n k γ i ≤ auxDef_6463 n k ∧ auxDef_709 n k * aux_sym_7535 n k γ i ≤ auxDef_6641 k γ i) ∧
  4 * auxDef_6463 n k + 2 * k ≤ aux_sym_1369 k

def auxDef_3183 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → mvpolyPrimeDef_13 → AuxNs3791 → mvpolyPrimeCoeffDef_17 → auxDef_10443 → mvpolyPrimeDef_15

def AuxNs5804 : Prop := mvpolyPrimeDef_15 → primeDef_26 → mvpolyPrimeCardDef_4

end aux_sym_5167.aux_sym_10058.AuxNs5223
