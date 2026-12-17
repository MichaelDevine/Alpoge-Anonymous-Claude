import Proofs.WittVector.WittMvpolyAlgHom2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def submoduleDef_113 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :=
  restrictSupport K {a | aux_sym_6278 p n k τ a ≤ N}
def submoduleDef_14 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :=
  restrictSupport K {a | aux_sym_6278 p n k τ a = N}
open Classical in
def aux_sym_8476 (n : ℕ) (hn : 0 < n) : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) →ₐ[K] AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) :=
  aeval fun v => if v = aux_decl_148 n hn then 1 else X v
def aux_sym_1220 : auxDef_1121 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def auxDef_12315 (n : ℕ) (hn : 0 < n) : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) := X (aux_decl_148 n hn) ^ p ^ (n - 1)
def auxDef_11057 (n : ℕ) : aux_sym_3628 p (auxDef_1121 ι φ s) (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + wittDef_24 p K n
  | l => aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K l
end

def auxDef_6463 (n k : ℕ) : ℕ := 3 * aux_sym_6686 n k * k ^ 3

def AuxNs5244 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)),
  (F ∈ submoduleDef_113 p K n k τ N → G ∈ submoduleDef_113 p K n k τ N' → aux_sym_10033 p K n k hn τ (N + N') (F * G) = aux_sym_10033 p K n k hn τ N F * aux_sym_10033 p K n k hn τ N' G) ∧
  aux_sym_10033 (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (aux_decl_148 n hn) ^ N' ∧
  aux_sym_10033 p K n k hn τ N (F + G) = aux_sym_10033 p K n k hn τ N F + aux_sym_10033 p K n k hn τ N G ∧
  (∀ c : K, aux_sym_10033 p K n k hn τ N (c • F) = c • aux_sym_10033 p K n k hn τ N F) ∧
  (F ∈ submoduleDef_113 p K n k τ N → aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_14 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ submoduleDef_45 p _ K 1 d → aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_45 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ submoduleDef_45 p _ K (aux_sym_1220 (ι := ι) (φ := φ) (s := s)) d → aux_sym_10033 p K n k hn τ N F ∈ submoduleDef_45 p _ K aux_sym_1220 d) ∧
  (∀ E : ℕ, F ∈ submoduleDef_45 p _ K (aux_sym_2376 n k τ) E ↔ F ∈ submoduleDef_113 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submoduleDef_14 p K n k τ N → aux_sym_10033 p K n k hn τ N (aux_sym_8476 K n hn G) = G)

def mvpolyPrimeDef_26 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : AuxStruct4 K (fun _ : ι => n)),
  algHomDef_25 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (aux_decl_148 n hn) = 0} ∧
  algHomDef_25 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K aux_sym_1220 0 ∧
  (∀ d e : ℝ, P ∈ submoduleDef_45 p _ K 1 d → P ∈ submoduleDef_45 p _ K (fun l => (aux_sym_10288 n k τ l : ℝ)) e →
    algHomDef_25 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K (aux_sym_2376 n k τ) (e + (n - 1) * d) ∧
    algHomDef_25 (s := s) (φ := φ) p K n k τ P ∈ submoduleDef_45 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, algHomDef_25 (s := s) (φ := φ) p K n k τ (aux_sym_2528 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    aux_sym_2528 p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → auxDef_1121 ι φ s) U))

def wittMvpolyPrimeDef_20 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom (mvpolyAevalDef_55 p n ρ i)).coeff j =
    (aux_sym_9925 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) *
      aeval (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n) (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i))).coeff j ∧
  aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn ((mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n) (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i))).coeff j

def mvpolyPrimeCoeffDef_18 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i) * p ^ j)

def mvpolyPrimeDef_24 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyAevalDef_55 p n ρ), ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A) ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k) (algHomDef_25 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p n k τ ρ u) * submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_6463 n k : ℝ))

def primeCoeffDef_2 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (aux_sym_2730 : ℕ), ∀ j < n,
  (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p K n aux_sym_2730).coeff j ∈ submoduleDef_113 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = aux_sym_6521 ∧ 0 < v.1.2}

def wittPrimeFinsetDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def auxDef_4125 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → primeCoeffDef_2 → wittPrimeFinsetDef_5 → wittMvpolyPrimeDef_20 → mvpolyPrimeCoeffDef_18 → mvpolyPrimeDef_24

def auxDef_11788 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_340 p n u g j f * A) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k) (algHomDef_25 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ (mvpolyDef_340 p n u g j f * A)) ∈
      (Submodule.span _ {mvpolyDef_67 (s := s) p n g j f} ⊔ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p n k τ ρ u)) *
        submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_6463 n k : ℝ))

def mvpolyPrimeCoeffDef_21 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι φ s => n),
    α ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧
    1 = auxDef_12315 p _ n hn ^ a * α + aux_sym_2528 p _ _ (X (aux_sym_1981 j f 0)) ^ G * β +
      ((mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def mvpolyPrimeCoeffDef_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : auxDef_12142 κ φ s),
  ((mvpolyAevalDef_29 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_326 n k τ ρ u i)) ∧
    ((mvpolyAevalDef_29 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p n k τ ρ u)

def AuxNs1730 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → mvpolyPrimeCoeffDef_2 → auxDef_11788

def mvpolyCardDef_15 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (aux_sym_10966 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (aux_sym_10288 n k τ l : ℝ) ≤ aux_sym_6686 n k * τ l + 1 ∧ aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (aux_sym_6686 n k : ℝ) * γ i + n * k ≤ aux_sym_7535 n k γ i ∧
    n * k + aux_sym_7535 n k γ i ≤ auxDef_6463 n k ∧ auxDef_709 n k * aux_sym_7535 n k γ i ≤ auxDef_6641 k γ i) ∧
  4 * auxDef_6463 n k + 2 * k ≤ aux_sym_1369 k

def auxDef_13772 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → mvpolyPrimeDef_24 → auxDef_11788 → mvpolyPrimeCoeffDef_21 → mvpolyPrimeCoeffDef_2 → mvpolyCardDef_15 → auxDef_4944

end aux_sym_5167.E.AuxNs5223
