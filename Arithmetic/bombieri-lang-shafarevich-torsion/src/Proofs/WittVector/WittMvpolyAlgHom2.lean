import Proofs.MvPolynomial.MvpolyPrimeLog2
import Proofs.MvPolynomial.MvpolySubmodulePrime11

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def aux_sym_2376 (n k : ℕ) (τ : ι → ℝ) : auxDef_1121 ι φ s → ℝ
  | Sum.inl l => aux_sym_10288 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def aux_decl_148 (n : ℕ) (hn : 0 < n) : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) := ⟨(aux_sym_6521, 0), hn⟩

def aux_sym_6459 (n k : ℕ) (τ : ι → ℝ) : auxDef_1121 ι φ s → ℕ
  | Sum.inl l => aux_sym_10288 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def aux_sym_6278 (n k : ℕ) (τ : ι → ℝ) (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) => aux_sym_6459 n k τ v.1.1 * p ^ v.1.2) a

def aux_sym_10033 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) (F.coeff a)

def auxDef_260 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) :=
  aux_sym_10033 p K n k hn τ (p ^ (n - 1) * E) F

def wittDef_24 (n : ℕ) : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(aux_sym_6521, j), h.2⟩ else 0

def aux_sym_9925 (n aux_sym_2730 : ℕ) : WittVector p (AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((aux_sym_2730 + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittDef_24 (ι := ι) (φ := φ) (s := s) p K n ^ i

def algHomDef_25 (n k : ℕ) (τ : ι → ℝ) : AuxStruct4 K (fun _ : ι => n) →ₐ[K] AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) * aux_sym_9925 p K n (aux_sym_10288 n k τ l))

def aux_sym_7535 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(aux_sym_6686 n k : ℝ) * γ j⌉₊ + n * k

def mvpolyAevalDef_55 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)
def mvpolyDef_340 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n :=
  fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def mvpolyAevalDef_29 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    aux_sym_3628 p (auxDef_12142 κ φ s) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n) :=
  fun i => aeval (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_326 n k τ ρ u i)
def mvpolyDef_67 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι φ s => n :=
  fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (aux_sym_671 s j f))) ^ g j f
end

def auxDef_4944 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ aux_sym_10514.submodulePrimeIInfDef_2 p n k (mvpolyAevalDef_55 p n ρ) τ γ (mvpolyDef_340 p n u g) i,
    algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 (s := s) n k τ) (aux_sym_7535 n k γ i) ∧
    auxDef_260 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ (aux_sym_7535 n k γ i) (algHomDef_25 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ P) ∈
      null p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (mvpolyAevalDef_29 (s := s) p n k τ ρ u) (aux_decl_585 (s := s) n k τ u) (auxDef_6641 k γ) (mvpolyDef_67 (s := s) p n g) (i + 1)

def mvpolyPrimeDef_27 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
    algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 (s := s) n k τ) E →
  ∀ z' : auxDef_1121 ι φ s → ℤ, auxDef_1642 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z') (auxDef_260 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ E (algHomDef_25 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 →
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P = 0

def auxDef_13722 : Prop := auxDef_4944 → mvpolyPrimeDef_27 → mvpolyPrimeCardDef_4

end aux_sym_5167.E.AuxNs5223
