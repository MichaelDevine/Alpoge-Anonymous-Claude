import Proofs.MvPolynomial.MvpolyLogNnreal2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def aux_sym_7156 (n k : ℕ) (τ : ι → ℝ) : auxDef_6520 ι φ s → ℝ
  | Sum.inl l => aux_sym_5226 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def auxDef_10509 (n : ℕ) (hn : 0 < n) : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) := ⟨(auxDef_3010, 0), hn⟩

def aux_sym_10334 (n k : ℕ) (τ : ι → ℝ) : auxDef_6520 ι φ s → ℕ
  | Sum.inl l => aux_sym_5226 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def auxDef_3497 (n k : ℕ) (τ : ι → ℝ) (a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n) =>
    aux_sym_10334 n k τ v.1.1 * p ^ v.1.2) a

def coeffFinsuppSumDef (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (auxDef_10509 n hn) (N - auxDef_3497 p n k τ a)) (F.coeff a)

def auxDef_6793 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) :=
  coeffFinsuppSumDef p K n k hn τ (p ^ (n - 1) * E) F

def wittDef_9 (n : ℕ) : WittVector p (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(auxDef_3010, j), h.2⟩ else 0

def wittFinsetSumDef (n m : ℕ) : WittVector p (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    wittDef_9 (ι := ι) (φ := φ) (s := s) p K n ^ i

def aux_sym_9237 (n k : ℕ) (τ : ι → ℝ) :
    AuxStruct4 K (fun _ : ι => n) →ₐ[K] AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l) *
      wittFinsetSumDef p K n (aux_sym_5226 n k τ l))

def auxDef_1418 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(auxDef_4315 n k : ℝ) * γ j⌉₊ + n * k

def mvpolyAevalDef_69 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)

def mvpolyDef_299 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n :=
  fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def mvpolyAevalDef_36 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    aux_sym_3628 p (auxDef_12439 κ φ s) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n) :=
  fun i => aeval (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p))
    (mvpolyDef_103 n k τ ρ u i)

def mvpolyDef_111 (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_6520 ι φ s => n :=
  fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (auxDef_7279 s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def auxDef_8765 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :=
  restrictSupport K {a | auxDef_3497 p n k τ a ≤ N}

def submoduleDef_22 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :=
  restrictSupport K {a | auxDef_3497 p n k τ a = N}

open Classical in
def aux_sym_3584 (n : ℕ) (hn : 0 < n) :
    AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) →ₐ[K] AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) :=
  aeval fun v => if v = auxDef_10509 n hn then 1 else X v

def aux_sym_4783 : auxDef_6520 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def auxDef_12350 (n : ℕ) (hn : 0 < n) : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n) :=
  X (auxDef_10509 n hn) ^ p ^ (n - 1)

def auxDef_11982 (n : ℕ) : aux_sym_3628 p (auxDef_6520 ι φ s) (AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + wittDef_9 p K n
  | l => aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K l

end

def auxDef_1843 (n k : ℕ) : ℕ := 3 * auxDef_4315 n k * k ^ 3

end aux_sym_4781.AuxNs1107
