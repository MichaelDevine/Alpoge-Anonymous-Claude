module
public import Proofs.WittVector.WittNumberFieldMvpoly20
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.MvPolynomial.MvpolySubmodulePrimeNeZero2
public import Proofs.Prime.CoprimeLogFinset2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_349
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

abbrev AuxStruct24 (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace AuxStruct24
variable {r : ℕ}
abbrev aux_decl_274 : AuxStruct24 r := .inl 0
abbrev aux_sym_246 : AuxStruct24 r := .inl 1
abbrev aux_decl_275 : AuxStruct24 r := .inl 2
abbrev aux_sym_3389 : AuxStruct24 r := .inl 3
abbrev a : AuxStruct24 r := .inl 4
abbrev b : AuxStruct24 r := .inl 5
abbrev c : AuxStruct24 r := .inl 6
abbrev m : AuxStruct24 r := .inl 7
abbrev s : AuxStruct24 r := .inl 8
abbrev t : AuxStruct24 r := .inl 9
abbrev aux_sym_18 : AuxStruct24 r := .inl 10
abbrev q (i : Fin 3) : AuxStruct24 r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : AuxStruct24 r := .inr (.inr (v, j))
end AuxStruct24

def aux_sym_9569 (r : ℕ) (v : Fin 3) : MvPolynomial (AuxStruct24 r) ℤ := ∏ j, X (AuxStruct24.u v j) ^ ex r j
def aux_sym_5421 (r : ℕ) : MvPolynomial (AuxStruct24 r) ℤ := ∏ v, ∏ j, X (AuxStruct24.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (AuxStruct24 r) ℤ :=
  ![X AuxStruct24.aux_decl_275 - aux_sym_9569 r 0 * (aux_sym_9569 r 2 * X (AuxStruct24.q 1) + X AuxStruct24.aux_sym_246 ^ r * aux_sym_9569 r 1 * X (AuxStruct24.q 2)),
    X AuxStruct24.aux_sym_3389 - aux_sym_9569 r 1 * (aux_sym_9569 r 2 * X (AuxStruct24.q 0) - X AuxStruct24.aux_decl_274 ^ r * aux_sym_9569 r 0 * X (AuxStruct24.q 2)),
    X AuxStruct24.a - X AuxStruct24.aux_decl_274 ^ r * X AuxStruct24.aux_decl_275,
    X AuxStruct24.b - X AuxStruct24.aux_sym_246 ^ r * X AuxStruct24.aux_sym_3389,
    X AuxStruct24.c - (X AuxStruct24.a + X AuxStruct24.b),
    X AuxStruct24.m - (X AuxStruct24.s * X AuxStruct24.b + X AuxStruct24.t * X AuxStruct24.a),
    X AuxStruct24.aux_sym_18 - aux_sym_5421 r]
def aux_sym_734 (r : ℕ) : ℕ → AuxStruct24 r
  | 0 => AuxStruct24.aux_sym_18
  | _ + 1 => AuxStruct24.c

def aux_sym_4230 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def aux_sym_4202 (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def aux_sym_157 (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => aux_sym_4230 m * (l - (2 * s + 1))
  | j + 1 => aux_sym_4202 d κ (j + 1)
def aux_sym_9676 (d r s l m κ : ℕ) (τ : AuxStruct24 r → ℝ) : ℕ → ℝ
  | 0 => d * aux_sym_4230 m * ((τ AuxStruct24.aux_decl_275 + τ AuxStruct24.aux_sym_3389) * (l + s) + (τ AuxStruct24.aux_decl_274 + τ AuxStruct24.aux_sym_246) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ AuxStruct24.a) (max (τ AuxStruct24.b) (τ AuxStruct24.c)) +
      ((d - 1) * τ AuxStruct24.c + τ AuxStruct24.m) * ∑ i ∈ Finset.range (j + 1), (aux_sym_4202 d κ (i + 1) : ℝ)
def aux_sym_5822 (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1))

def auxDef_1961 (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ K h ∈ submoduleDef_110 p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def submodulePrimeAevalDef (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : AuxStruct24 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (AuxStruct4 K fun _ : AuxStruct24 r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aux_sym_3790 p (fun _ : AuxStruct24 r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, aux_sym_2528 p _ K (X (aux_sym_734 r j, i))) ^ g j

def primeProdDef_3 : Prop :=
  ∀ s l m κ d r k : ℕ, auxDef_1961 s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → aux_sym_5822 d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : AuxStruct24 r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i, X (AuxStruct24.c, i) ^ e i * X (AuxStruct24.m, i) ^ e' i) ∈
        submodulePrimeAevalDef p (aux_sym_1256.aux_sym_7932 p) d r m k τ (aux_sym_9676 d r s l m κ τ) (aux_sym_157 d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def aux_sym_2211 (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def aux_sym_7133 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure aux_sym_4804 (d r : ℕ) (δ h o : ℝ) (z : AuxStruct24 r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z AuxStruct24.c ≠ 0 ∧ z AuxStruct24.m ≠ 0
  all : ∀ x, aux_sym_2211 (z x) ≤ 10 * d * h
  aux_sym_7269 : ∀ x ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.a, AuxStruct24.b, AuxStruct24.c} : Set (AuxStruct24 r)), aux_sym_2211 (z x) ≤ h + o
  unit : aux_sym_2211 (z AuxStruct24.aux_decl_274) ≤ h / r + o ∧ aux_sym_2211 (z AuxStruct24.aux_sym_246) ≤ h / r + o
  small : aux_sym_2211 (z AuxStruct24.m) ≤ o
  aux_sym_6833 : d * (h - o) ≤ aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.c))
  lo : d * (aux_sym_2211 (z AuxStruct24.aux_decl_275) + aux_sym_2211 (z AuxStruct24.aux_sym_3389) + h * (δ - 6 / r) - o) ≤ aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.aux_sym_18))
  hi : aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.aux_sym_18)) ≤ 10 * d * h
end Field

def numberFieldFinrankDef_95 (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - δ) * aux_sym_4157.ht x →
      cF d r * aux_sym_7133 F ≤ aux_sym_4157.ht x →
      ∃ (h : ℝ) (z : AuxStruct24 r → 𝓞 F), aux_sym_4157.ht x ≤ h ∧ aux_sym_4804 d r (δ / 2 ^ (d + 2)) h (cF d r * aux_sym_7133 F) z

def aux_sym_9056 (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def aux_sym_9989 (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def aux_sym_5446 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := aux_sym_9056 d t * cF d (aux_sym_9056 d t) + J₀ + Q + 1

def AuxNs1830 : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), numberFieldFinrankDef_95 cF → primeProdDef_3 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → auxDef_1961 s (aux_sym_9989 s d t) m κ →
    wittNumberFieldMvpolyDef_16 d (AuxStruct24 (aux_sym_9056 d t)) (Fin 7) (m + 1) (d + 1) (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ) J₀ Q →
    aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (aux_sym_5446 cF d t J₀ Q)

end aux_sym_5167.aux_sym_349
