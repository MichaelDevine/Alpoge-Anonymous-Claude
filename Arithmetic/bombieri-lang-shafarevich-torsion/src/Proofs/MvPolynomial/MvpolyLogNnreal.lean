import Proofs.MvPolynomial.MvpolyZmodPrime

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

abbrev auxDef_1121 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev auxDef_12142 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def aux_sym_6521 : auxDef_1121 ι φ s := Sum.inr (Sum.inl ())
def aux_sym_1981 (j : Fin s) (f : φ) (a : Fin 4) : auxDef_1121 ι φ s := Sum.inr (Sum.inr ((j, f), a))

def aux_sym_6686 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def auxDef_6706 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def aux_sym_1369 (k : ℕ) : ℕ := 1000 * k ^ 8
def auxDef_12700 (k : ℕ) : ℕ := 4 * k
def aux_sym_10288 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(aux_sym_6686 n k : ℝ) * τ l⌉₊
def aux_sym_1547 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (auxDef_1121 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def auxDef_709 (n k : ℕ) : ℝ := (1 / (aux_sym_6686 n k : ℝ) + auxDef_6706 k) / auxDef_12700 k
def aux_decl_585 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : auxDef_1121 ι φ s → ℝ
  | Sum.inl l => aux_sym_10288 n k τ l * auxDef_709 n k
  | Sum.inr (Sum.inl _) => auxDef_709 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (auxDef_12700 k : ℝ)), aux_sym_1547 (aux_sym_10288 n k τ) (u j f) * auxDef_709 n k,
      (1 / 4 + auxDef_6706 k) / auxDef_12700 k, (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / auxDef_12700 k] : Fin 4 → ℝ) a
def auxDef_6641 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / auxDef_12700 k
def aux_sym_671 (s : ℕ) (j : ℕ) (f : φ) : auxDef_1121 ι φ s := if h : j < s then aux_sym_1981 ⟨j, h⟩ f 0 else aux_sym_6521
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def aux_sym_6111 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((aux_sym_6686 n k : ℝ) * Real.log q)⌉₊
def aux_sym_9412 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : auxDef_1121 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ aux_sym_9412 q z u j f,
      ((q : ℤ) ^ aux_sym_6111 n k q J * (q : ℤ) ^ (aux_sym_9412 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ aux_sym_6111 n k q J * (q : ℤ) ^ (aux_sym_9412 q z u j f + 1) -
        ((q : ℤ) ^ aux_sym_6111 n k q J * (q : ℤ) ^ (aux_sym_9412 q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : auxDef_1121 ι φ s → ℕ
  | Sum.inl l => aux_sym_6111 n k q J * aux_sym_10288 n k τ l
  | Sum.inr (Sum.inl _) => aux_sym_6111 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![aux_sym_9412 q z u j f, aux_sym_6111 n k q J * aux_sym_1547 (aux_sym_10288 n k τ) (u j f), aux_sym_9412 q z u j f + 1,
      aux_sym_6111 n k q J + 1] : Fin 4 → ℕ) a
def mvpolyDef_326 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    auxDef_12142 κ φ s → MvPolynomial (auxDef_1121 ι φ s) ℤ
  | Sum.inl i => hom (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (u j f)) (u j f) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1),
      X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1] : Fin 2 → MvPolynomial (auxDef_1121 ι φ s) ℤ) a
end

end aux_sym_5167.E.AuxNs5223
