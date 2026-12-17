import Proofs.MvPolynomial.MvpolyPrimeLog9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open MvPolynomial

abbrev auxDef_6520 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev auxDef_12439 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def auxDef_3010 : auxDef_6520 ι φ s := Sum.inr (Sum.inl ())

def auxDef_11943 (j : Fin s) (f : φ) (a : Fin 4) : auxDef_6520 ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def auxDef_4315 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def auxDef_11171 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def auxDef_12524 (k : ℕ) : ℕ := 1000 * k ^ 8

def auxDef_4985 (k : ℕ) : ℕ := 4 * k

def aux_sym_5226 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(auxDef_4315 n k : ℝ) * τ l⌉₊

def aux_sym_10427 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def aux_sym_45 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (auxDef_6520 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (auxDef_3010 : auxDef_6520 ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def auxDef_7826 (n k : ℕ) : ℝ := (1 / (auxDef_4315 n k : ℝ) + auxDef_11171 k) / auxDef_4985 k

def mvpolyDef_167 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : auxDef_6520 ι φ s → ℝ
  | Sum.inl l => aux_sym_5226 n k τ l * auxDef_7826 n k
  | Sum.inr (Sum.inl _) => auxDef_7826 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (auxDef_4985 k : ℝ)),
      aux_sym_10427 (aux_sym_5226 n k τ) (u j f) * auxDef_7826 n k,
      (1 / 4 + auxDef_11171 k) / auxDef_4985 k,
      (1 / (auxDef_4315 n k : ℝ) + 2 * auxDef_11171 k) / auxDef_4985 k] : Fin 4 → ℝ) a

def auxDef_2740 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / auxDef_4985 k

def auxDef_7279 (s : ℕ) (j : ℕ) (f : φ) : auxDef_6520 ι φ s :=
  if h : j < s then auxDef_11943 ⟨j, h⟩ f 0 else auxDef_3010

def mvpolyEvalProdDef_2 [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def aux_sym_454 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((auxDef_4315 n k : ℝ) * Real.log q)⌉₊

def auxDef_11084 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def mvpolyEvalDef_49 (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    auxDef_6520 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ auxDef_11084 q z u j f,
      ((q : ℤ) ^ aux_sym_454 n k q J * (q : ℤ) ^ (auxDef_11084 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ aux_sym_454 n k q J * (q : ℤ) ^ (auxDef_11084 q z u j f + 1) -
        ((q : ℤ) ^ aux_sym_454 n k q J * (q : ℤ) ^ (auxDef_11084 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def mvpolyDef_246 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    auxDef_6520 ι φ s → ℕ
  | Sum.inl l => aux_sym_454 n k q J * aux_sym_5226 n k τ l
  | Sum.inr (Sum.inl _) => aux_sym_454 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![auxDef_11084 q z u j f,
      aux_sym_454 n k q J * aux_sym_10427 (aux_sym_5226 n k τ) (u j f),
      auxDef_11084 q z u j f + 1, aux_sym_454 n k q J + 1] : Fin 4 → ℕ) a

def mvpolyDef_103 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : auxDef_12439 κ φ s → MvPolynomial (auxDef_6520 ι φ s) ℤ
  | Sum.inl i => aux_sym_45 (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![aux_sym_45 (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (u j f)) (u j f) -
        X (auxDef_11943 j f 0) * X (auxDef_11943 j f 1),
      X (auxDef_11943 j f 2) * X auxDef_3010 + X (auxDef_11943 j f 3) * X (auxDef_11943 j f 0) - 1] :
      Fin 2 → MvPolynomial (auxDef_6520 ι φ s) ℤ) a

end

end aux_sym_4781.AuxNs1107
