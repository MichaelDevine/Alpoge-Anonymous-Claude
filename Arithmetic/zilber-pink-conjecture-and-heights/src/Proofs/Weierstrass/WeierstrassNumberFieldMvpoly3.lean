import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.Derivation.DerivationMvpolyMatrix46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs5688

open NumberField MvPolynomial

noncomputable section

def mvpolyOptionAevalDef_14 {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def numberFieldMvpolyFinrankDef_100 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          aux_sym_8266.aux_decl_372 (mvpolyOptionAevalDef_14 F x y i) ≤ ε * ∑ j, aux_sym_8266.aux_decl_372 (x j) +
            A * (aux_sym_8266.numberFieldFinrankLogDef_31 K + (Module.finrank ℚ K : ℝ) ^ B)

structure aux_sym_6597 where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  aux_sym_4572 : l ≠ 0
  aux_sym_6887 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  aux_sym_8244 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : aux_sym_6597)

def aux_decl_281 (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def complexDef_3 (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def aux_sym_874 {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => aux_decl_281 E (z i)) fun i => complexDef_3 E (z i)

def complexSumDef_49 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → aux_sym_874 E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def finrankSubmoduleComplexDef_5 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | complexSumDef_49 E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def aux_sym_3781 (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (finrankSubmoduleComplexDef_5 E (aux_sym_1422.mvpolyIdealComplexDef_50 q) : ℤ) - (aux_sym_2662.mvpolyIdealComplexDef_34 q : ℤ)

def mvpolyIdealComplexDef_31 : Prop :=
  numberFieldMvpolyFinrankDef_100 → ∀ (E : aux_sym_6597) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ aux_sym_3781 E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → aux_sym_3781 E n q < e → ∃ q' ∈ Qs, q' ≤ q

def auxDef_11480 : Prop :=
  numberFieldMvpolyFinrankDef_100 → ∀ (E : aux_sym_6597) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → aux_sym_3781 E n q < aux_sym_3781 E n q'}.Finite

def complexDef_495 : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : aux_sym_6597, E.l = l

end

end AuxNs5688
