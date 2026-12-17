module
public import Proofs.NumberField.NumberFieldMod5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly21

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def mvpolyEvalDef_43 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def mvpolyEvalDef_47 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def auxDef_2360 (m : ℕ) : ℕ := 151200 * m + 302399

def finsetSumDef_99 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (auxDef_2360 m)

def aux_sym_1869 (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (auxDef_2360 m) + d ^ 3 + d ^ 2)))

def auxDef_5897 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := finsetSumDef_99 (fun d n => 4 * E 5 d n) m

def auxDef_1036 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := aux_sym_1869 (C 5) m

def auxDef_6117 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := auxDef_5897 E (2 * m + 1)

def auxDef_3093 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * auxDef_1036 C (2 * m + 1) ^ 2

end aux_sym_5167.AuxNs2404.AuxNs3439
