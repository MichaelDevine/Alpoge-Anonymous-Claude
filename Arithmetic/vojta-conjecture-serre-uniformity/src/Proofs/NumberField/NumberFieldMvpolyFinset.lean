module
public import Proofs.NumberField.NumberFieldComputable
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height MvPolynomial

def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def mvpolyEvalDef_20 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def mvpolyEvalDef_56 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def auxDef_6405 (g : ℕ) : ℕ := g * (g + 3)

def auxDef_830 (g : ℕ) : ℕ := 108 * g + 3

def finsetSumDef_37 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, auxDef_830 (E d (auxDef_2360 m))

def auxDef_3652 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  finsetSumDef_37 (fun d n => auxDef_6405 (E 5 d n)) m

def auxDef_1267 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := auxDef_3652 E (2 * m + 1)

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
