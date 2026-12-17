module
public import Proofs.MvPolynomial.MvpolyMatrixDet150

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open MvPolynomial

abbrev auxDef_1885 (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev AuxNs4022 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ auxDef_1885 N q r₁ ⊕
    (auxDef_1885 N q r₁ × Fin N × Fin (N - 1)) ⊕ auxDef_1885 N q r₁ ⊕ Fin 8

namespace AuxNs4022
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : AuxNs4022 N q d r₁ := .inl (b, i)
abbrev aux_sym_2 (ρ : Fin d) : AuxNs4022 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : AuxNs4022 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : AuxNs4022 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : auxDef_1885 N q r₁) : AuxNs4022 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : auxDef_1885 N q r₁) (i : Fin N) (b : Fin (N - 1)) : AuxNs4022 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : auxDef_1885 N q r₁) : AuxNs4022 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev aux_sym_62 (k : Fin 8) : AuxNs4022 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev aux_sym_5344 : AuxNs4022 N q d r₁ := aux_sym_62 0
abbrev aux_sym_18 : AuxNs4022 N q d r₁ := aux_sym_62 1
abbrev aux_decl_26 : AuxNs4022 N q d r₁ := aux_sym_62 2
abbrev a : AuxNs4022 N q d r₁ := aux_sym_62 3
abbrev aux_sym_135 : AuxNs4022 N q d r₁ := aux_sym_62 4
abbrev g : AuxNs4022 N q d r₁ := aux_sym_62 5
abbrev aux_decl_149 : AuxNs4022 N q d r₁ := aux_sym_62 6
abbrev aux_decl_148 : AuxNs4022 N q d r₁ := aux_sym_62 7
end AuxNs4022

abbrev auxDef_11688 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (auxDef_1885 N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def mvpolyMatrixSumDef_12 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (AuxNs4022 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (AuxNs4022.y b j)

def mvpolyMatrixDetDef_10 (j : Fin N) : MvPolynomial (AuxNs4022 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (AuxNs4022.y b (auxDef_7887 j i)) : MvPolynomial (AuxNs4022 N q d r₁) R))

def mvpolyFinsetProdDef_4 (G : auxDef_1885 N q r₁ → ℕ) (g : auxDef_1885 N q r₁) : MvPolynomial (AuxNs4022 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (AuxNs4022.u g') ^ G g'

def mvpolyMatrixSumDef_11 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : auxDef_1885 N q r₁ → ℕ) (aux_sym_4881 : ℕ) : auxDef_11688 N q d r₁ → MvPolynomial (AuxNs4022 N q d r₁) R
  | .inl (ρ, i, b) => X (AuxNs4022.n ρ i b) - X (AuxNs4022.aux_sym_2 ρ) * mvpolyMatrixSumDef_12 R B (h_step_30785 ρ) i b
  | .inr (.inl ρ) => X (AuxNs4022.n' ρ) - X (AuxNs4022.aux_sym_2 ρ) * X AuxNs4022.aux_sym_5344
  | .inr (.inr (.inl k)) =>
    ![X AuxNs4022.aux_sym_18 - (∑ ρ : Fin d, X (AuxNs4022.aux_sym_2 ρ)) ^ e * X AuxNs4022.aux_sym_5344,
      X AuxNs4022.aux_decl_26 - X AuxNs4022.aux_sym_18 * ∏ g : auxDef_1885 N q r₁, X (AuxNs4022.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * mvpolyMatrixSumDef_12 R B g.1 i b - X (AuxNs4022.u g) ^ (g.2 i : ℕ) * X (AuxNs4022.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : auxDef_1885 N q r₁, X (AuxNs4022.A g) * mvpolyFinsetProdDef_4 R G g) - C (M : R) ^ aux_sym_4881,
      C (M₀ : R) * mvpolyMatrixDetDef_10 R j₁ - X AuxNs4022.g * X AuxNs4022.a,
      C (M₀ : R) * (mvpolyMatrixDetDef_10 R j₂ + C (aux_sym_4775 : R) * mvpolyMatrixDetDef_10 R j₁) - X AuxNs4022.g * X AuxNs4022.aux_sym_135,
      X AuxNs4022.aux_decl_149 * X AuxNs4022.a + X AuxNs4022.aux_decl_148 * X AuxNs4022.aux_sym_135 - C (M₀ : R)] k
end

def auxDef_3843 {N q d r₁ : ℕ} : ℕ → AuxNs4022 N q d r₁
  | 0 => AuxNs4022.aux_decl_26
  | _ + 1 => AuxNs4022.aux_sym_135

end aux_sym_5167.AuxNs191.AuxNs380
