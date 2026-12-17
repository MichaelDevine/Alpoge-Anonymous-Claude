module
public import Proofs.NumberField.NumberFieldPlaceMatrix7
public import Proofs.WittVector.WittNumberFieldMvpoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open MvPolynomial

abbrev AuxNs2444 (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace AuxNs2444
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : AuxNs2444 N q d := .inl (b, i)
abbrev aux_sym_2 (ρ : Fin d) : AuxNs2444 N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : AuxNs2444 N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : AuxNs2444 N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : AuxNs2444 N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : AuxNs2444 N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
abbrev A (f : Fin q) : AuxNs2444 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev aux_sym_62 (k : Fin 8) : AuxNs2444 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev aux_sym_5344 : AuxNs2444 N q d := aux_sym_62 0
abbrev aux_sym_18 : AuxNs2444 N q d := aux_sym_62 1
abbrev aux_decl_26 : AuxNs2444 N q d := aux_sym_62 2
abbrev a : AuxNs2444 N q d := aux_sym_62 3
abbrev aux_sym_135 : AuxNs2444 N q d := aux_sym_62 4
abbrev g : AuxNs2444 N q d := aux_sym_62 5
abbrev aux_decl_149 : AuxNs2444 N q d := aux_sym_62 6
abbrev aux_decl_148 : AuxNs2444 N q d := aux_sym_62 7
end AuxNs2444

abbrev auxDef_4446 (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def auxDef_7887 {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def auxDef_4939 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (AuxNs2444 N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (AuxNs2444.y b j)

def aux_sym_10500 (j : Fin N) : MvPolynomial (AuxNs2444 N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (AuxNs2444.y b (auxDef_7887 j i)) : MvPolynomial (AuxNs2444 N q d) R))

def aux_sym_8391 (f : Fin q) : MvPolynomial (AuxNs2444 N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (AuxNs2444.u f' i)

def mvpolyMatrixSumDef_3 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : auxDef_4446 N q d → MvPolynomial (AuxNs2444 N q d) R
  | .inl (ρ, i, b) => X (AuxNs2444.n ρ i b) - X (AuxNs2444.aux_sym_2 ρ) * auxDef_4939 R B (h_step_30785 ρ) i b
  | .inr (.inl ρ) => X (AuxNs2444.n' ρ) - X (AuxNs2444.aux_sym_2 ρ) * X AuxNs2444.aux_sym_5344
  | .inr (.inr (.inl k)) =>
    ![X AuxNs2444.aux_sym_18 - (∑ ρ : Fin d, X (AuxNs2444.aux_sym_2 ρ)) ^ e * X AuxNs2444.aux_sym_5344,
      X AuxNs2444.aux_decl_26 - X AuxNs2444.aux_sym_18 * ∏ f : Fin q, ∏ i : Fin N, X (AuxNs2444.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * auxDef_4939 R B f i b - X (AuxNs2444.u f i) ^ r * X (AuxNs2444.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (AuxNs2444.A f) * aux_sym_8391 R f) - C (M : R),
      C (M₀ : R) * aux_sym_10500 R j₁ - X AuxNs2444.g * X AuxNs2444.a,
      C (M₀ : R) * (aux_sym_10500 R j₂ + C (aux_sym_4775 : R) * aux_sym_10500 R j₁) - X AuxNs2444.g * X AuxNs2444.aux_sym_135,
      X AuxNs2444.aux_decl_149 * X AuxNs2444.a + X AuxNs2444.aux_decl_148 * X AuxNs2444.aux_sym_135 - C (M₀ : R)] k
end

def auxDef_5413 {N q d : ℕ} : ℕ → AuxNs2444 N q d
  | 0 => AuxNs2444.aux_decl_26
  | _ + 1 => AuxNs2444.aux_sym_135

end aux_sym_5167.AuxNs191.AuxNs380
