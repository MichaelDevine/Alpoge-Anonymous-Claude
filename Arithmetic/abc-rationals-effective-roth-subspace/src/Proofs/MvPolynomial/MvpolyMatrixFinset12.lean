import Proofs.MvPolynomial.MvpolyMatrixDet177

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def mvpolyProdDef_9 (G : ℕ) (f : Fin q) : MvPolynomial (AuxNs2444 N q d) R := ∏ i : Fin N, X (AuxNs2444.u f i) ^ G

def mvpolyFinsetProdDef_5 (G : ℕ) (f : Fin q) : MvPolynomial (AuxNs2444 N q d) R := ∏ f' ∈ Finset.univ.erase f, mvpolyProdDef_9 R G f'

def mvpolyMatrixSumDef_15 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ)
    (j₁ j₂ : Fin N)
    (e G aux_sym_4881 r : ℕ) : auxDef_4446 N q d → MvPolynomial (AuxNs2444 N q d) R
  | .inl (ρ, i, b) => X (AuxNs2444.n ρ i b) - X (AuxNs2444.aux_sym_2 ρ) * auxDef_4939 R B (h_step_30785 ρ) i b
  | .inr (.inl ρ) => X (AuxNs2444.n' ρ) - X (AuxNs2444.aux_sym_2 ρ) * X AuxNs2444.aux_sym_5344
  | .inr (.inr (.inl k)) =>
    ![X AuxNs2444.aux_sym_18 - (∑ ρ : Fin d, X (AuxNs2444.aux_sym_2 ρ)) ^ e * X AuxNs2444.aux_sym_5344,
      X AuxNs2444.aux_decl_26 - X AuxNs2444.aux_sym_18 * ∏ f : Fin q, mvpolyProdDef_9 R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * auxDef_4939 R B f i b - X (AuxNs2444.u f i) ^ r * X
      (AuxNs2444.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (AuxNs2444.A f) * mvpolyFinsetProdDef_5 R G f) - C (M : R) ^ aux_sym_4881,
      C (M₀ : R) * aux_sym_10500 R j₁ - X AuxNs2444.g * X AuxNs2444.a,
      C (M₀ : R) * (aux_sym_10500 R j₂ + C (aux_sym_4775 : R) * aux_sym_10500 R j₁) - X AuxNs2444.g * X AuxNs2444.aux_sym_135,
      X AuxNs2444.aux_decl_149 * X AuxNs2444.a + X AuxNs2444.aux_decl_148 * X AuxNs2444.aux_sym_135 - C (M₀ : R)] k

end aux_sym_4781.AuxNs4098.AuxNs2724
