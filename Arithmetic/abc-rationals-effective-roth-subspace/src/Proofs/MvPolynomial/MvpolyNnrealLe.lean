import Proofs.MvPolynomial.MvpolyPrimeLog9
import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6789
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def mvpolyDef_30 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → aux_sym_319.AuxNs6835 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    aux_sym_319.aux_sym_2469 (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def auxDef_7049 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → aux_sym_319.AuxNs6835 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end aux_sym_4781.AuxNs6789
