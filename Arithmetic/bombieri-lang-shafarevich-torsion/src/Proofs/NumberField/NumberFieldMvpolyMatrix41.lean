import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixComplexDeriv14

namespace aux_sym_4191.H

open NumberField AuxNs1944 AuxNs372 Matrix Complex
open AuxNs2092.K (V aux_sym_6119 aux_sym_4990 aux_sym_4578 aux_sym_79 aux_sym_283 aux_sym_5846 sym aux_sym_5201)

def AuxNs307 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def AuxNs1384 {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure aux_sym_5292 (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  aux_sym_5201 : ∀ a, aux_sym_5201 Ω' (T a) = u *ᵥ aux_sym_5201 Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (aux_sym_5846 l) = aux_sym_5846 l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (aux_sym_5846 l) = aux_sym_5846 l + (m : ℝ) • aux_sym_5846 l'

def aux_sym_83 (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = aux_sym_5846 l

end

variable {L : AuxStruct297} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end aux_sym_4191.H
