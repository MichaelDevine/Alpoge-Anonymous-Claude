import Mathlib
import Proofs.MvPolynomial.MvpolyPrimeFinset14
import Proofs.WittVector.WittMvpolyPoly12
import Foundations.MvPolynomial.MvpolyPolySubmoduleLe
import Foundations.MvPolynomial.MvpolyPolyEnnrealEq
import Foundations.WittVector.WittMvpolyPoly4
import Proofs.WittVector.WittNumberFieldMvpoly66
import Proofs.NumberField.NumberFieldFinrankIdeal24

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_6479
open aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_5837 (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def coprimeLogDef_4 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (aux_sym_4157.aux_sym_9553 (a * b * c))

end aux_sym_5167.aux_sym_6479
