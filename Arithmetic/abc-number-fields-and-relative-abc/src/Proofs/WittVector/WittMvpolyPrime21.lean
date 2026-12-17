import Proofs.NumberField.NumberFieldCard4
import Proofs.NumberField.NumberFieldFinrankLog45
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Proofs.WittVector.WittNumberFieldMvpoly66
import Proofs.WittVector.WittMvpolyFinrankLt

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def wittPrimeFinsetDef_7 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end aux_sym_5167.aux_sym_10678.AuxNs2322
