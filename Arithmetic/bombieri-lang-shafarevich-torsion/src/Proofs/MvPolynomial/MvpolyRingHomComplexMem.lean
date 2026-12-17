import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyComplexEq
import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup
import Proofs.MvPolynomial.MvpolyPolyRingHomEq15
import Proofs.Matrix.MatrixComplexDeriv14

namespace AuxNs2092.K

open Complex ComplexConjugate
open AuxNs1944 MvPolynomial
variable {κ N : ℕ} {ι : aux_sym_4014 →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem mem_of_complex_lem_47 {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := ring_hom_alg_hom_eq_lem_11 (k := aux_sym_4014) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one aux_sym_4014 x
      (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_4014 (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end AuxNs2092.K
