import Mathlib
import Proofs.NumberField.NumberFieldFinrankIdeal24

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial

abbrev AuxStruct153 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]
def mvpolyCoeffSumDef {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, aux_sym_4157.ht (P.coeff m)
end AuxNs1028

end aux_sym_5167.D

end

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def AuxNs6381 (a : ℕ) (n : ℤ) (u : (AuxStruct153 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace AuxNs6381
variable {a : ℕ}

private theorem aux_iff_lem_47 (m : ℤ) (p : AuxStruct153 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem aux_sym_256 (n : ℤ) : AuxNs6381 a n (0 : (AuxStruct153 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a m v) :
    AuxNs6381 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← aux_iff_lem_47]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [aux_iff_lem_47, he]
  exact (hu x.1).mul (aux_sym_6589 x.2)

end AuxNs6381

end Weight

end aux_sym_5167.D

end
