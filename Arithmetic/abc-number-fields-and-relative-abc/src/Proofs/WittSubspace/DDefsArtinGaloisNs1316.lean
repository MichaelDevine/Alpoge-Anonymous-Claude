import Mathlib
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart3

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial

abbrev ArtinGaloisNs1316 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section Heights
variable {F : Type} [Field F] [NumberField F]
def hP_2 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement.ht (P.coeff m)
end Heights

end Arithmetic2.D

end

noncomputable section
namespace Arithmetic2.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def MatrixLinearWeightNs (a : ℕ) (n : ℤ) (u : (ArtinGaloisNs1316 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace MatrixLinearWeightNs
variable {a : ℕ}

private theorem mvpoly_poly_weighted_homog_iff_lem (m : ℤ) (p : ArtinGaloisNs1316 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem mvpoly_poly_eq_lem_20 (n : ℤ) : MatrixLinearWeightNs a n (0 : (ArtinGaloisNs1316 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a m v) :
    MatrixLinearWeightNs a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mvpoly_poly_weighted_homog_iff_lem]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mvpoly_poly_weighted_homog_iff_lem, he]
  exact (hu x.1).mul (core_arithmetic_eq_lem_15176 x.2)

end MatrixLinearWeightNs

end Weight

end Arithmetic2.D

end
