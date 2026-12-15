module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def coreArithmeticDef_2662 : IsSubadditiveTensorNorm R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  polynomial_rings_eq_lem_5638 _ := rfl
  polynomial_rings_eq_lem_6312 _ _ := le_rfl
  convex_measure_prop_of_log_lem_56 _ _ := Nat.zero_le _

@[simp] theorem core_arithmetic_eq_zero_lem_756 (x : R) : (coreArithmeticDef_2662 R).size x = 0 := rfl

theorem nat_deg_le_lem_276 (x : R) : (coreArithmeticDef_2662 R).size x ≤ n := Nat.zero_le n

theorem nat_deg_le_lem_46 (p : R[X]) : (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.size p = p.natDegree :=
  le_antisymm ((coreArithmeticDef_2662 R).core_arithmetic_le_of_coeff_nat_deg_lem_2 le_rfl fun _ => le_rfl) ((coreArithmeticDef_2662 R).nat_deg_le_lem_62 p)

section Map
variable {S : Type} [CommRing S] (ν : IsSubadditiveTensorNorm R) (f : R →+* S)

theorem core_arithmetic_le_lem_4576 (p : R[X]) : (coreArithmeticDef_2662 S).witt_subspace_eq_of_mvpoly_poly_lem.size (p.map f) ≤ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p :=
  ν.core_arithmetic_le_lem_3924 _ f (fun _ => Nat.zero_le _) p

theorem core_arithmetic_le_lem_6204 (u : R[X][Y]) : (coreArithmeticDef_2662 S).CombinatoricsGraphNs350.size (u.map (mapRingHom f)) ≤ ν.CombinatoricsGraphNs350.size u :=
  ν.core_arithmetic_le_lem_966 _ f (fun _ => Nat.zero_le _) u

theorem core_arithmetic_le_lem_5066 (p : R[X]) : (coreArithmeticDef_2662 R).witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ ν.witt_subspace_eq_of_mvpoly_poly_lem.size p := by
  simpa using core_arithmetic_le_lem_4576 ν (RingHom.id R) p

theorem core_arithmetic_le_lem_4440 (u : R[X][Y]) : (coreArithmeticDef_2662 R).CombinatoricsGraphNs350.size u ≤ ν.CombinatoricsGraphNs350.size u := by
  simpa using core_arithmetic_le_lem_6204 ν (RingHom.id R) u

variable {ν}

theorem CoreArithmeticNs704.CoreArithmeticNs3446.degree_2 {κ : Type} {N : ℕ} {t : CoreArithmeticNs704 κ N R} (h : t.CoreArithmeticNs3446 ν n) :
    t.CoreArithmeticNs3446 (coreArithmeticDef_2662 R) n :=
  ⟨fun c => (core_arithmetic_le_lem_4440 ν _).trans (h.eqn c), fun γ => (core_arithmetic_le_lem_5066 ν _).trans (h.trace γ)⟩

end Map

end Arithmetic2.CurveReduction
