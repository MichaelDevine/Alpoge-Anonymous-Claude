module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial

namespace PolynomialRingsNs978

variable {ι : Type} [DecidableEq ι]

theorem mvpoly_poly_eq_lem_1960 (T : Finset ι) (a : ℤ) : mvpolyPolyMvpolyDef_108 T (C a) = C (C a) := by
  simp [mvpolyPolyMvpolyDef_108]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1024 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvpolyPolyMvpolyDef_108 T (p + q) = mvpolyPolyMvpolyDef_108 T p + mvpolyPolyMvpolyDef_108 T q := by
  simp [mvpolyPolyMvpolyDef_108]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1072 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvpolyPolyMvpolyDef_108 T (p * q) = mvpolyPolyMvpolyDef_108 T p * mvpolyPolyMvpolyDef_108 T q := by
  simp [mvpolyPolyMvpolyDef_108]

end PolynomialRingsNs978

open PolynomialRingsNs978 in
theorem mvpoly_poly_abs_mem_lem_12 : PolynomialRingsNs978 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [mvpoly_poly_eq_lem_1960]; simp
  | add p q hp hq => simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1024, map_add, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1072, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [mvpolyPolyMvpolyDef_108, mvpolyPolyMvpolyDef_334]
    · by_cases hi : i ∈ T
      · simp [mvpolyPolyMvpolyDef_108, mvpolyPolyMvpolyDef_334, hi]
      · simp [mvpolyPolyMvpolyDef_108, mvpolyPolyMvpolyDef_334, hi]

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
