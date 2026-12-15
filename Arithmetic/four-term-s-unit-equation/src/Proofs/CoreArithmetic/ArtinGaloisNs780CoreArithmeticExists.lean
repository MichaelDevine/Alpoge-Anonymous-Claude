import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisNs800

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

namespace PolynomialRingsNs712
variable {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ}

theorem core_arithmetic_exists_lem_462 {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (h_le_hyp_10430 : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ matrixLinearDef_800 ∈ G.C, u = matrixLinearDef_800 ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = matrixLinearDef_800 ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low ht (g := (s + s' * t) ^ 4) (by hh) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low ht (g := (s ^ 2 + s) ^ 4) (by hh) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := witt_subspace_prop_lem_2 (core_arithmetic_eq_lem_3956 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by hh)
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two)
  have matrix_linear_eq_lem_9940 : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := mvpoly_poly_eq_lem_20 ht (core_arithmetic_eq_lem_3956 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by hh)
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two) (by norm_num)
  have h_step_hyp_60740 : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by c2 two, matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 := mvpoly_poly_eq_lem_20 ht (core_arithmetic_eq_lem_3956 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by hh)
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by hh)
    (by c2 two, t ^ 6 * h_step_hyp_60740 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_le_hyp_10430) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, h_step_hyp_60740, ?_⟩
  c2 two, t ^ 4 * matrix_linear_eq_lem_662 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_le_hyp_10430
end PolynomialRingsNs712

end Arithmetic2.ArtinGaloisNs780
