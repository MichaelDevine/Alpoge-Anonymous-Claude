import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.LinearRecurrence.PolynomialRingsNs206CardExists2
set_option autoImplicit false

noncomputable section
open PolynomialRingsNs1080.MatrixLinearNs1998 MvPolynomial
namespace ProjectiveVarieties.E
def PolynomialRingsNs206.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : ArtinGaloisNs2300 := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => mvpolyPolySumDef_2 fun w => PolynomialRingsNs206.matrix_linear_exists_lem_470 (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => PolynomialRingsNs206.matrix_linear_exists_lem_470 (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => PolynomialRingsNs206.matrix_linear_exists_lem_470 (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open PolynomialRingsNs206 in
theorem polynomial_rings_eq_lem_1998 : PolynomialRingsStruct382 → ArtinGaloisNs50 := by
  intro f P polynomial_rings_eq_lem_4466 co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := computable_tot_deg_le_lem L f.toArtinGaloisNs206 f.core_arithmetic_iff_lem_270 (fun v t => P (mk v t)) (fun Γ v k E core_arithmetic_eq_lem_15176 hk hE =>
    have q := mvpoly_poly_prime_exists_lem f.toArtinGaloisNs206 Γ (v · 0) (v · 1) (v · 2) (v · 8) (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 2)
    polynomial_rings_eq_lem_4466 Γ (fun a => mk (v a) (Γ.arr a)) k (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 2) (core_arithmetic_eq_lem_15176 3) (core_arithmetic_eq_lem_15176 4) (core_arithmetic_eq_lem_15176 5) (core_arithmetic_eq_lem_15176 6) (core_arithmetic_eq_lem_15176 7) (core_arithmetic_eq_lem_15176 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have matrix_linear_eq_lem_9940 : v 3 = n := q 3 (by omega)
  have matrix_linear_eq_lem_662 : v 4 = d := q 4 (by omega)
  have matrix_linear_eq_lem_8308 : v 5 = a := q 5 (by omega)
  have core_arithmetic_eq_lem_18972 : v 6 = b := q 6 (by omega)
  have h_eq_hyp_5750 : v 7 = e := q 7 (by omega)
  have witt_subspace_eq_lem_2668 : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 witt_subspace_eq_lem_2668
  obtain ⟨t, rfl, rfl, rfl⟩ := combinatorics_graph_eq_lem_462 L f.toArtinGaloisNs206 F dg y g
  exact k t
end ProjectiveVarieties.E
